# frozen_string_literal: true

require_relative 'pristine'

module CopAudit
  # Only for a linear history of the pinned MRI files without external
  # evidence. Then the same path and two blobs determine the file check.
  # No adjacent result, explanation or checkout is an input to that check.
  class PristineIntervals
    INITIAL = '5309fd7a9fe63e3551da637637ad7bb398fb1232'
    Pair = Data.define(:path, :before, :after)

    def initialize(dir, checker)
      @repo = Queneau::Repository.new(File.join(dir, 'work'))
      @checker = File.realpath(checker)
      options = Queneau::ComparisonOptions.new
      parser = OptionParser.new
      options.register(parser)
      parser.parse(['--lean', Pristine::LEAN])
      @policy = options.policy
      @commits = linear
      @trees = @commits.map { |id| files(id) }
      @reports = reports(dir)
      @blobs = {}
      @decisions = {}
    end

    def run
      Queneau::VerificationPool.open(1, lean: @checker) do |pool|
        all_ranges do |pair, left, right|
          @decisions[pair] ||= compare(pair, pool).tap do |result|
            yield pair.to_h.merge(base: left, commit: right, **result)
          end
        end
      end
    end

    private

    def linear
      entries = @repo.git('rev-list', '--reverse', '--parents', 'HEAD').lines.map(&:split)
      raise 'different distribution' unless @repo.tree(entries.first.fetch(0)) == INITIAL

      entries.each_cons(2) do |left, right|
        raise 'nonlinear history' unless right.drop(1) == [left.first]
      end
      entries.map(&:first)
    end

    def files(id)
      @repo.git('ls-tree', '-rz', id).split("\0").to_h do |entry|
        meta, path = entry.split("\t", 2)
        mode, type, blob = meta.split
        raise 'unexpected file' unless mode == '100644' && type == 'blob'

        [path, blob]
      end
    end

    def rows(dir, name, mode)
      settings = @policy.transform_keys(&:to_s).merge('event' => 'verified', 'mode' => mode, 'lean' => true)
      File.foreach(File.join(dir, "#{name}.jsonl")).map do |line|
        row = JSON.parse(line)
        raise 'unexpected policy' unless row.except('base', 'commit', 'paths', 'matched_by', 'explanation') == settings
        raise 'unexpected files' unless row.fetch('paths').sort == row.fetch('matched_by').keys.sort

        row
      end
    end

    def reports(dir)
      rows = rows(dir, 'verify', 'cop') + rows(dir, 'direct', 'all')
      expected = @commits.each_cons(2).to_a.reverse << [@commits.first, @commits.last]
      raise 'wrong endpoints' unless rows.map { |r| r.fetch_values('base', 'commit') } == expected

      rows.to_h { |row| [row.fetch_values('base', 'commit'), row.fetch('matched_by')] }
    end

    # Visit shortest intervals first so the representative is reproducible.
    def all_ranges(&)
      held = 0
      total = 0
      paths = 0
      1.upto(@commits.size - 1) do |width|
        (@commits.size - width).times do |i|
          result = interval(i, i + width, &)
          paths += result.size
          total += 1
          held += 1 if result.value?(nil)
        end
      end
      raise 'missing checks' unless @reports.empty?

      { ranges: total, held: held, files: paths, pairs: @decisions.size,
        by: @decisions.values.map { |r| r[:matched_by] || r.fetch(:reason) }.tally }
    end

    def interval(first, last)
      a = @trees.fetch(first)
      b = @trees.fetch(last)
      raise 'different path set' unless a.keys == b.keys

      left, right = @commits.values_at(first, last)
      matches = {}
      a.each do |path, before|
        after = b.fetch(path)
        next if before == after
        raise 'unexpected change' unless path.end_with?('.rb')

        matches[path] = yield(Pair.new(path, before, after), left, right).fetch(:matched_by)
      end
      raise 'empty interval' if matches.empty?

      expected = @reports.delete([left, right])
      raise 'different verification' if expected && expected != matches

      matches
    end

    def blob(id)
      @blobs[id] ||= @repo.git('cat-file', 'blob', id)
    end

    def compare(pair, pool)
      result = pool.map([blob(pair.before)]) do |before, worker|
        worker.verifier(before, pair.path, **@policy).compare(blob(pair.after))
      end.first
      { matched_by: result.matched_by, reason: result.reason }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby pristine_intervals.rb COP_HISTORY CHECKER' unless ARGV.size == 2
  audit = CopAudit::PristineIntervals.new(*ARGV)
  summary = audit.run { |row| puts JSON.generate(row) }
  warn JSON.generate(summary)
end
