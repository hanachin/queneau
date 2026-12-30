# frozen_string_literal: true

require 'digest/sha2'
require 'json'
require_relative '../../lib/queneau'

module CopAudit
  # Follow the original offenses in the fixed check_history.sh fixture.
  # Parser locations are character offsets and exclude the right endpoint.
  class OffenseSpan
    def initialize(row, location)
      @row = row
      @range = location.to_range
      @touches = []
    end

    def covers?(fix)
      @row[:cop] == fix.cop_name && @range == fix.location.to_range
    end

    def report(status, text)
      @row.merge(status:, current: text[@range], touched_by: @touches.uniq)
    end

    def adjust(text, range, replacement, fix)
      from = range.begin_pos
      to = range.end_pos
      delta = replacement.length - (to - from)
      # YodaCondition removes a prefix and inserts a suffix just at the
      # end of the same expression. Keep that insertion in its own span.
      if from == @range.end && from == to && @range == fix.location.to_range
        resize(delta, fix)
      elsif to <= @range.begin
        shift(delta)
      elsif from < @range.end
        overlap(text, from, to, replacement, fix)
      end
    end

    private

    def shift(amount)
      @range = (@range.begin + amount)...(@range.end + amount)
    end

    def resize(delta, fix)
      @touches << fix.cop_name
      @range = @range.begin...(@range.end + delta)
    end

    def overlap(text, from, to, replacement, fix)
      return resize(replacement.length - (to - from), fix) if from >= @range.begin && to <= @range.end

      # An enclosing correction can copy a smaller expression unchanged.
      # Require one exact occurrence in that replacement, never search
      # the rest of the file (several messages in resolv.rb are identical).
      raise 'partial overlap' unless from <= @range.begin && to >= @range.end

      expression = text[@range]
      offset = replacement.index(expression)
      raise 'ambiguous embedded offense' unless offset && offset == replacement.rindex(expression)

      @touches << fix.cop_name
      shift(from + offset - @range.begin)
    end
  end

  # Keep separate IDs for overlapping reports from different cops.
  class OffenseFile
    def initialize(path, text, inspector)
      @path = path
      @text = text
      @inspector = inspector
      @live = []
      @results = []
      scan do |fix, index|
        pair = Queneau::Lean::Inputs.identify(path, text, fix.corrector.rewrite)
        row = describe(fix).merge(pair.to_h, id: [path, fix.cop_name, index].join(':'))
        @live << OffenseSpan.new(row, fix.location)
      end
    end

    attr_reader :text

    def apply(cop, proof)
      raise 'wrong input' unless digest(@text) == proof.fetch(:before)

      after, fixes = selected(cop, proof.fetch(:after))
      fixes.each { |fix| record(fix, :applied) }
      rewrite(fixes)
      raise 'wrong replacement' unless @text == after
    end

    def finish
      scan { |fix, _| record(fix, :remaining) }
      @live.each do |span|
        row = span.report(:overlap, @text)
        raise "unexplained disappearance #{row[:id]}" if row[:touched_by].empty?

        @results << row
      end
      @results
    end

    private

    def describe(fix)
      { path: @path, cop: fix.cop_name, location: [fix.line, fix.column + 1],
        safe: fix.correction_safe, source: fix.location.source }
    end

    def record(fix, status)
      candidates = @live.select { |span| span.covers?(fix) }
      raise 'ambiguous original offense' if candidates.size > 1

      @results << if (span = candidates.first)
                    @live.delete(span).report(status, @text)
                  else
                    describe(fix).merge(status:, id: nil)
                  end
    end

    def scan(&)
      @inspector.discover(@path, @text).each do |cop|
        _, fixes = investigate(cop)
        fixes.each_with_index(&)
      end
    end

    def investigate(cop)
      text, fixes = @inspector.send(:investigate, @path, @text, [cop])
      raise 'unexpected cop' unless fixes.all? { |fix| fix.cop_name == cop }

      [text, fixes]
    end

    def digest(text)
      Digest::SHA256.hexdigest(text)
    end

    def selected(cop, expected)
      after, fixes = investigate(cop)
      return [after, fixes] if after && digest(after) == expected

      # A partial decision selected an individual replacement.
      selected = fixes.select { |fix| digest(fix.corrector.rewrite) == expected }
      raise 'expected one matching correction' unless selected.one?

      [selected.first.corrector.rewrite, selected]
    end

    def replacements(fixes)
      fixes.flat_map do |fix|
        fix.corrector.as_replacements.map { |range, value| [range, value, fix] }
      end
    end

    def rewrite(fixes)
      edits = replacements(fixes)
      @text = @text.dup
      limit = @text.size
      edits.sort_by { |range,| [range.begin_pos, range.end_pos] }.reverse_each do |range, value, fix|
        raise 'overlapping edits' if range.end_pos > limit
        raise 'wrong source' unless @text[range.to_range] == range.source

        @live.each { |span| span.adjust(@text, range, value, fix) }
        @text[range.to_range] = value
        limit = range.begin_pos
      end
    end
  end

  # Replay the accepted hashes and the actual cop commits in lockstep.
  class PostOffenses
    def initialize(log)
      @repo = Queneau::Repository.open
      @inspector = Queneau::Inspector.new([])
      @rows = File.readlines(log).map { |line| JSON.parse(line, symbolize_names: true) }
      @base = @rows.first.fetch(:base)
      commits = @repo.git('rev-list', '--reverse', 'HEAD').lines(chomp: true)
      steps = @rows.select { |row| row[:event] == 'step' }
      raise 'wrong commit list' unless commits == [@base, *steps.map { |step| step.fetch(:commit) }]
      raise 'dirty fixture' unless @repo.git('status', '--porcelain').empty?

      @decisions = {}
    end

    def run
      raise 'unexpected base' unless @repo.tree(@base) == 'ec37ad9861b2d1080bf618978057e7048badf0f0'

      @files = @inspector.targets.to_h { |path| [path, source_file(path)] }
      previous = @base
      @rows.each do |row|
        case row.fetch(:event)
        when 'decision' then decision(row)
        when 'step' then previous = step(previous, row)
        end
      end
      raise 'unmatched commit or edit' unless previous == @repo.resolve('HEAD') && @decisions.empty?

      summarize
    end

    private

    def summarize
      results = @files.values.compact.flat_map(&:finish)
      ids = results.filter_map { |row| row[:id] }
      raise 'wrong initial offenses' unless ids.size == 347 && ids.uniq == ids

      results
    end

    def source_file(path)
      text = @repo.git('show', "#{@base}:#{path}")
      Queneau::Verifier.parse(text, path)
      OffenseFile.new(path, text, @inspector)
    rescue Queneau::Unsupported
      nil
    end

    def decision(row)
      return unless %w[matched partial].include?(row[:status])

      key = row.fetch_values(:pass, :cop, :path)
      raise 'duplicate decision' if @decisions.key?(key)

      @decisions[key] = row.fetch(:explanation).select { |item| item.fetch(:status) == 'matched' }
    end

    def step(previous, row)
      commit, cop, pass = row.fetch_values(:commit, :cop, :pass)
      raise 'different history' unless @repo.parent(commit) == previous && @repo.tree(commit) == row.fetch(:tree)

      paths = @repo.git('diff', '--name-only', previous, commit).lines(chomp: true)
      raise 'different files' unless paths.size == row.fetch(:files)

      paths.each do |path|
        file = @files.fetch(path)
        edits = @decisions.delete([pass, cop, path]) { raise 'missing decision' }
        edits.each { |proof| file.apply(cop, proof) }
        raise "wrong commit for #{path}" unless file.text == @repo.git('show', "#{commit}:#{path}")
      end
      commit
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby post_offenses.rb AUDIT_DIR' unless ARGV.one?

  path = File.realpath(File.join(ARGV.first, 'details-cop'))
  results = Dir.chdir(path) { CopAudit::PostOffenses.new("#{path}.out").run }
  results.each { |row| puts JSON.generate(row) }
end
