# frozen_string_literal: true

require_relative 'held_scenarios'

module CopAudit
  # Replay proposed assumptions on a copy after the 104 named matches.
  # These are hypothetical edits. Recounting only measures interactions.
  class AfterLaws < HeldScenarios
    REMAINING = File.expand_path('../../doc/after-laws.csv', __dir__)
    TRIALS = [
      %w[utf8], %w[program-name hash-key slice], %w[swap time-order class-identity],
      %w[hash-iteration yield-one], %w[non-false-local non-false-field nil-response],
      %w[stable-cache stable-options stable-directory], %w[string-copy visibility-end],
      %w[shared-tail], %w[english], %w[load-english], %w[redirect]
    ].map(&:freeze).freeze

    def run(output)
      Dir.mktmpdir('after-laws') do |dir|
        Dir.mkdir(File.join(dir, 'lib'))
        FileUtils.cp('.rubocop.yml', dir)
        recount(dir, 0)
        count = 0
        TRIALS.each do |stage|
          stage.each do |key|
            edits(key).each do |edit|
              output.puts JSON.generate(edit)
              count += edit.fetch(:count, 1)
            end
          end
          recount(dir, count)
        end
      end
    end

    private

    def load_inventory(input)
      expected = expected_keys(input)
      actual = File.readlines(REMAINING, chomp: true).drop(1)
      raise 'different held proposals' unless expected == actual.map { |s| s.rpartition(',').first }

      rows = actual.map { |s| parse(s) }.reject { |row| row[:group] == 'overlap' }
      verify_current(rows)
      rows.group_by { |row| row[:group] }
    end

    def expected_keys(input)
      keys = File.readlines(INVENTORY, chomp: true).drop(1)
      results = File.foreach(input).map { |line| JSON.parse(line, symbolize_names: true) }
      raise 'different number of decisions' unless results.size == keys.size

      keys.zip(results).each_with_index.filter_map do |(key, result), i|
        path, line, column, cop, = key.split(',')
        raise 'different decision order' unless result.values_at(:id, :line, :cop) == [path, line.to_i, cop]
        next if result.fetch(:after).start_with?('prism_')

        [i + 1, path, line, column, cop, result[:after]].join(',')
      end
    end

    def parse(line)
      id, path, number, column, cop, _, group = line.split(',')
      { id: id.to_i, path:, line: number.to_i, column: column.to_i, cop:, group: }
    end

    def verify_current(rows)
      expected = rows.map { |row| row.values_at(*FIELDS) }
      current = @targets.flat_map do |path|
        _, fixes = @inspector.send(:investigate, path, @sources.fetch(path), [])
        fixes.reject(&:correction_safe).map { |fix| [path, fix.line, fix.column + 1, fix.cop_name] }
      end
      raise 'different input after convergence' unless current.sort == expected.sort
    end

    def edits(key)
      group = @groups.fetch(key)
      return [together(group)] if key == 'shared-tail'

      group.sort_by { |row| row.values_at(:path, :line, :column) }.reverse.map { |row| step(row) }
    end

    # Later groups may refer to lines below a multi-line edit. Only move
    # addresses in the unchanged suffix. The next proposal must match its new position.
    def step(row)
      result = super
      before, after = result[:versions].map(&:lines)
      delta = after.size - before.size
      return result if delta.zero?

      last = before.size - common_tail(before, after)
      @groups.each_value do |group|
        group.each { |r| r[:line] += delta if r[:path] == row[:path] && r[:line] > last }
      end
      result
    end

    def common_tail(before, after)
      i = 0
      i += 1 while i < before.size && before[-1 - i] == after[-1 - i]
      i
    end

    # The two deletions in MatchData#pretty_print need a single insertion.
    def together(group)
      path, cop = group.first.values_at(:path, :cop)
      source = @sources.fetch(path)
      corrected, fixes = @inspector.send(:investigate, path, source, [cop])
      expected = group.map { |row| row.values_at(:line, :column) }
      raise 'unexpected joint edit' unless corrected && fixes.map { |fix| [fix.line, fix.column + 1] }.sort == expected

      RubyVM::InstructionSequence.compile_prism(corrected, path, path, 1)
      @sources[path] = corrected
      { path:, cop:, group: 'shared-tail', count: fixes.size, versions: [source, corrected] }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby after_laws.rb NAMED.jsonl' unless ARGV.one?

  CopAudit::AfterLaws.new(ARGV.first).run($stdout)
end
