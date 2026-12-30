# frozen_string_literal: true

require_relative 'number_observations'
require_relative 'boundary_probes'
require_relative 'number_revision'

module CopAudit
  # Replay single corrections on pinned sources. The supplied endpoint
  # report is only compared with the results and is never used as code.
  class NumberIntervals < NumberObservations
    include BoundaryProbes
    include RemainderProbes

    PRIME = 'prime-0.1.4/lib/prime.rb'
    POWER_PATH = 'bigdecimal-4.1.3/lib/bigdecimal.rb'
    MATH = 'bigdecimal-4.1.3/lib/bigdecimal/math.rb'
    FILES = {
      PRIME => '31ef63b3382fafb0fbed8c945db3e208c58371bc7ab12471e364d6e97aace7c1',
      POWER_PATH => GEM_FILES.fetch(POWER_PATH),
      MATH => '65d02a379a9f98a4c8330d3e37f61430fc2d0cced00e974f0563f0bfb71f4862'
    }.freeze
    DATE = '2025-01-02 03:04:05 UTC'
    MARCH = '2025-03-01 00:30:00 UTC'
    # For each line, expect the given subject and normal answer on
    # both sides, then the last two answers on the perturbed input.
    TRIALS = {
      'lib/ipaddr.rb' => [IP, {
        [417, 419] => ['@addr', true, true, 'zero?'],
        [689, 693] => ['addr', true, true, 'negative?'],
        [740, 746] => ['prefixlen', 0, 0, 'negative?']
      }],
      'lib/time.rb' => [CLOCK, {
        [158] => ['off', DATE, DATE, 'negative?'],
        [178] => ['off', DATE, DATE, 'positive?'],
        [471] => ['seconds', '-11/10', '-11/10', 'negative?'],
        [149] => ['%', MARCH, MARCH, 'zero?']
      }],
      'lib/resolv.rb' => [RESOLV, { [3096] => ['priority', false, false, 'zero?'] }],
      'lib/shellwords.rb' => [SHELL, { [97] => ['b', 'ArgumentError', '>', 'positive?'] }],
      POWER_PATH => [MODULO, { [185] => ['%', '-8.0', '-8.0', 'zero?'] }],
      MATH => [MODULO, { [92] => ['%', '0.9093', '0.9093', 'zero?'] }],
      PRIME => [MODULO, {
        [46, 47] => ['%', true, true, 'zero?'],
        [507, 509] => ['%', 103, 103, 'zero?']
      }]
    }.freeze

    def run(roots, endpoints, *history_dirs)
      @project.worktree do
        copy_gems(roots, FILES)
        initial = TRIALS.keys.to_h { |file| [file, File.binread(file)] }
        targets = NumberRevision.sites(endpoints, initial)
        raise 'expected 25 intervals' unless targets.size == 25

        @revisions = history_dirs.map { |dir| NumberRevision.new(dir, initial) }
        @project.comparisons do |checks|
          @checks = checks
          TRIALS.each { |path, (code, lines)| inspect_file(path, code, lines, targets) }
        end
        raise "missing cases #{targets}" unless targets.empty?

        @revisions.each(&:finish)
      end
    end

    private

    def inspect_file(path, code, lines, targets)
      InitialOffenses.new(only: [COP]).each_source(path, File.read(path)) do |row|
        expected = lines.find { |group, _| group.include?(row[:location].first) }
        next unless expected
        raise row[:id] if row[:safe]

        audit(row, targets, code, expected.last)
      end
    end

    def audit(row, targets, code, expected)
      path, location, versions = row.values_at(:path, :location, :versions)
      term, control, before, after = expected
      step = verify(path, versions, term)
      site = step.dig(:proof, :sites, 0)
      raise row[:id] unless targets.delete(NumberRevision.key(path, site))

      program = build(code, term, *location)
      answers = versions.map { |source| observe(path, source, program) }
      raise "#{row[:id]} #{answers}" unless answers == [[control, before], [control, after]]

      replays = replay(row, site, code, answers)
      result = step.slice(:before, :after, :matched_by).merge(site: site, answers: answers, revisions: replays)
      puts JSON.generate(row.except(:versions).merge(result))
    end

    def replay(row, site, code, answers)
      path, location = row.values_at(:path, :location)
      @revisions.to_h do |rev|
        program = build(code, site.fetch('subject'), *location, rev.location(location.first))
        reply = observe(path, rev.files.fetch(path), program)
        expected = rev.changed?(path, site) ? answers.last : answers.first
        raise "#{row[:id]} with #{rev.count} declarations: #{reply}" unless reply == expected

        [rev.count, reply]
      end
    end

    def verify(path, versions, term)
      baseline = @checks.call(path, *versions).merge(numeric: compare(path, versions))
      baseline.each do |mode, result|
        raise "#{mode} #{path} #{result}" unless result.values_at(:status, :reason) == %w[held ISeq]
      end

      policy = [*POLICY, "number:#{term}"]
      step = compare(path, versions, policy)
      proof = step.fetch(:proof)
      raise path unless step.values_at(:status, :matched_by) == %w[matched prism_numeric_predicates]
      raise path unless proof.fetch(:assume) == policy && proof.fetch(:sites).one?

      step
    end

    def build(code, term, line, column, at = line)
      <<~RUBY
        PATH = File.realpath(ARGV.fetch(0))
        TERM = #{term.inspect}
        LINE = #{line}
        COLUMN = #{column}
        AT = #{at}
        DIVISOR = #{divisor(line, column).inspect}
        if [92, 185].include?(LINE)
          require 'rubygems'
          gem 'bigdecimal', '4.1.3'
        end
        require PATH
        #{code}
        answers = [false, true].map do |changed|
          run(changed)
        rescue NoMethodError => e
          location = e.backtrace_locations.first
          raise unless changed && location.path == PATH && location.lineno == AT
          e.name
        end
        puts JSON.generate(answers)
      RUBY
    end

    def divisor(line, column)
      case line
      when 46, 47
        index = (4 * (line - 46)) + [9, 29, 49, 69].index(column)
        [7, 11, 13, 17, 19, 23, 29, 31].fetch(index)
      when 507, 509 then 5
      when 92, 185 then 2
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby number_intervals.rb MRI_SOURCE CHECKER GEM_ROOTS ENDPOINTS_JSON [HISTORY...]' if ARGV.size < 4
  $VERBOSE = nil
  project = CopAudit::Pristine.new(*ARGV.take(2))
  CopAudit::NumberIntervals.new(project).run(*ARGV.drop(2).map { |path| File.realpath(path) })
end
