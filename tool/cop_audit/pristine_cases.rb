# frozen_string_literal: true

require_relative 'distribution_tests'

module CopAudit
  # Check each relevant edit, including the correction made possible by an
  # earlier edit, separately from RuboCop's fixed point for the entire cop.
  class PristineCases
    PP = DistributionTests::PP
    OPT = DistributionTests::OPT
    CASE = 'Style/CaseEquality'
    NEST = 'Style/ClassAndModuleChildren'
    ASSIGN = 'Style/ParallelAssignment'
    ERROR = 'ArgumentError: unsupported argument type: Token'
    OK = 'registered'

    def initialize(project)
      @project = project
      @suite = DistributionTests.new(project)
    end

    def run
      @project.worktree(@project.files.slice(PP, OPT)) do
        @project.comparisons do |compare|
          @compare = compare
          check_cases
          check_nesting
          check_switches
          check_completion
        end
      end
    end

    private

    def edit(path, cop, line, source = @project.files.fetch(path))
      rows = InitialOffenses.new(only: [cop]).enum_for(:each_source, path, source)
      hits = rows.select { |row| row[:location].first == line }
      raise "expected one correction at #{path}:#{line}" unless hits.one? && hits.first.fetch(:safe) == (cop != NEST)

      hits.first.fetch(:versions).last
    end

    def batch(path, cop, count)
      File.write(path, @project.files.fetch(path))
      offenses = @project.rubocop(cop == NEST ? '-A' : '-a', '--only', cop, path).fetch(path)
      edits = offenses.select { |item| item.fetch(:corrected) }
      raise "unexpected count for #{cop}" unless edits.size == count
      raise "unexpected metadata for #{cop}" unless edits.all? { |item| item.dig(:correction, :safe) == (cop != NEST) }

      File.read(path)
    ensure
      File.write(path, @project.files.fetch(path))
    end

    def record(id, path, source, outcome, **options)
      before = options.fetch(:before) { @project.files.fetch(path) }
      verdicts = @compare.call(path, before, source) unless before == source
      puts JSON.generate(id: id, path: path, sha256: Digest::SHA256.hexdigest(source),
                         outcome: outcome, checks: verdicts)
      return unless options.fetch(:hold, true) && verdicts

      raise "unexpected acceptance: #{id}" unless verdicts.values.all? { |result| result.fetch(:status) == 'held' }
    end

    def check_pp(id, source, expected, **)
      result = @suite.pp_tests(source)
      record(id, PP, source, result, **)
      if expected == :load
        raise id unless result[:stage] == 'load' && result[:status] == 1 &&
                        result[:details].first.include?('RubyVM is not a module (TypeError)')
      else
        check_basic(id, result, expected, 36)
        check_basic(id, @suite.pp_tests(source, only: true), expected, 1)
      end
    end

    def check_basic(id, result, error, count)
      raise id unless result[:stage] == 'tests' && result[:status] == error &&
                      result.fetch(:counts) >= { tests: count, failures: 0, errors: error, skips: 0 }
      return if error.zero?

      raise id unless result[:details] == ['PPTestModule::PPInspectTest#test_basic_object:',
                                           "NoMethodError: undefined method 'is_a?' for an instance of BasicObject"]
    end

    def check_cases
      check_pp('original-pp', @project.files.fetch(PP), 0)
      check_pp('case-203', edit(PP, CASE, 203), 1)
      check_pp('case-batch', batch(PP, CASE, 3), 1)
    end

    def check_nesting
      middle = edit(PP, NEST, 665)
      final = edit(PP, NEST, 665, middle)
      check_pp('module-first', middle, 0, hold: false)
      check_pp('module-second', final, :load, before: middle)
      combined = batch(PP, NEST, 2)
      raise 'different second edit' unless combined == final

      check_pp('module-batch', combined, :load)
    end

    def check_registration(id, source, expected)
      actual = @suite.registration(source)
      record(id, OPT, source, actual)
      raise "#{id}: #{actual}" unless actual == expected
    end

    def check_switches
      check_registration('original-optparse', @project.files.fetch(OPT), [OK, OK])
      check_registration('opt-1488', edit(OPT, ASSIGN, 1488), [OK, ERROR])
      check_registration('opt-1490', edit(OPT, ASSIGN, 1490), [ERROR, OK])
      check_registration('opt-batch', batch(OPT, ASSIGN, 13), [ERROR, ERROR])
    end

    # Use keys with equal completion strings but distinct values. The last
    # map makes the three stores run twice in the same activation.
    def check_completion
      original = @suite.completion(@project.files.fetch(OPT))
      expected = ['["ab", :string]', '["ab", :symbol]', '"ab"', '["ab", :first]', '["ab", 2]']
      raise "unexpected original: #{original}" unless original == expected

      fixed = edit(OPT, ASSIGN, 485)
      actual = @suite.completion(fixed)
      record('opt-485', OPT, fixed, actual, hold: false)
      raise 'different completion' unless actual == original

      control = fixed.sub(/^( +)sw = v\n(?= +cn = kn$)/, "\\1sw = kn\n")
      observed = @suite.completion(control)
      record('opt-485-control', OPT, control, observed)
      raise 'store not exercised' unless observed.first != original.first && observed.last != original.last
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby pristine_cases.rb MRI_SOURCE CHECKER' unless ARGV.size == 2
  $VERBOSE = nil
  CopAudit::PristineCases.new(CopAudit::Pristine.new(*ARGV)).run
end
