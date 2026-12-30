# frozen_string_literal: true

require_relative 'distribution_tests'

module CopAudit
  # Check the three versions of Timeout.timeout in independent interpreters.
  class TimeoutValues
    PATH = 'lib/timeout.rb'
    PROGRAM = <<~RUBY
      path = File.realpath(ARGV.fetch(0))
      require path
      raise 'wrong method' unless Timeout.method(:timeout).source_location.first == path

      def trial(sec, action)
        trace = []
        outcome = begin
          value = Timeout.timeout(sec) do |n|
            trace << (n.equal?(sec) ? :received : :changed)
            raise IOError, 'interrupted' if action == :error
            raise Interrupt, 'interrupted' if action == :interrupt
            42
          ensure
            trace << :ensure
          end
          [:ok, value]
        rescue NoMethodError => e
          [e.class.name, e.name]
        rescue Interrupt, ArgumentError, IOError, RuntimeError => e
          [e.class.name, e.message]
        end
        [outcome, trace]
      end

      ints = ([-(2**100), -1] + (-255..-2).to_a + [0] + (10..265).to_a)
      results = [*ints, nil, -0.5, 0.0, 10.25, Rational(-1, 3), Rational(31, 3)].flat_map do |n|
        [:return, :error, :interrupt].map { |action| trial(n, action) }
      end
      tests = [trial(Complex(1, 2), :return)]
      value = Object.new
      def value.zero? = false
      def value.coerce(x) = [x, -1]
      def value.<(x) = -1 < x
      tests << trial(value, :return)
      # A real integer and ordinary ordering alone cannot justify a
      # predicate whose implementation has a different effect.
      Integer.prepend(Module.new do
        define_method(:negative?) do
          site = caller_locations(1, 1).first
          raise 'changed predicate' if site.path == path && site.base_label == 'timeout' && self == -17
          super()
        end
      end)
      tests << trial(-17, :return)
      puts JSON.generate([results, tests])
    RUBY

    def initialize(project)
      @project = project
    end

    def run
      @project.worktree do
        texts = corrections
        data = texts.map { |text| observe(text) }
        groups = check_results(data)
        report = { ordinary: groups, exceptions: data.map(&:last), digests: texts.map { |t| Digest::SHA256.hexdigest(t) } }
        puts JSON.generate(report)
      end
    end

    private

    def corrections
      cops = %w[Style/YodaCondition Style/NumericPredicate]
      original = File.read(PATH)
      rows = InitialOffenses.new(only: cops).enum_for(:each_source, PATH, original).to_a
      raise 'different corrections' unless rows.map { |r| r.fetch(:cop) }.sort == cops.sort
      raise 'expected unsafe candidates' if rows.any? { |row| row.fetch(:safe) }

      versions = rows.to_h { |r| [r.fetch(:cop), r.fetch(:versions).last] }
      result = [original, *versions.fetch_values(*cops)]
      check_versions(original, result)
      result
    end

    def check_versions(original, result)
      expected = ['0 > sec', 'sec < 0', 'sec.negative?'].map { |expression| original.sub('0 > sec', expression) }
      raise 'different comparison' unless result == expected && result.uniq.size == 3
    end

    def check_results(data)
      raise 'changed ordinary outcomes' unless data.map(&:first).uniq.one?

      results = data.first.first
      groups = results.map { |(outcome, _)| outcome.first }.tally
      expected = { 'ArgumentError' => 774, 'ok' => 261, 'IOError' => 261, 'Interrupt' => 261 }
      raise groups.inspect unless groups == expected

      results.each { |outcome, trace| check_trace(outcome, trace) }
      check_controls(data.map(&:last))
      groups
    end

    def check_trace(outcome, steps)
      type, value = outcome
      raise 'wrong block trace' unless steps == (type == 'ArgumentError' ? [] : %w[received ensure])
      raise 'wrong return' if type == 'ok' && value != 42
    end

    def check_controls(versions)
      rejected = ['ArgumentError', 'Timeout sec must be a non-negative number']
      missing = %w[> < negative?].map { |name| ['NoMethodError', name] }
      expected = [[missing[0], rejected, rejected], [missing[1], rejected, rejected],
                  [missing[2], missing[2], ['RuntimeError', 'changed predicate']]]
      raise 'missed change outside the contract' unless versions == expected.map { |cases| cases.product([[]]) }
    end

    def observe(source)
      File.write(PATH, source)
      env = DistributionTests::ENVIRONMENT.merge('BUNDLER_SETUP' => nil)
      args = [RbConfig.ruby, '--disable-gems', '-rjson', '-e', PROGRAM, File.realpath(PATH)]
      out, err, result = Open3.capture3(env, *args)
      raise err unless result.success? && err.empty?

      JSON.parse(out)
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby timeout_values.rb MRI_SOURCE CHECKER' unless ARGV.size == 2
  $VERBOSE = nil
  CopAudit::TimeoutValues.new(CopAudit::Pristine.new(*ARGV)).run
end
