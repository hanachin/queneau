# frozen_string_literal: true

require_relative 'assumptions'
require_relative 'conditions'
require_relative 'guard_cases'

module CopAudit
  # Only the fixed method bodies below are executed. No input files,
  # analyzer responses or correction text are passed to class_eval.
  class GuardMatrix
    COP = 'Lint/RedundantSafeNavigation'
    PATH = 'example.rb'
    CASES = GuardCases::CASES
    VALUES = [true, false, nil, 42].freeze
    INPUTS = VALUES.product(VALUES, %i[none x y both raise interrupted]).freeze
    PROFILES = %i[itself first_nil always_nil].freeze

    # Capture the caller's locals before the test. Throwing Interrupt
    # here is synchronous. The poll injection test lives in mri/guard_paths.
    class Probe
      def observe(profile, left, right, mode)
        @profile = profile
        @mode = mode
        @calls = []
        result = invoke(left, right)
        [result, @calls, locals]
      end

      def invoke(left, right)
        [:returned, f(left, right)]
      rescue StandardError, Interrupt => e
        [:raised, e.class.name]
      end

      def remember(scope)
        @scope = scope
      end

      def locals
        [@scope.local_variable_get(:x), @scope.local_variable_get(:y)]
      end

      def audit
        @calls << locals
        raise ArgumentError if @mode == :raise
        raise Interrupt if @mode == :interrupted

        @scope.local_variable_set(:x, nil) if %i[x both].include?(@mode)
        @scope.local_variable_set(:y, nil) if %i[y both].include?(@mode)
        return if @profile == :always_nil || (@profile == :first_nil && @calls.one?)
        return if @profile == :second_nil && @calls.size == 2

        :itself
      end
    end

    def self.run(binary, indices: 0...CASES.size, profiles: PROFILES, &)
      path = File.expand_path(binary)
      checker = Queneau::Lean::Checker.new(path)
      preserved = Queneau::Lean::Checker.new(path, assume: ['preserved-stack'])
      Dir.mktmpdir do |dir|
        Dir.chdir(dir) do
          File.write('.rubocop.yml', "AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n")
          RuboCop::PathUtil.reset_pwd
          new(checker, preserved, profiles).each(indices, &)
        end
      end
      checker.finish!
      preserved.finish!
    ensure
      checker&.close
      preserved&.close
    end

    def initialize(checker, preserved, profiles = PROFILES)
      @profiles = profiles
      @audit = Conditions.new(checker)
      @preserved = Conditions.new(preserved)
      @replay = ModePairs.new(PATH)
    end

    def each(indices = 0...CASES.size)
      indices.each do |i|
        raise ArgumentError, "invalid example index #{i}" unless (0...CASES.size).cover?(i)

        yield check(i, :value, GuardCases.source(i, :value))
        yield check(i, :condition, GuardCases.source(i, :condition))
      end
    end

    private

    def check(index, use, before)
      after = before.sub('&.', '.')
      row = { index: index, use: use, source: before }
      if use == :condition
        row.merge!(corrections(before, after))
        return row unless row[:safe] || row[:all]
      end
      plain = decision(@audit, before, after)
      stack = decision(@preserved, before, after)
      raise "lost a match for #{before}" if plain && plain != stack

      row.merge!(matched_by: plain, with_preserved_stack: stack)
      report = observations(before, after)
      raise "accepted difference #{row.merge(report).inspect}" if stack && report[:first]

      row.merge(report)
    end

    def decision(audit, before, after)
      result = audit.review(PATH, before, after)
      raise "unsupported input #{before}" unless result[:matched_by] || result[:reason] == 'ISeq'

      result[:matched_by]
    end

    def corrections(before, after)
      row = @replay.replay(cop: COP, versions: [before])
      raise "failed to replay #{before}" if !row || row[:error] || row[:unsupported]

      modes = row.values_at(:safe_mode, :all_mode)
      raise "unexpected replacement for #{before}" unless modes.compact.all? { |pair| pair == [before, after] }

      { safe: !modes.first.nil?, all: !modes.last.nil? }
    end

    def observations(before, after)
      a, b = [before, after].map { |src| Class.new(Probe).tap { |c| c.class_eval(src, PATH, 1) }.new }
      profiles = @profiles.to_h { |profile| [profile, observe(a, b, profile)] }
      { runs: INPUTS.size * profiles.size, differences: profiles.values.sum { |r| r[:differences] },
        first: profiles.values.find { |r| r[:first] }&.fetch(:first), profiles: profiles }
    end

    def observe(original, corrected, profile)
      first = nil
      calls = [0, 0]
      differences = INPUTS.count do |input|
        x = original.observe(profile, *input)
        y = corrected.observe(profile, *input)
        calls[0] += x[1].size
        calls[1] += y[1].size
        first ||= { profile: profile, input: input, before: x, after: y, calls: [x[1].size, y[1].size] } if x != y
        x != y
      end
      { runs: INPUTS.length, differences: differences, calls: calls, first: first }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  options = {}
  OptionParser.new do |parser|
    parser.banner = 'Usage: ruby guard_matrix.rb [--second-nil] CHECKER [INDEX ...]'
    parser.on('--second-nil', 'Return nil only on the second call') { options[:profiles] = [:second_nil] }
    parser.parse!(ARGV)
    abort parser.to_s if ARGV.empty?
  end
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  binary = ARGV.shift
  options[:indices] = ARGV.map { |i| Integer(i, 10) } unless ARGV.empty?
  CopAudit::GuardMatrix.run(binary, **options) { |row| puts JSON.generate(row) }
end
