# frozen_string_literal: true

require_relative 'assumptions'
require_relative 'conditions'

module CopAudit
  # Only the fixed method bodies below are executed. No input files,
  # analyzer responses or correction text are passed to class_eval.
  class GuardMatrix
    COP = 'Lint/RedundantSafeNavigation'
    PATH = 'example.rb'
    GUARDS = ['x', 'y', '(y=x)', '(x=y)', '(x = audit)', '(x ? y : false)', '(y ? x : nil)', '(x ||= y)'].freeze
    WRITES = ['', 'x=y;', 'y=x;', 'x=false;', 'y=nil;', 'audit;', 'x=audit;', 'y=audit;', 'x=y if x;'].freeze
    RECEIVERS = ['x', 'y', '(x=y)', '(y=x)', '(x ? false : 1)', '(x ? nil : 1)', '(x=false)', '(y=nil)'].freeze
    SENDS = ['&.to_s', '&.respond_to?(:itself)', '&.respond_to?(audit)'].freeze
    VALUES = [true, false, nil, 42].freeze
    INPUTS = VALUES.product(VALUES, %i[none x y both raise interrupted]).freeze
    PROFILES = %i[itself first_nil always_nil].freeze
    CASES = GUARDS.product(WRITES, RECEIVERS, SENDS).each(&:freeze).freeze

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

        :itself
      end
    end

    def self.run(binary, indices: 0...CASES.size, &)
      path = File.expand_path(binary)
      checker = Queneau::Lean::Checker.new(path)
      preserved = Queneau::Lean::Checker.new(path, assume: ['preserved-stack'])
      Dir.mktmpdir do |dir|
        Dir.chdir(dir) do
          File.write('.rubocop.yml', "AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n")
          RuboCop::PathUtil.reset_pwd
          new(checker, preserved).each(indices, &)
        end
      end
      checker.finish!
      preserved.finish!
    ensure
      checker&.close
      preserved&.close
    end

    def initialize(checker, preserved)
      @audit = Conditions.new(checker)
      @preserved = Conditions.new(preserved)
      @replay = ModePairs.new(PATH)
    end

    def each(indices = 0...CASES.size)
      indices.each do |i|
        raise ArgumentError, "invalid example index #{i}" unless (0...CASES.size).cover?(i)

        guard, write, receiver, call = CASES.fetch(i)
        prefix = "def f(x,y); remember(binding); if #{guard}; #{write} "
        expression = "#{receiver}#{call}"
        yield check(i, :value, "#{prefix}#{expression}; else; :other; end; end\n")
        yield check(i, :condition, "#{prefix}return 42 if #{expression}; else; :other; end; 0; end\n")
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
      profiles = PROFILES.to_h { |profile| [profile, observe(a, b, profile)] }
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
  abort 'Usage: ruby guard_matrix.rb CHECKER [INDEX ...]' if ARGV.empty?
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  binary = ARGV.shift
  options = ARGV.empty? ? {} : { indices: ARGV.map { |i| Integer(i, 10) } }
  CopAudit::GuardMatrix.run(binary, **options) { |row| puts JSON.generate(row) }
end
