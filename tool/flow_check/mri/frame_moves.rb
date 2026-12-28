# frozen_string_literal: true

# Only run the fixed templates on the instrumented MRI. Compare each
# poll, its inputs at branches, handler order and all Ruby-level effects.
class FrameMoves
  PATH = '<queneau-vm-test>'
  PAIR = ['a,b=read(x),y', 'a=read(x); b=y'].freeze
  CHOICE = ['if take?; return a; else; return nil; end', 'return a if take?; nil'].freeze
  BODIES = {
    allocation: 'ASSIGN; factory.new(@log,a,b); RETURN[a,b]',
    twice: 'while more?; ASSIGN; visit(a,b); end; RETURN[a,b]',
    outer: 'b=nil; remember(binding); 2.times { ASSIGN; visit(a,b) }; RETURNb',
    choice: 'ASSIGN; CHOICE',
    handler: 'begin; ASSIGN; visit(a,b); rescue Again; recovered; retry; ensure; save(a,b); end'
  }.freeze
  INPUTS = { allocation: %i[normal override fail], twice: %i[normal fail], outer: %i[normal update fail],
             handler: %i[normal retry fail], choice: %i[yes no] }.freeze
  POINTS = %w[none branch1 branch2 method-leave rescue-miss rescue-pop ensure-pop method-pop
              block-leave second-leave block-pop].freeze

  class Again < StandardError; end

  # MRI may take the fast path through opt_new.
  class Regular
    def initialize(log, left, right)
      log << [:initialize, left, right]
    end
  end

  # The fallback must reach this method and skip initialize.
  class Override
    def self.new(log, left, right)
      log << [:override, left, right]
    end
  end

  # Unwind immediately after allocation.
  class Failure
    def initialize(log, left, right)
      log << [:failure, left, right]
      raise ArgumentError
    end
  end

  def self.source(kind, side)
    body = BODIES.fetch(kind).sub('ASSIGN', PAIR.fetch(side)).sub('RETURN', side.zero? ? 'return ' : '')
    body = body.sub('CHOICE', CHOICE.fetch(side))
    "class FrameMoves; def probe(x,y,factory); #{body}; end; end"
  end

  def remember(scope)
    @scope = scope
  end

  def read(value)
    @log << :read
    @count += 1
    @scope.local_variable_set(:y, nil) if @input == :update && @count == 2
    value + @count
  end

  def visit(left, right)
    @log << [:visit, left, right]
    raise Again if @input == :retry && @count == 1
    raise ArgumentError if @input == :fail && (@kind == :handler || @count == 2)

    right
  end

  def more?
    @count < 2
  end

  def take?
    @log << :test
    @input == :yes
  end

  def recovered
    @log << :recovered
  end

  def save(left, right)
    @log << [:ensure, left, right]
  end

  def run(kind, input)
    @log = []
    @count = 0
    @kind = kind
    @input = input
    factory = { override: Override, fail: Failure }.fetch(input, Regular)
    [probe(7, false, factory), @log]
  rescue Interrupt, StandardError => e
    [e.class.name, @log]
  end

  def self.samples
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    INPUTS.each do |kind, inputs|
      2.times do |side|
        RubyVM::InstructionSequence.compile_prism(source(kind, side), PATH, PATH, 1, options).eval
        inputs.each do |input|
          warn "S #{kind} #{side} #{input}"
          warn "R #{new.run(kind, input).inspect}"
        end
      end
    end
  end

  def self.collect(ruby, point, specialized)
    n = { 'branch1' => 1, 'branch2' => 2 }.fetch(point, 0)
    second = point == 'second-leave'
    env = BranchSamples.environment(n, jumps: true, specialized: specialized, handler_jumps: true, nested: true)
                       .merge('QUENEAU_TEST_UNWIND' => second ? 'block-leave' : point,
                              'QUENEAU_TEST_SECOND' => second ? '1' : nil)
    _, trace, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--samples')
    abort trace unless status.success?

    key = nil
    trace.each_line(chomp: true).with_object({}) do |line, rows|
      case line
      when /\AS (\w+) (\d) (\w+)\z/
        key = [Regexp.last_match(1).to_sym, Regexp.last_match(2).to_i, Regexp.last_match(3).to_sym]
        rows[key] = []
      when /\AH (\w+) \d+\z/ then rows.fetch(key) << "H #{Regexp.last_match(1)}"
      when /\A[BKPQR]( |\z)/ then rows.fetch(key) << line
      end
    end
  end

  def self.check_basics(rows)
    outcomes = rows.transform_values(&:last)
    expected = {
      %i[allocation normal] => 'R [[8, false], [:read, [:initialize, 8, false]]]',
      %i[allocation override] => 'R [[8, false], [:read, [:override, 8, false]]]',
      %i[allocation fail] => 'R ["ArgumentError", [:read, [:failure, 8, false]]]',
      %i[twice fail] => 'R ["ArgumentError", [:read, [:visit, 8, false], :read, [:visit, 9, false]]]',
      %i[outer normal] => 'R [false, [:read, [:visit, 8, false], :read, [:visit, 9, false]]]',
      %i[outer update] => 'R [nil, [:read, [:visit, 8, false], :read, [:visit, 9, nil]]]',
      %i[outer fail] => 'R ["ArgumentError", [:read, [:visit, 8, false], :read, [:visit, 9, false]]]',
      %i[choice yes] => 'R [8, [:read, :test]]',
      %i[choice no] => 'R [nil, [:read, :test]]',
      %i[handler retry] => 'R [false, [:read, [:visit, 8, false], :recovered, ' \
                           ':read, [:visit, 9, false], [:ensure, 9, false]]]',
      %i[handler fail] => 'R ["ArgumentError", [:read, [:visit, 8, false], [:ensure, 8, false]]]'
    }
    expected.each do |(kind, input), want|
      got = outcomes.fetch([kind, 0, input])
      abort "#{kind}/#{input} #{got.inspect}" unless got == want
    end
  end

  def self.check_traces(rows, point)
    INPUTS.each do |kind, inputs|
      inputs.each do |input|
        l, r = [0, 1].map { |side| rows.fetch([kind, side, input]) }
        abort "#{kind}/#{input} at #{point}: #{l.inspect} #{r.inspect}" unless l == r && l.last.start_with?('R ')
      end
    end
  end

  def self.check(ruby)
    POINTS.product([false, true]).sum do |point, specialized|
      rows = collect(ruby, point, specialized)
      check_traces(rows, point)
      if point == 'none'
        check_basics(rows)
      elsif point == 'second-leave'
        expected = 'R ["Interrupt", [:read, [:visit, 8, false], :read, [:visit, 9, nil]]]'
        abort 'missed the second block exit' unless rows.fetch([:outer, 0, :update]).last == expected
      elsif rows.values.none? { |sample| sample.last.include?('"Interrupt"') }
        abort "injection never fired at #{point}"
      end
      rows.size
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  FrameMoves.samples
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  puts "#{FrameMoves.check(ARGV.fetch(0))} local write and return executions with polls and unwinding"
end
