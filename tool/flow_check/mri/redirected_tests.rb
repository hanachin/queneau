# frozen_string_literal: true

# Redirected nil edges in a chain. Observe the argument to the final
# call, the sequence of effects, and real branch polls before and after.
class RedirectedTests
  PATH = '<queneau-vm-test>'
  FORMS = {
    simple: 'source&.pick.finish(last)',
    chain: 'source&.pick.middle.finish(last)',
    earlier: 'source&.pick&.middle.finish(last)',
    operator: 'source&.pick.+(first).finish(last)',
    argument: 'source&.pick(first, &callback).middle.finish(last)',
    yields: 'source&.pick(first) { |n| visit(n) }.middle.finish(last)'
  }.freeze
  LAWS = %w[non-nil:source non-nil:pick non-nil:middle non-nil:pick/1/block
            non-nil:pick/1/blockarg non-nil:+/1].freeze
  INPUTS = %i[ok raised interrupted first_error conversion_error second_yield last_error false_source false_pick
              false_middle nil_source nil_pick nil_middle].freeze

  def self.definition(kind, side)
    expr = FORMS.fetch(kind)
    expr = expr.gsub(/(?<!&)\./, '&.') if side == 1
    <<~RUBY
      class RedirectedTests
        def probe
          before? || fallback
          item = #{expr}
          after? || fallback
          item
        rescue NoMethodError
          :missing
        rescue ArgumentError
          :error
        rescue Interrupt
          :interrupt
        ensure
          @events << :ensure
        end
      end
    RUBY
  end

  def initialize(input)
    @input = input
    @events = []
  end

  def before?
    @events << :before
    true
  end

  def after?
    @events << :after
    true
  end

  def value(name)
    @events << name
    return nil if @input == :"nil_#{name}"
    return false if @input == :"false_#{name}"

    self
  end

  def source
    value(:source)
  end

  def first
    @events << :first
    raise ArgumentError if @input == :first_error
  end

  def callback
    @events << :callback
    self
  end

  def to_proc
    @events << :conversion
    raise ArgumentError if @input == :conversion_error

    method(:visit).to_proc
  end

  def +(*)
    value(:middle)
  end

  def visit(number)
    @events << number
    raise ArgumentError if @input == :second_yield && number == 2
  end

  def pick(*)
    @events << :start
    raise ArgumentError if @input == :raised
    raise Interrupt if @input == :interrupted

    if block_given?
      yield 1
      yield 2
    end
    value(:pick)
  end

  def middle
    value(:middle)
  end

  def last
    @events << :last
    raise ArgumentError if @input == :last_error

    :done
  end

  def finish(result)
    @events << :finish
    result
  end

  def sample
    "#{probe.inspect} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    FORMS.each_key do |kind|
      [0, 1].each do |side|
        RubyVM::InstructionSequence.compile_prism(definition(kind, side), PATH, PATH, 1, **options).eval
        INPUTS.each do |input|
          warn "S #{kind} #{side} #{input}"
          warn "R #{new(input).sample}"
        end
      end
    end
  end

  # Predict which side of each pair is interrupted first.
  module Outcomes
    def self.breaks_law?(kind, input)
      %i[nil_source nil_pick].include?(input) || (input == :nil_middle && kind != :simple)
    end

    def self.difference?(kind, input, inject)
      return false if inject == 1

      both_jump = input == :nil_source || (input == :nil_pick && kind == :earlier)
      breaks_law?(kind, input) && !(inject == 2 && both_jump)
    end

    def self.check(rows, inject)
      FORMS.keys.product(INPUTS).each do |kind, input|
        old = rows.fetch([kind, 0, input])
        changed = rows.fetch([kind, 1, input])
        ok = if difference?(kind, input, inject)
               old.last.first == ':missing' && changed.last.first == (inject.zero? ? 'nil' : ':interrupt')
             else
               old == changed
             end
        abort "redirect #{[kind, input, inject, old, changed].inspect}" unless ok
      end
      check_events(rows, inject)
    end

    def self.check_events(rows, inject)
      events = %w[before source first start 1 2 pick middle last finish after]
      want = case inject
             when 1 then [%w[t], [':interrupt', 'before,ensure']]
             when 2 then [%w[t t], [':interrupt', (events + %w[ensure]).join(',')]]
             else [%w[t t], [':done', (events + %w[ensure]).join(',')]]
             end
      abort "missing events at #{inject}" unless rows.fetch([:yields, 0, :ok]) == want
      return if inject == 1

      bad = [%w[t], [':error', 'before,source,first,callback,conversion,ensure']]
      abort 'expected an exception in to_proc' unless rows.fetch([:argument, 0, :conversion_error]) == bad
      full = want.last.last.sub('first,start', 'first,callback,conversion,start')
      abort 'missing to_proc' unless rows.fetch([:argument, 0, :ok]) == [want.first, [want.last.first, full]]
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  RedirectedTests.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, injections: [0, 1, 2, 3], jumps: true,
                                    &RedirectedTests::Outcomes.method(:check))
  puts "#{count} redirected tests with and without the declared return guarantees"
end
