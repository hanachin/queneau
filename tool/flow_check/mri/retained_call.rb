# frozen_string_literal: true

# The retained send can have effects, evaluate arguments or invoke the
# same block more than once. Only normal returns license a skipped test.
class RetainedCall
  PATH = '<queneau-vm-test>'
  FORMS = {
    plain: 'one(first, second)',
    literal: 'one { |n| visit(n) }',
    both: 'one(first, second) { |n| visit(n) }',
    nested: 'one(first) { |n| twice { visit(n) } }',
    skip: 'one { |n| next if n.zero?; visit(n) }',
    escape: 'one { break nil }'
  }.freeze
  LAWS = %w[pure:source non-false:source non-nil:one/2 non-nil:one/0/block
            non-nil:one/2/block non-nil:one/1/block].freeze
  INPUTS = %i[ok no_source first_error second_interrupt call_error visit_error visit_interrupt
              nil_result false_result].freeze

  def self.definition(kind, side)
    call = FORMS.fetch(kind)
    expr = side.zero? ? "source && source.#{call}.perform" : "source&.#{call}&.perform"
    <<~RUBY
      class RetainedCall
        def probe
          #{expr}
        rescue ArgumentError
          :error
        rescue Interrupt
          :interrupt
        rescue NoMethodError
          :missing
        ensure
          @events << :ensure
        end
      end
    RUBY
  end

  def initialize(input)
    @events = [:start]
    @input = input
  end

  def source
    self unless @input == :no_source
  end

  def first
    @events << :first
    raise ArgumentError if @input == :first_error

    1
  end

  def second
    @events << :second
    raise Interrupt if @input == :second_interrupt

    2
  end

  def one(*args)
    @events << :"call#{args.join}"
    raise ArgumentError if @input == :call_error

    if block_given?
      yield 0
      yield 1
    end
    @events << :returned
    return nil if @input == :nil_result
    return false if @input == :false_result

    self
  end

  def twice
    yield
    yield
  end

  def visit(number)
    @events << :"visit#{number}"
    return if number.zero?

    raise ArgumentError if @input == :visit_error
    raise Interrupt if @input == :visit_interrupt
  end

  def perform
    @events << :perform
    :done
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

  EVENTS = {
    plain: %i[first second call12 returned],
    literal: %i[call visit0 visit1 returned],
    both: %i[first second call12 visit0 visit1 returned],
    nested: %i[first call1 visit0 visit0 visit1 visit1 returned],
    skip: %i[call visit1 returned],
    escape: %i[call]
  }.freeze
  STOP = {
    first_error: %i[first error], second_interrupt: %i[second interrupt],
    visit_error: %i[visit1 error], visit_interrupt: %i[visit1 interrupt]
  }.freeze

  def self.outcome(kind, side, input, events)
    return :nil if input == :no_source

    stop, value = STOP[input]
    EVENTS.fetch(kind).each do |event|
      events << event
      return value if event == stop
      return :error if input == :call_error && event.start_with?('call')
    end
    return side.zero? ? :missing : :nil if kind == :escape || input == :nil_result
    return :missing if input == :false_result

    events << :perform
    :done
  end

  def self.check(rows, inject)
    FORMS.keys.product([0, 1], INPUTS).each do |kind, side, input|
      actual = rows.fetch([kind, side, input])
      events = [:start]
      result = outcome(kind, side, input, events)
      polls = result == :nil ? ['nn'] : []
      result = :interrupt if polls.any? && inject.positive?
      value = result == :nil ? 'nil' : result.inspect
      want = [polls, [value, (events << :ensure).join(',')]]
      abort "retained #{[kind, side, input, inject, want, actual].inspect}" unless actual == want
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  RetainedCall.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, jumps: true, &RetainedCall.method(:check))
  puts "#{count} retained calls with effects, arguments, repeated yields, failures, interrupts and break"
end
