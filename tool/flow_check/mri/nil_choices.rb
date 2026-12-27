# frozen_string_literal: true

require_relative 'branch_choices'

# Exercise an input producing nil, false or an object, then a separate
# boolean-returning call. Argument and send both have observable effects.
class NilChoices < BranchChoices
  FORMS = {
    direct: 'target&.ready?(argument)',
    nested: 'target&.through&.ready?(argument)',
    tail: 'target&.ready?(argument)'
  }.freeze
  LAWS = %w[unobserved-branch-polls boolean:ready?/1].freeze
  INPUTS = %i[yes no nil inner_nil negative error argument_error interrupt restart fallback_error opaque].freeze

  def self.definition(kind, side)
    head = FORMS.fetch(kind)
    body = side.zero? ? "#{head} ? true : fallback" : "#{head} || fallback"
    wrap(kind, kind == :tail ? body : "value = #{body}")
  end

  def target
    record(:miss)
    restart
    return if @input == :nil
    return false if @input == :negative

    self
  end

  def through
    record(:through)
    self unless @input == :inner_nil
  end

  def argument
    record(:argument)
    raise ArgumentError if @input == :argument_error

    @input
  end

  def ready?(value)
    record(:ready)
    raise Interrupt if value == :interrupt
    raise ArgumentError if value == :error
    return 0 if value == :opaque

    !%i[no fallback_error].include?(value)
  end

  def execute(...)
    super
  rescue NoMethodError => e
    raise unless e.receiver == false && %i[through ready?].include?(e.name)

    :missing
  end

  # The first jump sees the receiver twice. On a nil receiver neither
  # the argument nor the method is evaluated. False proceeds to the send.
  class Expected < BranchChoices::Expected
    def absent
      poll('nn')
      fallback(false)
    end

    def answer
      @events << :ready
      throw :stop, :interrupt if @input == :interrupt
      throw :stop, :error if @input == :error
      return fallback(true) if %i[no fallback_error].include?(@input)

      actual = @input == :opaque ? 0 : true
      if @before
        poll('jt') unless @form == :tail
        true
      else
        poll(@input == :opaque ? '00' : 'tt')
        actual
      end
    end

    def read(_second)
      @events << :miss
      return absent if @input == :nil

      if @form == :nested
        throw :stop, :missing if @input == :negative

        @events << :through
        return absent if @input == :inner_nil
      end

      @events << :argument
      throw :stop, :error if @input == :argument_error
      throw :stop, :missing if @input == :negative

      answer
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  NilChoices.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, injections: (0..5).to_a, jumps: true) do |rows, inject|
    NilChoices.check(rows, inject)
  end
  puts "#{count} nil guards with arguments, missing methods, failures, retry and injected interrupts"
end
