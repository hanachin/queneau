# frozen_string_literal: true

require_relative 'branch_choices'

# nil reaches the same conditional via a skipped call or an extra
# call. Other receivers can have effects, raise, or retry normally.
class NilDispatch < BranchChoices
  FORMS = {
    local: "item = source\nif item&.respond_to?(:work)",
    assigned: 'if (item = source)&.respond_to?(:work)',
    inverse: "item = source\nunless item&.respond_to?(:work)"
  }.freeze
  INPUTS = %i[nil negative positive no zero error interrupt restart send_error send_interrupt
              action_error action_interrupt].freeze
  LAWS = %w[unobserved-branch-polls nil-result:respond_to?/sym/work:false].freeze

  def self.definition(kind, side)
    test = FORMS.fetch(kind)
    test = test.sub('&.', '.') if side == 1
    body = "#{test}\n  action\nend\nvalue = :done".gsub("\n", "\n    ")
    wrap(kind, body)
  end

  def source
    record(:miss)
    restart
    raise ArgumentError if @input == :error
    raise Interrupt if @input == :interrupt
    return if @input == :nil
    return false if @input == :negative

    self
  end

  def respond_to?(name, ...)
    return super unless name == :work

    record(:send)
    raise ArgumentError if @input == :send_error
    raise Interrupt if @input == :send_interrupt
    return 0 if @input == :zero

    @input != :no
  end

  def action
    record(:action)
    raise ArgumentError if @input == :action_error
    raise Interrupt if @input == :action_interrupt
  end

  # Predict the two tests separately, including the stack before each pop.
  class Expected < BranchChoices::Expected
    def reply
      @events << :miss
      throw :stop, :error if @input == :error
      throw :stop, :interrupt if @input == :interrupt
      return false if @input == :negative

      if @input == :nil
        return false unless @before

        poll('nn')
        return
      end
      @events << :send
      throw :stop, :error if @input == :send_error
      throw :stop, :interrupt if @input == :send_interrupt
      return 0 if @input == :zero

      @input != :no
    end

    def read(_second)
      answer = reply
      if @form == :inverse ? answer : !answer
        poll({ nil => 'n', false => 'f', true => 't', 0 => '0' }.fetch(answer))
      else
        @events << :action
        throw :stop, :error if @input == :action_error
        throw :stop, :interrupt if @input == :action_interrupt
      end
      :done
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  NilDispatch.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, injections: (0..5).to_a, jumps: true) do |rows, inject|
    NilDispatch.check(rows, inject)
  end
  puts "#{count} nil dispatch paths with shared tests, calls, retry and injected interrupts"
end
