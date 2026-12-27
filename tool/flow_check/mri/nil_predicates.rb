# frozen_string_literal: true

require_relative 'nil_dispatch'

# Exact nil checks also dispatch on false. All six sources store the
# return value. A truth test alone cannot justify replacing that value.
class NilPredicates < NilDispatch
  FORMS = {
    method: 'unless item.nil?', equal: 'unless item == nil', case_equal: 'unless item === nil',
    inverse: 'if item != nil', negate: 'if !item.nil?', chain: 'unless !!item.nil?'
  }.freeze
  INPUTS = %i[nil negative positive no zero error interrupt restart send_error send_interrupt
              pretends_nil guard_error guard_interrupt].freeze
  LAWS = %w[unobserved-branch-polls unobserved-forward-jumps nil-comparison boolean-negation].freeze

  def self.definition(kind, side)
    expr = if side.zero?
             "(item.respond_to?(:work) #{FORMS.fetch(kind)})"
           else
             'item&.respond_to?(:work)'
           end
    wrap(kind, "item = source\n    value = #{expr}")
  end

  def nil?
    raise ArgumentError if @input == :guard_error
    raise Interrupt if @input == :guard_interrupt

    @input == :pretends_nil
  end

  def ==(other)
    return super unless other.nil?

    nil?
  end
  alias === ==

  # Polls are predicted independently of the disassembled bytecode.
  class Expected < BranchChoices::Expected
    def inverse?
      %i[inverse negate].include?(@form)
    end

    def absent
      original = inverse? ? 'f' : 'jn'
      poll(@before ? original : 'nn')
      nil
    end

    def acquire
      @events << :miss
      throw :stop, :error if @input == :error || (@before && @input == :guard_error)
      throw :stop, :interrupt if @input == :interrupt || (@before && @input == :guard_interrupt)
      @input == :nil || (@before && @input == :pretends_nil)
    end

    def read(_second)
      return absent if acquire

      poll('f') if @before && !inverse?
      value = send_result
      poll({ true => 'jt', false => 'jf', 0 => 'j0' }.fetch(value)) if @before && inverse?
      value
    end

    def send_result
      return false if @input == :negative

      @events << :send
      throw :stop, :error if @input == :send_error
      throw :stop, :interrupt if @input == :send_interrupt
      return 0 if @input == :zero

      @input != :no
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  NilPredicates.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, injections: (0..5).to_a, jumps: true) do |rows, inject|
    NilPredicates.check(rows, inject)
  end
  puts "#{count} nil checks with live false receivers, custom predicates, handlers and interrupts"
end
