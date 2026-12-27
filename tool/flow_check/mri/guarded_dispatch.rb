# frozen_string_literal: true

require_relative 'nil_dispatch'

# A -> B -> C is checked again as A -> C. On a false or nil input
# the second read is skipped. On success a cache hit must preserve
# the original operand and state. Some inputs violate that promise.
class GuardedDispatch < NilDispatch
  FORMS = {
    local_safe: 'item', local_direct: 'item',
    cache_safe: 'source', cache_direct: 'source'
  }.freeze
  LAWS = [*NilDispatch::LAWS, 'non-false:local:item', 'non-false:source', 'unobserved-repeat:source'].freeze
  INPUTS = [*NilDispatch::INPUTS, :changed, :hit_error, :hit_interrupt].freeze

  def self.definition(kind, side)
    name = FORMS.fetch(kind)
    test = if side.zero?
             "#{name} && #{name}.respond_to?(:work)"
           elsif kind.to_s.end_with?('_safe')
             "#{name}&.respond_to?(:work)"
           else
             "#{name}.respond_to?(:work)"
           end
    init = "item = source\n    " if name == 'item'
    wrap(kind, "#{init}if #{test}\n      action\n    end\n    value = :done")
  end

  def source
    return hit if @memo

    @memo = super
  end

  def hit
    return if @input == :changed

    super
  end

  # Simulate the guard, the cache hit and the retained test independently.
  class Expected < NilDispatch::Expected
    def read(_second)
      @events << :miss
      throw :stop, :error if @input == :error
      throw :stop, :interrupt if @input == :interrupt

      case @input
      when :nil then absent
      when :negative then poll('f')
      else dispatch
      end
      :done
    end

    def absent
      if @before
        poll('n')
      elsif @form.to_s.end_with?('_safe')
        poll('nn')
        poll('n')
      else
        poll('f')
      end
    end

    def changed?
      return false unless @before && @form.to_s.start_with?('cache')

      throw :stop, :error if @input == :hit_error
      throw :stop, :interrupt if @input == :hit_interrupt
      @input == :changed
    end

    def dispatch
      return poll('f') if changed?

      @events << :send
      throw :stop, :error if @input == :send_error
      throw :stop, :interrupt if @input == :send_interrupt
      return poll('f') if @input == :no

      @events << :action
      throw :stop, :error if @input == :action_error
      throw :stop, :interrupt if @input == :action_interrupt
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  GuardedDispatch.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, injections: (0..5).to_a, jumps: true) do |rows, inject|
    GuardedDispatch.check(rows, inject)
  end
  puts "#{count} guarded dispatch paths with optional calls, repeated reads and injected interrupts"
end
