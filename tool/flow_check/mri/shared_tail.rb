# frozen_string_literal: true

require_relative 'branch_choices'

# One predicate changes direction. In a non-tail position MRI also
# removes an old jump after finish. The store adds a new one before
# the assignment and removes another one just after it.
class SharedTail < BranchChoices
  FORMS = { tail: false, protected: false, store: true }.freeze
  LAWS = %w[unobserved-branch-polls unobserved-forward-jumps].freeze
  INPUTS = %i[yes no nil zero restart error interrupt prepare_error finish_error other].freeze

  def self.definition(kind, side)
    lines = ['if source']
    lines << '  finish' if side.zero?
    lines.push('else', '  prepare')
    lines << '  finish' if side.zero?
    lines << 'end'
    lines << 'finish' unless side.zero?
    if FORMS.fetch(kind)
      lines.concat(if side.zero?
                     ['if choose?', '  @choice = 1', 'else', '  @choice = 2', 'end']
                   else
                     ['@choice = if choose?', '  1', 'else', '  2', '          end']
                   end)
    end
    wrap(kind, lines.join("\n    ")).sub("    value\n", "    :done\n")
  end

  def source
    record(:miss)
    restart
    raise ArgumentError if @input == :error
    raise Interrupt if @input == :interrupt
    return if @input == :nil
    return 0 if @input == :zero

    !%i[no prepare_error other].include?(@input)
  end

  def prepare
    record(:prepare)
    raise ArgumentError if @input == :prepare_error
  end

  def finish
    record(:finish)
    raise ArgumentError if @input == :finish_error

    :done
  end

  def choose?
    record(:choose)
    @input != :other
  end

  def sample(explicit)
    "#{super} #{@choice.inspect}"
  end

  # Predict each checkpoint and the value left in the field on every exit.
  class Expected < BranchChoices::Expected
    def result
      polls, fields = super
      [polls, fields << @choice.inspect]
    end

    def store
      @events << :choose
      if @input == :other
        poll('f')
        @choice = 2
      else
        poll('j1') unless @before
        @choice = 1
        poll('j') if @before
      end
    end

    def condition
      @events << :miss
      case @input
      when :error then throw :stop, :error
      when :interrupt then throw :stop, :interrupt
      when :nil then nil
      when :no, :prepare_error, :other then false
      when :zero then 0
      else true
      end
    end

    def select_path(value)
      if value
        poll(@input == :zero ? '0' : 't') unless @before
      else
        poll(value.nil? ? 'n' : 'f') if @before
        @events << :prepare
        throw :stop, :error if @input == :prepare_error
      end
    end

    def read(_second)
      value = condition
      select_path(value)
      @events << :finish
      throw :stop, :error if @input == :finish_error
      poll('j') if @before && value && @form != :tail
      store if @form == :store
      :done
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  SharedTail.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, injections: (0..6).to_a, jumps: true) do |rows, inject|
    SharedTail.check(rows, inject)
  end
  puts "#{count} shared tails including unpaired jumps, assignment, exceptions, retry and injected interrupts"
end
