# frozen_string_literal: true

require_relative 'branch_choices'

# The common call records an effect, can fail or cause a retry, and
# returns nil or 0 in the controls that violate a result contract.
class BooleanResults < BranchChoices
  FORMS = {
    positive: ['value = source? ? true : false', 'value = source?'],
    inverse: ['value = source? ? false : true', 'value = !source?'],
    keep: ['value = source? ? true : fallback', 'value = source? || fallback'],
    twice: ["first = source? ? true : false\nsave(first)\nvalue = source? ? false : true",
            "first = source?\nsave(first)\nvalue = !source?"],
    tail: ['source? ? true : false', 'source?']
  }.freeze
  LAWS = %w[unobserved-branch-polls unobserved-forward-jumps boolean:source? boolean-negation].freeze
  INPUTS = %i[positive negative error interrupt restart second_error second_false fallback_error nil zero].freeze

  def self.definition(kind, side)
    wrap(kind, FORMS.fetch(kind).fetch(side).gsub("\n", "\n    "))
  end

  def source?
    record(:miss)
    restart
    raise Interrupt if @input == :interrupt
    raise ArgumentError if @input == :error || (@round == 1 && @input == :second_error)
    return if @input == :nil # rubocop:disable Style/ReturnNilInPredicateMethodDefinition -- deliberate counterexample
    return 0 if @input == :zero

    !(%i[negative fallback_error].include?(@input) || (@round == 1 && @input == :second_false))
  end

  # Expected values and live stacks at each branch or jump in probe.
  class Expected < BranchChoices::Expected
    TAGS = { true => 't', false => 'f', nil => 'n', 0 => '0' }.freeze

    def input(second)
      case @input
      when :interrupt then throw :stop, :interrupt
      when :error then throw :stop, :error
      when :second_error then throw :stop, :error if second
      when :negative, :fallback_error then return false
      when :second_false then return false if second
      when :nil then return nil
      when :zero then return 0
      end
      true
    end

    def keep(value)
      if value
        poll(TAGS.fetch(value) * 2) unless @before
        return @before ? true : value
      end

      @events << :fallback
      throw :stop, :error if @input == :fallback_error

      :alt
    end

    def read(second)
      @events << :miss
      value = input(second)
      inverse = @form == :inverse || second
      result = inverse ? !value : value
      if @before
        if value
          poll(inverse ? 'jf' : 'jt') unless @form == :tail
        else
          poll(TAGS.fetch(value))
        end
        result = result ? true : false
      end
      @form == :keep ? keep(value) : result
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  BooleanResults.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, injections: (0..5).to_a, jumps: true) do |rows, inject|
    BooleanResults.check(rows, inject)
  end
  puts "#{count} boolean results including raised calls, retry, truthy non-booleans and interrupt delivery"
end
