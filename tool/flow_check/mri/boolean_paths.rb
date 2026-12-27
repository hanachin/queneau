# frozen_string_literal: true

require_relative 'branch_choices'

# All three calls can have an effect. Only the calls reached along
# the chosen path may run, including after rescue and retry.
class BooleanPaths < BranchChoices
  FORMS = {
    both: ['value = foo? && bar? ? true : false', 'value = foo? && bar?'],
    either: ['value = foo? || bar? ? true : false', 'value = foo? || bar?'],
    all_three: ['value = foo? && bar && baz? ? true : false', 'value = foo? && bar && baz?'],
    or_group: ['value = foo? || (bar && baz?) ? true : false', 'value = foo? || (bar && baz?)'],
    and_group: ['value = (foo? || bar) && baz? ? true : false', 'value = (foo? || bar) && baz?'],
    last_or: ['value = foo? && bar? || baz? ? true : false', 'value = foo? && bar? || baz?'],
    not_both: ['value = foo? && bar? ? false : true', 'value = !(foo? && bar?)'],
    neither: ['value = foo? || bar? ? false : true', 'value = !(foo? || bar?)']
  }.freeze
  LAWS = %w[unobserved-branch-polls unobserved-forward-jumps boolean-negation
            non-nil:bar boolean:foo? boolean:bar? boolean:baz?].freeze
  VALUES = { 't' => true, 'f' => false, 'n' => nil, '0' => 0 }.freeze
  INPUTS = (VALUES.keys.repeated_permutation(3).map { |xs| xs.join.to_sym } +
            %i[ett itt rtt tet tit trt fet fit frt tte tti ttr fte fti ftr tfe tfi tfr]).freeze

  def self.definition(kind, side)
    wrap(kind, FORMS.fetch(kind).fetch(side))
  end

  def call_at(index)
    record(%i[foo bar baz].fetch(index))
    case code = @input.to_s[index]
    when 'e' then raise ArgumentError
    when 'i' then raise Interrupt
    when 'r'
      return true if @retried

      @retried = true
      raise Again
    else VALUES.fetch(code)
    end
  end

  def foo?
    call_at(0)
  end

  def bar
    call_at(1)
  end
  alias bar? bar

  def baz?
    call_at(2)
  end

  # Model short circuiting and the stack seen by MRI separately.
  # With a shared destination an operand may be tested twice. A jump
  # to the assignment carries the new boolean and a taken test carries
  # either the original operand or two copies of it.
  class Expected < BranchChoices::Expected
    def operand(index)
      @events << %i[foo bar baz].fetch(index)
      case code = @input.to_s[index]
      when 'e' then throw :stop, :error
      when 'i' then throw :stop, :interrupt
      when 'r'
        return true if @events.include?(:retry)

        throw :again
      else VALUES.fetch(code)
      end
    end

    def taken(value, duplicate = !@before)
      poll(VALUES.key(value) * (duplicate ? 2 : 1))
      value
    end

    def last(index)
      result = operand(index)
      taken(result) if @before && !result
      result
    end

    def both(left)
      return taken(left) unless left

      @form == :last_or ? operand(1) : last(1)
    end

    def either(left)
      return taken(left) if left

      last(1)
    end

    def and_group(left)
      middle = left ? taken(left, true) : operand(1)
      return taken(middle) unless middle

      last(2)
    end

    def or_group(left)
      return taken(left) if left

      middle = operand(1)
      return last(2) if middle

      taken(middle, true)
      taken(middle) if @before
      middle
    end

    def last_or(left)
      middle = both(left)
      return taken(middle) if middle

      last(2)
    end

    def evaluate
      left = operand(0)
      case @form
      when :both, :not_both then both(left)
      when :either, :neither then either(left)
      when :all_three
        return taken(left) unless left

        middle = operand(1)
        middle ? last(2) : taken(middle)
      when :or_group then or_group(left)
      when :and_group then and_group(left)
      when :last_or then last_or(left)
      end
    end

    def value
      first = evaluate
      inverse = %i[not_both neither].include?(@form)
      return inverse ? !first : first unless @before

      poll(inverse ? 'jf' : 'jt') if first
      inverse ? !first : !!first
    end

    def read(_second)
      loop do
        catch(:again) { return value }
        @events.push(:retry, :before)
        poll('t')
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  BooleanPaths.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, injections: (0..6).to_a, jumps: true) do |rows, inject|
    BooleanPaths.check(rows, inject)
  end
  puts "#{count} short-circuit paths including non-booleans, raised calls, retry and interrupt delivery"
end
