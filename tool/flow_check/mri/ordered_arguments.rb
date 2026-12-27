# frozen_string_literal: true

require_relative 'ordering'

# Both subexpressions are rewritten. The first call can affect the
# local used by the second, or exit before the second is reached.
class OrderedArguments
  PAIR = ['2 == combine(1 == first_value, 3 < count)', 'combine(first_value == 1, count > 3) == 2'].freeze
  INPUTS = %i[above below first_error second_error interrupted downstream altered].freeze

  def self.definition(expr)
    <<~RUBY
      class OrderedArguments
        def probe(count)
          @frame = binding
          if #{expr}
            observe(:yes)
          else
            observe(:no)
          end
        rescue ArgumentError
          :failed
        rescue Interrupt
          :interrupt
        ensure
          @events << :ensure
        end
      end
    RUBY
  end

  def first_value
    @events << :first
    raise ArgumentError if @input == :first_error

    @frame.local_variable_set(:count, OrderedOperand::Alternative.new) if @input == :altered
    1
  end

  def combine(left, right)
    @events << "#{left}/#{right}"
    raise ArgumentError if @input == :second_error
    raise Interrupt if @input == :interrupted

    left && right ? 2 : 0
  end

  def observe(result)
    @events << result
    raise ArgumentError if @input == :downstream

    result
  end

  def sample(input)
    @input = input
    @events = []
    "#{probe(input == :below ? 3 : 4)} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    path = OrderedOperand::PATH
    PAIR.each_with_index do |expr, side|
      RubyVM::InstructionSequence.compile_prism(definition(expr), path, path, 1, **options).eval
      INPUTS.each do |input|
        warn "S nested #{side} #{input}"
        warn "R #{new.sample(input)}"
      end
    end
  end

  def self.expected(side, input, inject)
    case input
    when :first_error then return [[], %w[failed first,ensure]]
    when :second_error then return [[], %w[failed first,true/true,ensure]]
    when :interrupted then return [[], %w[interrupt first,true/true,ensure]]
    when :downstream then return [[], %w[failed first,true/true,yes,ensure]]
    end
    if input == :below || (input == :altered && side == 1)
      return [%w[f], inject == 1 ? %w[interrupt first,true/false,ensure] : %w[no first,true/false,no,ensure]]
    end

    [[], %w[yes first,true/true,yes,ensure]]
  end

  def self.check(rows, inject)
    INPUTS.product([0, 1]).each do |input, side|
      actual = rows.fetch([:nested, side, input])
      want = expected(side, input, inject)
      abort "nested comparison #{[input, side, inject, want, actual].inspect}" unless actual == want
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  OrderedArguments.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, &OrderedArguments.method(:check))
  puts "#{count} nested comparison executions checked, including a local changed between arguments"
end
