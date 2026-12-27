# frozen_string_literal: true

# Take both sides of each fixed example through the actual VM. Only the
# generated probe is instrumented, so the branch log belongs to the use
# of the comparison, after its dynamic operand has run.
class OrderedOperand
  PATH = '<queneau-vm-test>'
  OPERATORS = { lt: %w[< >], ge: %w[>= <=], eq: %w[== ==], gt: %w[> <], le: %w[<= >=], ne: %w[!= !=] }.freeze
  VALUES = { negative: -15, equal: 12, greater: 40, failed: nil, interrupt: nil, downstream: 10 }.freeze

  # Deliberately gives different answers through coercion and >.
  class Alternative
    def coerce(value)
      [value, 17]
    end

    def >(_other)
      false
    end
  end

  def self.expressions(key)
    left, right = OPERATORS.fetch(key)
    ["12 #{left} operand", "operand #{right} 12"]
  end

  def self.definition(expression)
    <<~RUBY
      class OrderedOperand
        def probe
          if #{expression}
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

  def operand
    @events << :operand
    raise ArgumentError if @input == :failed
    raise Interrupt if @input == :interrupt
    return Alternative.new if @input == :alternative

    VALUES.fetch(@input)
  end

  def observe(value)
    @events << value
    raise ArgumentError if @input == :downstream

    value
  end

  def sample(input)
    @input = input
    @events = []
    "#{probe} #{@events.join(',')}"
  end

  def self.inputs(key)
    key == :lt ? VALUES.keys + [:alternative] : VALUES.keys
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    OPERATORS.each_key do |key|
      expressions(key).each_with_index do |expr, side|
        RubyVM::InstructionSequence.compile_prism(definition(expr), PATH, PATH, 1, **options).eval
        inputs(key).each do |input|
          warn "S #{key} #{side} #{input}"
          warn "R #{new.sample(input)}"
        end
      end
    end
  end

  TRUE_FOR = { negative: %i[gt ge ne], equal: %i[eq ge le], greater: %i[lt le ne], downstream: %i[gt ge ne] }.freeze

  def self.expected(key, side, input, inject)
    return [[], [input.to_s, 'operand,ensure']] if %i[failed interrupt].include?(input)

    truth = input == :alternative ? side.zero? : TRUE_FOR.fetch(input).include?(key)
    polls = truth ? [] : %w[f]
    return [polls, %w[interrupt operand,ensure]] if !truth && inject == 1

    hit = truth ? 'yes' : 'no'
    [polls, [input == :downstream ? 'failed' : hit, "operand,#{hit},ensure"]]
  end

  def self.check(rows, inject)
    OPERATORS.each_key do |key|
      inputs(key).product([0, 1]).each do |input, side|
        actual = rows.fetch([key, side, input])
        want = expected(key, side, input, inject)
        abort "integer comparison #{[key, input, side, inject, want, actual].inspect}" unless actual == want
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  OrderedOperand.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, &OrderedOperand.method(:check))
  puts "#{count} integer comparisons checked, including branch checkpoints, exceptions and a different receiver"
end
