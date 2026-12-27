# frozen_string_literal: true

# Only the fixed methods compiled under PATH are instrumented. The
# operand can fail, have effects, or violate one assumption at a time.
class MovedOperand
  PATH = '<queneau-vm-test>'
  PAIR = ["operand(binding) + '_' + r", "\"\#{operand(binding)}_\#{r}\""].freeze
  INPUTS = %i[normal empty failed rebind override downstream].freeze

  def self.definition(expr)
    <<~RUBY
      # frozen_string_literal: true
      class MovedOperand
        def probe(r)
          value = #{expr}
          return :ok if accepted?(value)

          :rejected
        rescue ArgumentError
          :failed
        rescue TypeError
          :type_error
        rescue Interrupt
          :interrupt
        ensure
          @events << :ensure
        end
      end
    RUBY
  end

  def operand(frame)
    @events << :operand
    raise ArgumentError if @input == :failed

    frame.local_variable_set(:r, false) if @input == :rebind
    return '' if @input == :empty

    text = +'abc'
    if @input == :override
      events = @events
      text.define_singleton_method(:+) do |suffix|
        events << :plus
        super(suffix)
      end
    end
    text
  end

  def accepted?(text)
    @events << text
    raise ArgumentError if @input == :downstream

    false
  end

  def sample(input)
    @input = input
    @events = []
    "#{probe('end')} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    PAIR.each_with_index do |expr, side|
      RubyVM::InstructionSequence.compile_prism(definition(expr), PATH, PATH, 1, **options).eval
      INPUTS.each do |input|
        warn "S moved #{side} #{input}"
        warn "R #{new.sample(input)}"
      end
    end
  end

  def self.expected(side, input, inject)
    return [[], %w[failed operand,ensure]] if input == :failed
    return [[], %w[failed operand,abc_end,ensure]] if input == :downstream
    return [[], %w[type_error operand,ensure]] if input == :rebind && side.zero?

    result = case input
             when :rebind then 'operand,abc_false,ensure'
             when :override then side.zero? ? 'operand,plus,abc_end,ensure' : 'operand,abc_end,ensure'
             when :empty then 'operand,_end,ensure'
             else 'operand,abc_end,ensure'
             end
    [%w[f], [inject.zero? ? 'rejected' : 'interrupt', result]]
  end

  def self.check(rows, inject)
    abort 'missing moved operand samples' unless rows.size == PAIR.size * INPUTS.size

    INPUTS.product([0, 1]).each do |input, side|
      actual = rows.fetch([:moved, side, input])
      want = expected(side, input, inject)
      abort "operand #{[input, side, inject, want, actual].inspect}" unless actual == want
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  MovedOperand.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, &MovedOperand.method(:check))
  puts "#{count} operand evaluations checked, including effects, exceptions, interrupts and rebinding"
end
