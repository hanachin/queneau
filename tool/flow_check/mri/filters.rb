# frozen_string_literal: true

# The branch instruction polls before popping its operands. Even a
# predicate with the same truth table can leave a different live stack.
class FilteredRead
  PATH = '<queneau-vm-test>'
  TESTS = { negated: 'if !x.nil?', unequal: 'if x != nil', reversed: 'unless x.nil?', twice: 'if !!x' }.freeze
  INPUTS = %i[truthy falsy nil object failure interrupted override].freeze

  # Deliberately violates the standard nil test on one input.
  class Item
    def initialize(input, events)
      @input = input
      @events = events
    end

    def nil?
      @input == :override
    end

    def !=(other)
      !(other.nil? && @input == :override)
    end

    def to_s
      @events << :call
      raise ArgumentError if @input == :failure
      raise Interrupt if @input == :interrupted

      'value'
    end
  end

  def self.definition(kind, side, handled: false)
    expression = side.zero? ? "x.to_s #{TESTS.fetch(kind)}" : 'x&.to_s'
    return plain(expression) unless handled

    <<~RUBY
      class FilteredRead
        def probe(x)
          #{expression}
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

  def self.plain(expression)
    <<~RUBY
      class FilteredRead
        def probe(x)
          #{expression}
        end
      end
    RUBY
  end

  # Catch outcomes outside the measured frame for the unhandled form.
  def execute(value)
    probe(value)
  rescue ArgumentError
    :failed
  rescue Interrupt
    :interrupt
  end

  def sample(input)
    @events = [:start]
    value = { truthy: true, falsy: false, nil: nil }.fetch(input) { Item.new(input, @events) }
    "#{execute(value).inspect} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    TESTS.keys.product([false, true], [0, 1]).each do |kind, handled, side|
      source = definition(kind, side, handled: handled)
      RubyVM::InstructionSequence.compile_prism(source, PATH, PATH, 1, **options).eval
      INPUTS.each do |input|
        warn "S #{kind}_#{handled} #{side} #{input}"
        warn "R #{new.sample(input)}"
      end
    end
  end

  RETURNS = { truthy: '"true"', falsy: '"false"', failure: ':failed', interrupted: ':interrupt' }.freeze

  def self.branch(kind, input, side)
    return [input == :nil, input == :nil ? %w[nn] : []] unless side.zero?

    absent = input == (kind == :twice ? :falsy : :override)
    skipped = input == :nil || absent
    taken = kind == :reversed ? !skipped : skipped
    [skipped, taken ? %w[f] : []]
  end

  def self.outcome(input, skipped, events)
    events << :call unless skipped || %i[truthy falsy].include?(input)
    skipped ? 'nil' : RETURNS.fetch(input, '"value"')
  end

  def self.expected(kind, input, side, inject, handled)
    skipped, polls = branch(kind, input, side)
    events = [:start]
    interrupted = inject == 1 && !polls.empty?
    value = interrupted ? ':interrupt' : outcome(input, skipped, events)
    # A completed first arm jumps over the alternative before rescue.
    if handled && side.zero? && polls.empty? && !value.start_with?(':')
      polls << (skipped ? 'jn' : 'jobject')
      value = ':interrupt' if inject == 1
    end
    events << :ensure if handled
    [polls, [value, events.join(',')]]
  end

  def self.check(rows, inject)
    TESTS.keys.product(INPUTS, [false, true], [0, 1]).each do |kind, input, handled, side|
      actual = rows.fetch([:"#{kind}_#{handled}", side, input])
      want = expected(kind, input, side, inject, handled)
      abort "predicate #{[kind, input, side, handled, inject, want, actual].inspect}" unless actual == want
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  FilteredRead.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, jumps: true, &FilteredRead.method(:check))
  puts "#{count} comparisons of predicate and nil branches, including stack values before interrupt checks"
end
