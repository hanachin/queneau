# frozen_string_literal: true

# Only these programs are executed in the instrumented MRI. Each
# parameter changes one part of the contract or a common effect.
class IdentityExample
  PATH = '<queneau-vm-test>'
  PAIR = ['fetch_value&.to_a.to_a', 'fetch_value'].freeze
  INPUTS = %i[plain frozen failed downstream absent subclass decorated raising].freeze
  class Child < Array; end

  def self.definition(expr)
    <<~RUBY
      class IdentityExample
        def probe
          value = #{expr}
          observe(value)
        rescue ArgumentError
          :error
        rescue Interrupt
          :interrupt
        ensure
          @events << :ensure
        end
      end
    RUBY
  end

  def fetch_value
    @events << :fetch
    raise ArgumentError if @input == :failed

    @array
  end

  def observe(value)
    @events << :observe
    raise ArgumentError if @input == :downstream

    value.equal?(@array) ? :same : :copy
  end

  def sample(input)
    @events = []
    @input = input
    @array = []
    case input
    when :frozen then @array.freeze
    when :absent then @array = nil
    when :subclass then @array = Child.new
    when :decorated, :raising
      events = @events
      @array.define_singleton_method(:to_a) do
        events << :convert
        raise ArgumentError if input == :raising

        self
      end
    end
    "#{probe} #{@events.join(',')}"
  end

  def self.run
    PAIR.each_with_index do |expr, side|
      RubyVM::InstructionSequence.compile_prism(definition(expr), PATH, PATH, 1, specialized_instruction: false).eval
      INPUTS.each do |input|
        warn "S identity #{side} #{input}"
        warn "R #{new.sample(input)}"
      end
    end
  end

  def self.changed(input)
    case input
    when :absent, :subclass then %w[copy fetch,observe,ensure]
    when :decorated then %w[same fetch,convert,convert,observe,ensure]
    when :raising then %w[error fetch,convert,ensure]
    end
  end

  def self.expected(side, input, inject)
    return [[], %w[error fetch,ensure]] if input == :failed
    return [[], %w[error fetch,observe,ensure]] if input == :downstream

    polls = side.zero? && input == :absent ? ['nn'] : []
    return [polls, %w[interrupt fetch,ensure]] if polls.any? && inject == 1

    result = changed(input) if side.zero?
    [polls, result || %w[same fetch,observe,ensure]]
  end

  def self.check(ruby, inject)
    rows = BranchSamples.collect(ruby, __FILE__, inject)
    abort 'missing identity samples' unless rows.size == PAIR.size * INPUTS.size

    INPUTS.product([0, 1]).each do |input, side|
      actual = rows.fetch([:identity, side, input])
      want = expected(side, input, inject)
      abort "identity #{[input, side, inject, want, actual].inspect}" unless actual == want
    end
    rows.size
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  IdentityExample.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = [0, 1].sum { |inject| IdentityExample.check(ARGV.fetch(0), inject) }
  puts "#{count} identity executions checked, including exceptions, interrupts and violated contracts"
end
