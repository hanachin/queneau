# frozen_string_literal: true

# Exercise paths through three successive reads, including an interrupt
# at an extra nil branch and a failure on a repeated call only.
class ReadChain
  PATH = '<queneau-vm-test>'
  ORIGINAL = {
    repeat: 'source && source.child && source.child.item && source.child.item.touch',
    first: 'source&.child && source.child.item && source.child.item.touch',
    both: 'source&.child&.item && source.child.item.touch'
  }.freeze
  FINAL = 'source&.child&.item&.touch'
  INPUTS = %i[ordinary source_nil child_nil item_nil source_false child_false item_false
              source_error child_error item_error touch_error source_interrupt child_interrupt
              item_interrupt touch_interrupt counter later].freeze

  def self.definition(kind, side)
    <<~RUBY
      class ReadChain
        def probe
          #{side.zero? ? ORIGINAL.fetch(kind) : FINAL}
        rescue ArgumentError
          :error
        rescue Interrupt
          :interrupt
        rescue NoMethodError
          :missing
        ensure
          @events << :ensure
        end
      end
    RUBY
  end

  def initialize(input)
    @input = input
    @events = [:start]
    @called = false
  end

  def read(name)
    case @input
    when :"#{name}_nil" then nil
    when :"#{name}_false" then false
    when :"#{name}_error" then raise ArgumentError
    when :"#{name}_interrupt" then raise Interrupt
    else self
    end
  end

  def source
    @events << :source if @input == :counter
    read(:source)
  end

  def child
    if @input == :later
      raise ArgumentError if @called

      @called = true
    end
    read(:child)
  end

  def item
    read(:item)
  end

  def touch
    @events << :touch
    read(:touch)
    :done
  end

  def sample
    "#{probe.inspect} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    ORIGINAL.each_key do |kind|
      [0, 1].each do |side|
        RubyVM::InstructionSequence.compile_prism(definition(kind, side), PATH, PATH, 1, **options).eval
        INPUTS.each do |input|
          warn "S #{kind} #{side} #{input}"
          warn "R #{new(input).sample}"
        end
      end
    end
  end

  def self.short_circuit(kind, input, side, inject)
    stage = %w[source child item].index(input.to_s.split('_').first)
    optional = side == 1 ? 3 : { repeat: 0, first: 1, both: 2 }.fetch(kind)
    if input.end_with?('_nil')
      polls = ['nn']
      polls << 'nn' if optional < 3 && stage < optional
      value = 'nil'
    else
      return [[], %w[:missing start,ensure]] if stage < optional

      polls = ['ff']
      value = 'false'
    end
    return [polls.take(inject), %w[:interrupt start,ensure]] if inject.between?(1, polls.length)

    [polls, [value, 'start,ensure']]
  end

  def self.expected(kind, input, side, inject)
    return short_circuit(kind, input, side, inject) if input.end_with?('_nil', '_false')
    return [[], %w[:error start,ensure]] if input == :later && side.zero?

    count = side == 1 ? 1 : { repeat: 4, first: 3, both: 2 }.fetch(kind)
    events = [:start]
    events.concat([:source] * count) if input == :counter
    value = case input
            when /_error$/ then ':error'
            when /_interrupt$/ then ':interrupt'
            else ':done'
            end
    events << :touch if value == ':done' || input.start_with?('touch_')
    events << :ensure
    [[], [value, events.join(',')]]
  end

  def self.check(rows, inject)
    ORIGINAL.keys.product(INPUTS, [0, 1]).each do |kind, input, side|
      actual = rows.fetch([kind, side, input])
      want = expected(kind, input, side, inject)
      abort "chain #{[kind, input, side, inject, want, actual].inspect}" unless actual == want
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  ReadChain.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, injections: [0, 1, 2], &ReadChain.method(:check))
  puts "#{count} comparisons of successive reads and nil tests, including interrupts at the second branch"
end
