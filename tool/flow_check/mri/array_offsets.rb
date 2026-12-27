# frozen_string_literal: true

# Each expression is a fixed fixture. Only compile these test methods.
# A successful selection is followed by a branch where the instrumented
# MRI can inject an interrupt. Code from the spec survey never runs.
class ArrayOffsets < Array
  PATH = '<queneau-vm-test>'
  FORMS = {
    short: ['a[a.size - 1]', 'a[-1]'],
    implicit: ['self[count - 1]', 'self[-1]'],
    open_end: ['a[0...(a.length - 2)]', 'a[0...-2]'],
    closed: ['a[1..a.size - 2]', 'a[1..-2]'],
    negative: ['a[-5..a.size - 2]', 'a[-5..-2]'],
    front: ['a[2...a.count - 3]', 'a[2...-3]'],
    field: ['@items[@items.length - 1]', '@items[-1]'],
    method: ['items[items.size - 1]', 'items[-1]'],
    two: ['[a[a.size - 1], a[1..a.size - 2]]', '[a[-1], a[1..-2]]'],
    bad_item: ['a[a.size - 2]', 'a[-2]'],
    bad_slice: ['a[0..a.size - 2]', 'a[0..-2]'],
    bad_start: ['a[-1..a.size - 2]', 'a[-1..-2]']
  }.freeze
  HELD = %i[bad_item bad_slice bad_start].freeze
  LAWS = %w[array-index pure:@items pure:items].freeze
  INPUTS = %i[empty one two many false_value nil_value first_error second_error different counted].freeze

  def self.definition(kind, side)
    <<~RUBY
      class ArrayOffsets < Array
        def probe(a)
          value = #{FORMS.fetch(kind).fetch(side)}
          @events << :selected
          value || :absent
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

  def self.values(input)
    case input
    when :empty then []
    when :one then [41]
    when :two then [41, 42]
    when :false_value then [false]
    when :nil_value then [nil]
    else [41, 42, 43, 44, 45, 46]
    end
  end

  def items
    @events << :get if @input == :counted
    raise ArgumentError if @input == :first_error || (@seen && @input == :second_error)
    return [41] if @seen && @input == :different

    @seen = true
    @items
  end

  def sample(input)
    @input = input
    @items = self.class.values(input)
    replace(@items)
    @events = [:start]
    "#{probe(@items).inspect.delete(' ')} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    FORMS.each_key do |kind|
      [0, 1].each do |side|
        RubyVM::InstructionSequence.compile_prism(definition(kind, side), PATH, PATH, 1, **options).eval
        INPUTS.each do |input|
          warn "S #{kind} #{side} #{input}"
          warn "R #{new.sample(input)}"
        end
      end
    end
  end

  def self.short_input(kind, items, side)
    stop = side.zero? ? items.length - 2 : -2
    case kind
    when :bad_item then items[stop]
    when :bad_slice then items[0..stop]
    when :bad_start then items[-1..stop]
    end
  end

  def self.element(kind, items, side)
    case kind
    when :open_end then items[0...-2]
    when :closed then items[1..-2]
    when :negative then items[-5..-2]
    when :front then items[2...-3]
    when :two then [items[-1], items[1..-2]]
    when *HELD then short_input(kind, items, side)
    else items[-1]
    end
  end

  def self.expected(kind, side, input, inject)
    return method_result(side, input, inject) if kind == :method

    predict(element(kind, values(input), side), inject, '')
  end

  def self.method_result(side, input, inject)
    return [[], %w[:error start,ensure]] if input == :first_error || (input == :second_error && side.zero?)

    extra = input == :counted ? 'get,' * (2 - side) : ''
    value = values(input)[input == :different && side.zero? ? 0 : -1]
    predict(value, inject, extra)
  end

  def self.predict(value, inject, extra)
    seen = value.is_a?(Integer) ? value.to_s : 'object'
    polls = value ? [seen * 2] : []
    result = inject.positive? && value ? :interrupt : value || :absent
    [polls, [result.inspect.delete(' '), "start,#{extra}selected,ensure"]]
  end

  def self.check(rows, inject)
    FORMS.keys.product([0, 1], INPUTS).each do |kind, side, input|
      actual = rows.fetch([kind, side, input])
      want = expected(kind, side, input, inject)
      abort "offset #{[kind, side, input, inject, want, actual].inspect}" unless actual == want
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  ArrayOffsets.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, jumps: true, &ArrayOffsets.method(:check))
  puts "#{count} array offsets with short inputs, receiver effects, exceptions and interrupts"
end
