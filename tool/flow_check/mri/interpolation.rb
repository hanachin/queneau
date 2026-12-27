# frozen_string_literal: true

# Fixed sources only. The second expression can mutate a String still
# on the operand stack, throw an exception or raise an interrupt.
class Interpolation
  PATH = '<queneau-vm-test>'
  # Ruby source fragments compiled by the fixture.
  # rubocop:disable-next Lint/InterpolationCheck
  FORMS = {
    suffix: ['"#{first}/#{42}"', '"#{first}/42"'],
    head: ['"#{-1}/#{first}"', '"-1/#{first}"'],
    many: ['"#{first}:#{1}:#{second}:#{2}"', '"#{first}:1:#{second}:2"'],
    truth: ['"#{true}#{nil}#{false}#{first}"', '"truefalse#{first}"'],
    symbol: ['"#{:hello}/#{first}"', '"hello/#{first}"'],
    range: ['"#{first}/#{1...2}"', '"#{first}/1...2"'],
    deep: ['"#{1}:#{first.upcase}:#{second}"', '"1:#{first.upcase}:#{second}"'],
    double: ['["#{first}#{1}", "#{second}#{2}"].join', '["#{first}1", "#{second}2"].join'],
    literal: ['"n=#{42}"', '"n=42"'],
    chilled: ['"n=#{42}"', '"n=42"'],
    frozen: ['"n=#{42}"', '"n=42"'],
    words: ['"#{first}/#{%w[a b]}"', '"#{first}/[\"a\", \"b\"]"'],
    empty: ['"#{[]}/#{first}"', '"[]/#{first}"'],
    quote: ['"#{first}/#{%w["v1"]}"', '"#{first}/[\"\\\\\"v1\\\\\"\"]"'],
    bounds: ['"#{first}/#{[nil..nil]}"', '"#{first}/[nil..nil]"'],
    string_hash: ['"#{first}/#{{"a" => "b"}}"', '"#{first}/{\"a\"=>\"b\"}"'],
    symbols: ['"#{first}/#{%i[s1 s2]}"', '"#{first}/[\"s1\", \"s2\"]"'],
    hash: ['"#{first}/#{{foo: 1}}"', '"#{first}/{:foo=>1}"']
  }.freeze
  HELD = %i[chilled frozen symbols hash string_hash].freeze
  INPUTS = %i[normal mutate converted first_error second_error conversion_error interrupted].freeze

  def self.definition(kind, side)
    header = { literal: "# frozen_string_literal: false\n", frozen: "# frozen_string_literal: true\n" }
    header.fetch(kind, '') + <<~RUBY
      class Interpolation
        def probe
          value = #{FORMS.fetch(kind).fetch(side)}
          @events << :made
          value || :missing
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

  def first
    @events << :one
    raise ArgumentError if @input == :first_error
    return self if %i[converted conversion_error].include?(@input) && @kind != :deep

    @text
  end

  def to_s
    @events << :converted
    raise ArgumentError if @input == :conversion_error

    @text
  end

  def second
    @events << :two
    raise Interrupt if @input == :interrupted
    raise ArgumentError if @input == :second_error

    @text << 'b' if @input == :mutate
    'k'
  end

  def sample(kind, input)
    @kind = kind
    @input = input
    @events = []
    @text = +'a'
    result = probe
    "#{result.to_s.bytes.join('.')} #{result.frozen?} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    FORMS.each_key do |kind|
      [0, 1].each do |side|
        RubyVM::InstructionSequence.compile_prism(definition(kind, side), PATH, PATH, 1, **options).eval
        INPUTS.each do |input|
          warn "S #{kind} #{side} #{input}"
          warn "R #{new.sample(kind, input)}"
        end
      end
    end
  end

  def self.compare(rows, inject)
    FORMS.each_key do |kind|
      INPUTS.each do |input|
        x = rows.fetch([kind, 0, input])
        y = rows.fetch([kind, 1, input])
        abort "empty sample #{kind}" unless x.last && y.last
        next if HELD.include?(kind) || x == y

        abort "interpolation #{[kind, input, inject, x, y].inspect}"
      end
    end
  end

  def self.check(rows, inject)
    compare(rows, inject)
    sample = rows.fetch([:many, 0, :mutate])
    abort 'missing branch poll' unless sample.first == ['objectobject']
    if inject.positive?
      expected = ['interrupt'.bytes.join('.'), 'true', 'one,two,made,ensure']
      abort 'missing injected interrupt' unless sample.last == expected
      return
    end

    %i[symbols hash string_hash frozen].each do |kind|
      abort "missing difference #{kind}" if rows[[kind, 0, :normal]] == rows[[kind, 1, :normal]]
    end
    check_events(rows)
  end

  def self.check_events(rows)
    { mutate: ['ab:1:k:2', 'one,two,made,ensure'], second_error: ['error', 'one,two,ensure'],
      interrupted: ['interrupt', 'one,two,ensure'], conversion_error: ['error', 'one,converted,ensure'],
      converted: ['a:1:k:2', 'one,converted,two,made,ensure'] }.each do |input, (value, events)|
      actual = rows.fetch([:many, 0, input]).last
      abort "effects #{input}: #{actual.inspect}" unless actual.first == value.bytes.join('.') && actual.last == events
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  Interpolation.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, jumps: true, &Interpolation.method(:check))
  puts "#{count} interpolations with shared strings, dynamic calls, rescue, ensure and interrupts"
end
