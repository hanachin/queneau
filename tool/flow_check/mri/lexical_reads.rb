# frozen_string_literal: true

# Rebind captured receivers between two block entries. Nested blocks
# read the table and its index at different lexical distances.
class LexicalReads
  PATH = '<queneau-vm-test>'
  FORMS = { one: [0, 'table[key]'], two: [1, 'table[key]'], three: [2, 'table[key]'],
            mixed: [1, 'table[round]'] }.freeze
  INPUTS = %i[both early_nil late_nil both_nil false_value failure].freeze
  LAWS = %w[pure:[]/1 non-false:[]/1].freeze

  def self.definition(kind, side)
    depth, read = FORMS.fetch(kind)
    expr = side.zero? ? "#{read} && #{read}.perform" : "#{read}&.perform"
    depth.times { expr = "inside { #{expr} }" }
    wrap(expr)
  end

  def self.wrap(expr)
    <<~RUBY
      class LexicalReads
        def probe(tables, key)
          table = nil
          twice do |round|
            table = pick(tables, round)
            #{expr}
          end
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

  Item = Data.define(:events, :value) do
    def perform
      events << value
      raise ArgumentError if value == :failure

      value
    end
  end

  def inside
    yield
  end

  def twice
    [yield(0), yield(1)].compact.last
  end

  def pick(tables, round)
    @events << :"read#{round}"
    tables.fetch(round)
  end

  def item(input, index)
    return nil if input == :both_nil || (input == :early_nil && index.zero?) || (input == :late_nil && index == 1)
    return false if input == :false_value && index == 1

    return Item.new(@events, :first) if index.zero?

    Item.new(@events, input == :failure ? :failure : :last)
  end

  def sample(input)
    @events = [:start]
    tables = [0, 1].map do |index|
      value = item(input, index)
      { key: value, index => value }
    end
    "#{probe(tables, :key).inspect} #{@events.join(',')}"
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

  EXPECTED = {
    both: [[], ':last', 'read0,first,read1,last'],
    early_nil: [%w[nn], ':last', 'read0,read1,last'],
    late_nil: [%w[nn], ':first', 'read0,first,read1'],
    both_nil: [%w[nn nn], 'nil', 'read0,read1'],
    false_value: [%w[ff], 'false', 'read0,first,read1'],
    failure: [[], ':error', 'read0,first,read1,failure']
  }.freeze

  def self.expected(input, side, inject)
    polls, result, events = EXPECTED.fetch(input)
    if side == 1 && input == :false_value
      polls = []
      result = ':missing'
    elsif inject.between?(1, polls.length)
      polls = polls.take(inject)
      result = ':interrupt'
      events = 'read0' if inject == 1 && %i[early_nil both_nil].include?(input)
    end
    [polls, [result, "start,#{events},ensure"]]
  end

  def self.check(rows, inject)
    FORMS.keys.product([0, 1], INPUTS).each do |kind, side, input|
      actual = rows.fetch([kind, side, input])
      want = expected(input, side, inject)
      abort "capture #{[kind, side, input, inject, want, actual].inspect}" unless actual == want
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  LexicalReads.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, jumps: true, injections: [0, 1, 2],
                                                             nested: true, &LexicalReads.method(:check))
  puts "#{count} reads from outer frames across yields, including two interrupt positions"
end
