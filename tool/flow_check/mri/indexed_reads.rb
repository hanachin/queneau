# frozen_string_literal: true

# Fixed read chains and deliberate violations of the contracts. The live
# probes run only compiled methods produced from this local table.
class IndexedReads
  PATH = '<queneau-vm-test>'
  FORMS = { protected: 'table[:key]', symbol: 'table[:key]', variable: 'table[name]', method: 'table.fetch(key.id)',
            nested: 'table.fetch(index(key.id), :fallback)', short: 'table[name]' }.freeze
  INPUTS = %i[plain absent false_value missing interrupt work_error count second_error
              new_value index_effect index_error].freeze
  LAWS = %w[pure:[]/1 truthy:[]/1 pure:fetch/1 truthy:fetch/1 pure:fetch/2 truthy:fetch/2
            pure:id pure:index/1].freeze

  def self.definition(kind, side)
    expr = FORMS.fetch(kind)
    original = kind == :short ? "#{expr} && #{expr}.perform" : "#{expr}.perform if #{expr}"
    unless %i[protected short].include?(kind)
      body = side.zero? ? original : "#{expr}&.perform"
      return "class IndexedReads\n  def probe(table, name, key)\n    #{body}\n  end\nend\n"
    end
    protected_definition(side.zero? ? original : "#{expr}&.perform")
  end

  def self.protected_definition(expr)
    <<~RUBY
      class IndexedReads
        def probe(table, name, key)
          #{expr}
        rescue ArgumentError
          :error
        rescue Interrupt
          :interrupt
        rescue KeyError
          :key_error
        rescue NoMethodError
          :missing
        ensure
          @events << :ensure
        end
      end
    RUBY
  end

  def initialize(input)
    @events = [:start]
    @input = input
    @seen = false
  end

  def index(value)
    value
  end

  def id
    @events << :id if @input == :index_effect
    raise ArgumentError if @input == :index_error

    :key
  end

  def perform
    @events << :perform
    raise ArgumentError if @input == :work_error

    :done
  end

  def default
    @events << :read if @input == :count
    raise Interrupt if @input == :interrupt
    raise ArgumentError if @seen && @input == :second_error
    return nil if @seen && @input == :new_value

    @seen = true if %i[second_error new_value].include?(@input)
    self
  end

  def mapping
    case @input
    when :absent then { key: nil }
    when :false_value then { key: false }
    when :missing then {}
    else Hash.new { default }
    end
  end

  def invoke(table)
    probe(table, :key, self)
  rescue ArgumentError
    :error
  rescue Interrupt
    :interrupt
  rescue KeyError
    :key_error
  rescue NoMethodError
    :missing
  ensure
    @events << :finish
  end

  def sample(kind)
    table = mapping
    table[:key] = self if %i[method nested].include?(kind) && !%i[absent false_value missing].include?(@input)
    "#{invoke(table).inspect} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    FORMS.each_key do |kind|
      [0, 1].each do |side|
        RubyVM::InstructionSequence.compile_prism(definition(kind, side), PATH, PATH, 1, **options).eval
        INPUTS.each do |input|
          warn "S #{kind} #{side} #{input}"
          warn "R #{new(input).sample(kind)}"
        end
      end
    end
  end

  def self.empty_value(kind, side, input)
    if side == 1
      return [[], :missing] if input == :false_value

      return [%w[nn], nil]
    end
    flag = input == :false_value ? 'f' : 'n'
    return [[flag], nil] unless kind == :short

    [[flag * 2], input == :false_value ? false : nil]
  end

  def self.initial(kind, side, input, fetch)
    if fetch
      return [[], :error] if input == :index_error
      return [[], kind == :method ? :key_error : :missing] if input == :missing
    elsif input == :interrupt
      return [[], :interrupt]
    end
    return empty_value(kind, side, input) if %i[absent false_value missing].include?(input)

    nil
  end

  def self.reads(side, input, events, fetch)
    (2 - side).times do
      events << :read if input == :count && !fetch
      events << :id if input == :index_effect && fetch
    end
  end

  def self.outcome(kind, side, input, events)
    fetch = %i[method nested].include?(kind)
    stopped = initial(kind, side, input, fetch)
    return stopped if stopped

    reads(side, input, events, fetch)
    if side.zero? && !fetch
      return [[], :error] if input == :second_error
      return [[], :missing] if input == :new_value
    end
    events << :perform
    return [[], :error] if input == :work_error

    [kind == :protected && side.zero? ? %w[jobject] : [], :done]
  end

  def self.check(rows, inject)
    FORMS.keys.product([0, 1], INPUTS).each do |kind, side, input|
      actual = rows.fetch([kind, side, input])
      events = [:start]
      polls, result = outcome(kind, side, input, events)
      result = :interrupt if inject.positive? && polls.any?
      events << :ensure if %i[protected short].include?(kind)
      want = [polls, [result.inspect, (events << :finish).join(',')]]
      abort "indexed #{[kind, side, input, inject, want, actual].inspect}" unless actual == want
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  IndexedReads.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, jumps: true, &IndexedReads.method(:check))
  puts "#{count} indexed reads with guards, arguments and hash defaults, including interrupts"
end
