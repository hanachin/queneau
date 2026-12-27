# frozen_string_literal: true

# A two-way test. The caller handles the unprotected tail, where MRI
# duplicates leave instead of jumping to a common assignment.
class BranchChoices
  PATH = '<queneau-vm-test>'
  FORMS = {
    field: "@item = source\n@chosen = @item ? @item : fallback\nvalue = @chosen",
    direct: "item = source\nvalue = item ? item : fallback",
    cache: 'value = source ? source : fallback',
    argument: "item = source\nvalue = echo(item) ? echo(item) : fallback",
    twice: "first = source ? source : fallback\nsave(first)\nvalue = source ? source : fallback",
    tail: 'source ? source : fallback'
  }.freeze
  LAWS = %w[unobserved-branch-polls unobserved-repeat:source pure:echo/1 pure:@item].freeze
  INPUTS = %i[zero nil negative error interrupt restart fallback_error second_nil second_error
              changed hit_error hit_interrupt].freeze
  class Again < StandardError; end

  EXIT = <<~RUBY
      after? || fallback
      value
    rescue Again
      record(:retry)
      retry
    rescue ArgumentError
      :error
    rescue Interrupt
      :interrupt
    ensure
      record(:ensure)
  RUBY

  def self.definition(kind, side)
    body = FORMS.fetch(kind).gsub("\n", "\n    ")
    body = body.gsub(/(\S+) \? \1 : fallback/, '\1 || fallback') if side == 1
    wrap(kind, body)
  end

  def self.wrap(kind, body)
    finish = EXIT unless kind == :tail
    finish = EXIT.sub('record(:ensure)', "@saved = @chosen\n    record(:ensure)") if kind == :field
    <<~RUBY
      class #{name}
        def probe(option = 0)
          before? || fallback
          #{body}
      #{finish.to_s.lines.map { |line| "  #{line}" }.join}  end
      end
    RUBY
  end

  def initialize(input)
    @events = []
    @input = input
    @round = 0
  end

  def record(event)
    @events << event
  end

  def before?
    record(:before)
    true
  end

  def after?
    record(:after)
    true
  end

  def save(value)
    record(value)
    @memo = nil
    @round += 1
  end

  def fallback
    record(:fallback)
    raise ArgumentError if @input == :fallback_error

    :alt
  end

  def echo(item)
    item
  end

  def hit
    case @input
    when :changed then 1
    when :hit_error then raise ArgumentError
    when :hit_interrupt then raise Interrupt
    else @memo
    end
  end

  def miss
    record(:miss)
    restart
    miss_value
  end

  def restart
    return unless @input == :restart && !@retried

    @retried = true
    raise Again
  end

  def miss_value
    raise Interrupt if @input == :interrupt
    raise ArgumentError if @input == :error || (@round == 1 && @input == :second_error)
    return if %i[nil fallback_error].include?(@input) || (@round == 1 && @input == :second_nil)
    return false if @input == :negative

    0
  end

  def source
    return hit if @memo

    @memo = miss
  end

  def execute(explicit)
    explicit ? probe(0) : probe
  rescue Again
    record(:retry)
    retry
  rescue ArgumentError
    :error
  rescue Interrupt
    :interrupt
  ensure
    record(:caller)
  end

  def sample(explicit)
    "#{execute(explicit).inspect} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    self::FORMS.keys.product([0, 1]).each do |kind, side|
      RubyVM::InstructionSequence.compile_prism(definition(kind, side), PATH, PATH, 1, **options).eval
      [false, true].product(self::INPUTS).each do |explicit, input|
        warn "S #{kind} #{side + (explicit ? 2 : 0)} #{input}"
        warn "R #{new(input).sample(explicit)}"
      end
    end
  end

  # A source-level oracle. One logical successful edge has two MRI
  # encodings. A false arm or a duplicated leave has a one-sided poll.
  class Expected
    def initialize(form, side, input, inject)
      @form = form
      @before = side.zero?
      @input = input
      @inject = inject
      @events = []
      @polls = []
      @count = 0
    end

    def poll(tag)
      @polls << tag
      @count += 1
      throw :stop, :interrupt if @count == @inject
    end

    def fallback(negative)
      poll(negative ? 'f' : 'n') if @before
      @events << :fallback
      throw :stop, :error if @input == :fallback_error

      :alt
    end

    def reread
      return 0 unless @before && %i[cache twice tail].include?(@form)

      case @input
      when :changed then 1
      when :hit_interrupt then throw :stop, :interrupt
      when :hit_error then throw :stop, :error
      else 0
      end
    end

    def success
      value = reread
      if @before
        poll("j#{value}") unless @form == :tail
      else
        poll('00')
      end
      value
    end

    def read(second)
      @events << :miss
      case @input
      when :interrupt then throw :stop, :interrupt
      when :error then throw :stop, :error
      when :second_error then throw :stop, :error if second
      when :negative then return fallback(true)
      when :nil, :fallback_error then return fallback(false)
      when :second_nil then return fallback(false) if second
      end
      success
    end

    def start
      @events << :before
      poll('t')
      return unless @input == :restart

      @events.push(:miss, :retry, :before)
      @count = 0 if @form == :tail # a fresh method invocation
      poll('t')
    end

    def result
      value = catch(:stop) do
        start
        first = read(false)
        if @form == :twice
          @events << first
          first = read(true)
        end
        unless @form == :tail
          @events << :after
          poll('t')
        end
        first
      end
      @events << :ensure unless @form == :tail
      @events << :caller
      [@polls, [value.inspect, @events.join(',')]]
    end
  end

  def self.check(rows, inject, **)
    self::FORMS.keys.product([0, 1, 2, 3], self::INPUTS).each do |key|
      form, side, input = key
      expected = self::Expected.new(form, side % 2, input, inject, **).result
      actual = rows.fetch(key)
      next if actual == expected

      abort "#{name} #{key.inspect} #{inject}: expected #{expected.inspect}, got #{actual.inspect}"
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  BranchChoices.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, injections: (0..5).to_a, jumps: true) do |rows, inject|
    BranchChoices.check(rows, inject)
  end
  puts "#{count} two-way choices including aligned interrupt delivery, exceptions and retry"
end
