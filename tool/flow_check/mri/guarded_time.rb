# frozen_string_literal: true

require 'digest/sha2'
require_relative 'guarded_number_fixtures'

# Change seconds either in the hash before the first lookup, or only
# in the caller's local after a subsequent lookup or multiplication.
class GuardedTime
  PATH = 'lib/time.rb'
  MODES = %w[keep positive rational unrelated object nil false error interrupt].freeze
  ROUTES = %w[read multiply absent].freeze
  FORMATS = %w[%s %Q].freeze
  INITIAL = %w[first_tick first_nil first_false].freeze
  INPUTS = (FORMATS.product(ROUTES, MODES) + FORMATS.product(%w[read absent], INITIAL)).freeze

  # Sufficient for <, the timestamp and its fraction. No negative? method.
  class Tick
    def <(other) = to_int < other
    def to_int = -2
    def to_r = Rational(-2)
  end

  def initialize(format, route, mode)
    @format = format
    @route = route
    @mode = mode
    @initial = format == '%s' ? -1 : Rational(-1, 1000)
    @fraction = Rational(1, 10) unless route == 'absent'
    @events = []
    @line = 0
  end

  def intervene
    @events << :change
    raise IOError if @mode == 'error'
    raise Interrupt if @mode == 'interrupt'
    return @scope.local_variable_set(:year, 3) if @mode == 'unrelated'
    return if @mode == 'keep'

    @scope.local_variable_set(:seconds, { 'positive' => 2, 'rational' => Rational(-3, 2),
                                          'object' => Tick.new, 'nil' => nil, 'false' => false }.fetch(@mode))
  end

  def change_lookup
    @table = @scope.local_variable_get(:d)
    raise 'unexpected initial value' unless @table[:seconds].eql?(@initial)

    @initial = { 'first_tick' => Tick.new, 'first_nil' => nil, 'first_false' => false }.fetch(@mode)
    @table[:seconds] = @initial
    @events << :table
  end

  def line(hook)
    return unless hook.path == PATH && hook.method_id == :strptime

    @scope = hook.binding
    @line = hook.lineno
    change_lookup if @line == 468 && INITIAL.include?(@mode)
    return unless @line == 471

    @events << :read
    @read = value(@scope.local_variable_get(:seconds))
  end

  def value(seconds)
    case seconds
    when Integer then 'integer'
    when Rational then 'rational'
    when Tick then 'tick'
    when nil then 'nil'
    when false then 'false'
    else raise 'unexpected seconds'
    end
  end

  def lookup(hook)
    @table ||= @scope.local_variable_get(:d)
    raise 'different hash' unless hook.self.equal?(@table)

    if @line == 468
      @events << :seconds
      raise 'unexpected seconds' unless hook.return_value.eql?(@initial)
    else
      @events << :fraction
      raise 'unexpected fraction' unless hook.return_value.eql?(@fraction)
      raise 'different local' unless @scope.local_variable_get(:seconds).eql?(@initial)

      intervene if @route != 'multiply' && !INITIAL.include?(@mode)
    end
  end

  def event(hook)
    return line(hook) if hook.event == :line

    if [468, 469].include?(@line) && hook.method_id == :[]
      lookup(hook)
    elsif @line == 470 && hook.method_id == :*
      raise 'different product' unless hook.self.eql?(@fraction) && hook.return_value == 100_000

      @events << :multiply
      intervene if @route == 'multiply'
    end
  end

  def observe
    date, format = @fraction ? ['-1.100 +0900', "#{@format}.%N %z"] : ['-1 +0900', "#{@format} %z"]
    TracePoint.new(:line, :c_return) { |hook| event(hook) }.enable do
      Time.strptime(date, format, Time.at(0)).to_r
    end
  rescue NoMethodError => e
    e.name
  rescue IOError, Interrupt, TypeError, ArgumentError => e
    e.class
  end

  def first_result(changed)
    return @fraction ? Rational(1, 10) : ArgumentError unless @initial
    return Rational(-2) unless @fraction

    changed ? :negative? : Rational(-21, 10)
  end

  def expected(changed)
    return first_result(changed) if INITIAL.include?(@mode)
    return IOError if @mode == 'error'
    return Interrupt if @mode == 'interrupt'
    return missing_number(changed) if %w[nil false].include?(@mode)
    return :negative? if changed && @fraction && @mode == 'object'

    timestamp
  end

  def missing_number(changed)
    return TypeError unless @fraction

    changed ? :negative? : :<
  end

  def timestamp
    n = { 'positive' => 2, 'rational' => Rational(-3, 2), 'object' => -2 }.fetch(@mode, @initial)
    n.to_r + ((n.negative? ? -1 : 1) * (@fraction || 0))
  end

  def first_events
    events = %i[table seconds]
    return events unless @initial

    events << :fraction
    events.push(:multiply, :read) if @fraction
    events
  end

  def expected_events
    return first_events if INITIAL.include?(@mode)

    normal = !%w[error interrupt].include?(@mode)
    events = %i[seconds fraction]
    events << :multiply if @route == 'multiply'
    events << :change
    events << :multiply if normal && @route == 'read'
    events << :read if normal && @fraction
    events
  end

  def check(changed)
    result = observe
    raise "different events #{@events.inspect}" unless expected_events == @events
    raise 'changed table' unless @table[:seconds].eql?(@initial) && @table[:sec_fraction].eql?(@fraction)
    raise "unexpected result #{result.inspect}" unless result.eql?(expected(changed))

    [@format, @route, @mode, @read || 'skip'].join(' ')
  end

  def self.run(lib, image, side)
    require 'date'
    original, edited = GuardedNumberFixtures.pairs(lib).fetch('time')
    abort 'wrong source' unless Digest::SHA256.hexdigest(original) == GuardedNumberFixtures::TIME

    src = side == '0' ? original : edited
    iseq = RubyVM::InstructionSequence.compile_prism(src, PATH, PATH, 1, specialized_instruction: false)
    abort 'different time.rb' unless File.binread(image) == iseq.to_binary

    iseq.eval
    abort 'wrong method' unless Time.method(:strptime).source_location == [PATH, 465]

    INPUTS.each { |args| puts new(*args).check(side == '1') }
  end
end

GuardedTime.run(*ARGV) if $PROGRAM_NAME == __FILE__
