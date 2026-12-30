# frozen_string_literal: true

require_relative 'offset_fixtures'

# Observe the same block at the two assignments and just before the
# comparison. Keep the expected Ruby result separate from the Lean trace.
class OffsetRuns
  MODES = %w[normal first_nil first_object early switch late interrupt zero negative missing object other].freeze
  INPUTS = { 'empty' => '"', 'ascii' => 'x "', 'wide' => '例 "', 'nul' => "a b \0" }.freeze

  # Supports the original comparison and interpolation but not positive?.
  class Position
    def >(other) = to_i > other
    def to_i = 2
    def to_s = '2'
  end

  def initialize(name, mode)
    @name = name
    @input = INPUTS.fetch(name)
    @mode = mode
    @events = []
    @initial = @input.length - 1
    @part = @input[-1]
  end

  def first
    @hit = @scope.eval('$~')
    raise 'wrong match' unless @hit.begin(0) == @initial && @hit.bytebegin(0) == @input.bytesize - 1 && @hit[0] == @part

    @events << :get
    case @mode
    when 'first_nil' then @hit.define_singleton_method(:begin) { |_n| nil }
    when 'first_object' then @hit.define_singleton_method(:begin) { |_n| Position.new }
    when 'early' then @hit.define_singleton_method(:begin) { |_n| raise IOError }
    end
  end

  def later(hook)
    case hook.method_id
    when :begin
      raise 'wrong receiver' unless hook.self.equal?(@hit)

      @scope.eval('$~ = /#/.match("#")') if @mode == 'switch'
    when :[]
      @events << :lookup
      raise 'different lookup' unless hook.self.equal?(@scope.eval('$~'))
      raise 'wrong lookup' unless hook.self.equal?(@hit) == (@mode != 'switch')

      @part = '#' if @mode == 'switch'
      raise 'wrong substring' unless hook.return_value == @part

      replace
    end
  end

  def replace
    case @mode
    when 'late' then raise IOError
    when 'interrupt' then raise Interrupt
    when 'zero' then @scope.local_variable_set(:b, 0)
    when 'negative' then @scope.local_variable_set(:b, -1)
    when 'missing' then @scope.local_variable_set(:b, nil)
    when 'object' then @scope.local_variable_set(:b, Position.new)
    when 'other' then @scope.local_variable_set(:sep, 7)
    end
  end

  def value
    b = @scope.local_variable_get(:b)
    case b
    when nil then 'nil'
    when Position then 'object'
    when Integer then b.to_s
    else raise 'wrong local'
    end
  end

  def line(hook)
    return unless hook.method_id == :shellsplit

    @scope = hook.binding
    case hook.lineno
    when 95 then first
    when 96
      @events << :stored
      @stored = value
    when 97
      @events << :read
      @read = value
      raise 'wrong lexical parent' unless @scope.local_variable_get(:line) == @part
    end
  end

  def watch(event)
    custom = event.defined_class == Position && event.method_id == :>
    return unless custom || (event.path == OffsetFixtures::NAME && event.lineno.between?(95, 97))
    return line(event) if event.event == :line
    return later(event) unless %i[> positive?].include?(event.method_id)

    raise 'duplicate comparison' if @answer

    @answer = [event.method_id, event.return_value]
  end

  def run
    trace = TracePoint.new(:line, :return, :c_return) { |event| watch(event) }
    trace.enable { Shellwords.shellsplit(@input) }
  rescue ArgumentError => e
    e.message
  rescue NoMethodError => e
    [e.receiver.class, e.name]
  rescue IOError, Interrupt => e
    e.class
  end

  def expected(changed)
    return IOError if %w[early late].include?(@mode)
    return Interrupt if @mode == 'interrupt'
    return [NilClass, changed ? :positive? : :>] if %w[first_nil missing].include?(@mode)
    return [Position, :positive?] if changed && %w[first_object object].include?(@mode)

    offset = { 'zero' => 0, 'negative' => -1, 'object' => 2, 'first_object' => 2 }.fetch(@mode, @initial)
    kind = @name == 'nul' ? 'Nul character' : 'Unmatched quote'
    text = @mode == 'switch' ? '#' : @input[-1]
    "#{kind} at #{offset}: #{'...' if offset.positive?}#{text}"
  end

  def check(changed)
    result = run
    raise "unexpected #{@name} #{@mode} #{result.inspect}" unless result == expected(changed)

    events = %i[get]
    events.push(:stored, :lookup) unless @mode == 'early'
    events << :read unless %w[early late interrupt].include?(@mode)
    raise "wrong events #{@events}" unless @events == events

    parent = @mode == 'switch' ? 'new' : 'same'
    parent = 'skip' unless @read
    stop = outcome(result, changed)
    puts [@name, @mode, @stored || 'skip', @read || 'skip', parent, stop].join(' ')
  end

  def outcome(result, changed)
    return result.name unless @read
    return "missing #{result.last}" if result.is_a?(Array) && !@answer

    raise 'wrong comparison' unless @answer&.first == (changed ? :positive? : :>)

    @answer.join(' ')
  end

  def self.captures
    match = /(x)?y/.match('例y')
    [-1, 0, 1, 2].each do |i|
      n = match.begin(i)
      puts "#{i} #{n || 'nil'}"
    rescue IndexError
      puts "#{i} IndexError"
    end
  end

  def self.run(root, image, version)
    src = OffsetFixtures.pair(OffsetFixtures.original(root)).fetch(Integer(version))
    program = OffsetFixtures.compile(src)
    abort 'different shellwords image' unless program.to_binary == File.binread(image)

    program.eval
    abort 'unexpected method' unless Shellwords.method(:shellsplit).source_location == [OffsetFixtures::NAME, 89]

    captures
    INPUTS.each_key { |name| MODES.each { |mode| new(name, mode).check(version == '1') } }
  end
end

OffsetRuns.run(*ARGV) if $PROGRAM_NAME == __FILE__
