# frozen_string_literal: true

# Run only against a disposable copy of the distribution. A File and a
# File::Stat can have the expected classes but different singleton methods.
class GuardedFiles
  Capacity = Data.define(:to_int)
  SAMPLE = 'streams.txt'
  AFTER_TEST = %w[number zero_size slot_nil slot_false capacity other_slot raise_read interrupt_read].freeze
  CASES = (%w[original normal zero nil early late entry interrupt second replace change unrelated redirect] +
           AFTER_TEST).freeze

  def initialize(mode, path)
    @mode = mode
    @path = path
    @utils = mode == 'redirect' ? FileUtils.dup : FileUtils
    @events = []
    @reads = []
  end

  def streams(left, right)
    first = left.stat
    @second = right.stat
    @other = right.stat
    mode = @mode
    first.define_singleton_method(:blksize) { 0 }
    left.define_singleton_method(:stat) { first }
    second = @second
    utils = @utils
    right.define_singleton_method(:stat) do
      raise IOError if mode == 'early'

      # Switch the destination of this send only, after the first call.
      utils.define_singleton_method(:fu_blksize) { |_st| 8 } if mode == 'redirect'
      second
    end
    second_value(mode)
  end

  def second_value(mode)
    @second.define_singleton_method(:blksize) do
      case mode
      when 'zero' then 0
      when 'nil' then nil
      when 'late' then raise IOError
      when 'redirect' then raise 'wrong blksize'
      when 'second' then Capacity.new(8)
      else 8
      end
    end
    @other.define_singleton_method(:blksize) { Capacity.new(8) }
  end

  def act(env)
    case @mode
    when 'entry' then raise IOError
    when 'interrupt' then raise Interrupt
    when 'replace' then env.local_variable_set(:st, @other)
    when 'change' then @second.define_singleton_method(:blksize) { Capacity.new(8) }
    when 'unrelated' then env.local_variable_set(:s, Capacity.new(8))
    end
  end

  # After the truth test and before the comparison, on the second
  # invocation only. All cases here received an Integer from blksize.
  def at_read(hook)
    return unless AFTER_TEST.include?(@mode) && @last.equal?(@second)

    env = hook.binding
    raise 'wrong value' unless env.local_variable_get(:s) == 8

    @events << 'read'
    case @mode
    when 'raise_read' then raise IOError
    when 'interrupt_read' then raise Interrupt
    when 'other_slot' then env.local_variable_set(:st, @other)
    else
      value = { 'number' => 16, 'zero_size' => 0, 'slot_nil' => nil,
                'slot_false' => false, 'capacity' => Capacity.new(8) }.fetch(@mode)
      env.local_variable_set(:s, value)
    end
  end

  def returned(value)
    @last = value
    return if @mode == 'early' && @last.nil?

    raise 'wrong stat' unless @last.instance_of?(File::Stat)

    @events << 'stat'
  end

  def entry(hook)
    if @mode == 'redirect' && @last.equal?(@second)
      raise 'wrong target' unless hook.self.equal?(@utils) && hook.path == __FILE__ &&
                                  hook.binding.local_variable_get(:_st).equal?(@second)

      @events << 'redirect'
      return
    end
    raise 'unexpected entry' unless hook.path == @path && hook.binding.local_variable_get(:st).equal?(@last)

    @events << 'enter'
    act(hook.binding) if @last.equal?(@second)
  end

  def value(env)
    s = env.local_variable_get(:s)
    case s
    when Capacity then 'capacity'
    when Integer then @mode == 'original' && s.positive? ? 'block' : s.to_s
    when nil then 'nil'
    when false then 'false'
    else raise 'unexpected block size'
    end
  end

  def line(hook)
    return unless hook.path == @path

    case hook.lineno
    when 2080
      @reads << [value(hook.binding), 'skip']
    when 2081
      at_read(hook)
      @reads.last[1] = value(hook.binding)
    end
  end

  def event(hook)
    case [hook.event, hook.method_id]
    when %i[return stat], %i[c_return stat]
      returned(hook.return_value)
    when %i[line fu_blksize]
      line(hook)
    when %i[call fu_blksize]
      entry(hook)
    when %i[call blksize], %i[c_call blksize]
      @events << (hook.self.equal?(@last) ? 'same' : 'other')
    end
  end

  def compare(left, right, different)
    right.seek(1) if different
    streams(left, right) unless @mode == 'original'
    watch = TracePoint.new(:return, :call, :c_return, :c_call, :line) { |hook| event(hook) }
    watch.enable { @utils.compare_stream(left, right) }
  rescue NoMethodError => e
    klass = { 'slot_false' => FalseClass, 'slot_nil' => NilClass }.fetch(@mode, Capacity)
    raise unless e.receiver.instance_of?(klass) && e.name == :zero?

    'zero?'
  rescue IOError, Interrupt => e
    e.class.name
  end

  def run(different)
    result = File.open(SAMPLE) do |left|
      File.open(SAMPLE) { |right| compare(left, right, different) }
    end
    puts [@mode, different, *@reads.flatten].join(' ')
    [result, @events]
  end

  # Expected events and outcomes independent of the Lean read trace.
  module Outcomes
    module_function

    def expected(mode, changed, different)
      trail = %w[stat enter same]
      return [!different, trail] if mode == 'original'
      return ['IOError', trail] if mode == 'early'
      return [!different, trail + %w[stat redirect]] if mode == 'redirect'

      at_entry = trail + %w[stat enter]
      return ['IOError', at_entry] if mode == 'entry'
      return ['Interrupt', at_entry] if mode == 'interrupt'

      calls = [*at_entry, mode == 'replace' ? 'other' : 'same']
      calls << 'read' if AFTER_TEST.include?(mode)
      [expected_value(mode, changed, different), calls]
    end

    def expected_value(mode, changed, different)
      return 'IOError' if %w[late raise_read].include?(mode)
      return 'Interrupt' if mode == 'interrupt_read'
      return 'zero?' if changed && %w[second replace change slot_false slot_nil capacity].include?(mode)

      !different
    end
  end

  def self.run(path, image, version)
    code = File.binread(path)
    iseq = RubyVM::InstructionSequence.compile_prism(code, path, path, 1, specialized_instruction: false)
    abort 'wrong FileUtils image' unless iseq.to_binary == File.binread(image)

    iseq.eval
    abort 'wrong code' unless FileUtils.method(:compare_stream).source_location.first == path

    CASES.product([false, true]).each do |mode, different|
      outcome = new(mode, path).run(different)
      abort "#{mode} #{outcome.inspect}" unless outcome == Outcomes.expected(mode, version == '1', different)
    end
  end
end

GuardedFiles.run(*ARGV) if $PROGRAM_NAME == __FILE__
