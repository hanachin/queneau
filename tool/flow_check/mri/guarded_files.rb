# frozen_string_literal: true

# Run only against a disposable copy of the distribution. A File and a
# File::Stat can have the expected classes but different singleton methods.
class GuardedFiles
  Capacity = Data.define(:to_int)
  CASES = %w[original normal zero nil early late entry interrupt second replace change unrelated].freeze

  def initialize(mode, path)
    @mode = mode
    @path = path
    @events = []
  end

  def streams(left, right)
    first = left.stat
    @second = right.stat
    @other = right.stat
    mode = @mode
    first.define_singleton_method(:blksize) { 0 }
    left.define_singleton_method(:stat) { first }
    second = @second
    right.define_singleton_method(:stat) do
      raise IOError if mode == 'early'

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

  def returned(value)
    @last = value
    return if @mode == 'early' && @last.nil?

    raise 'wrong stat' unless @last.instance_of?(File::Stat)

    @events << 'stat'
  end

  def event(hook)
    case [hook.event, hook.method_id]
    when %i[return stat], %i[c_return stat]
      returned(hook.return_value)
    when %i[call fu_blksize]
      raise 'unexpected entry' unless hook.path == @path && hook.binding.local_variable_get(:st).equal?(@last)

      @events << 'enter'
      act(hook.binding) if @last.equal?(@second)
    when %i[call blksize], %i[c_call blksize]
      @events << (hook.self.equal?(@last) ? 'same' : 'other')
    end
  end

  def compare(left, right, different)
    right.seek(1) if different
    streams(left, right) unless @mode == 'original'
    watch = TracePoint.new(:return, :call, :c_return, :c_call) { |hook| event(hook) }
    watch.enable { FileUtils.compare_stream(left, right) }
  rescue NoMethodError => e
    raise unless e.receiver.is_a?(Capacity) && e.name == :zero?

    'zero?'
  rescue IOError, Interrupt => e
    e.class.name
  end

  def run(different)
    result = File.open(@path) do |left|
      File.open(@path) { |right| compare(left, right, different) }
    end
    [result, @events]
  end

  def self.expected(mode, changed, different)
    trail = %w[stat enter same]
    return [!different, trail] if mode == 'original'
    return ['IOError', trail] if mode == 'early'

    at_entry = trail + %w[stat enter]
    return ['IOError', at_entry] if mode == 'entry'
    return ['Interrupt', at_entry] if mode == 'interrupt'

    value = mode == 'late' ? 'IOError' : !different
    value = 'zero?' if changed && %w[second replace change].include?(mode)
    [value, [*at_entry, mode == 'replace' ? 'other' : 'same']]
  end

  def self.run(path, image, version)
    code = File.binread(path)
    iseq = RubyVM::InstructionSequence.compile_prism(code, path, path, 1, specialized_instruction: false)
    abort 'wrong FileUtils image' unless iseq.to_binary == File.binread(image)

    iseq.eval
    abort 'wrong code' unless FileUtils.method(:compare_stream).source_location.first == path

    CASES.product([false, true]).each do |mode, different|
      outcome = new(mode, path).run(different)
      abort "#{mode} #{outcome.inspect}" unless outcome == expected(mode, version == '1', different)
    end
  end
end

GuardedFiles.run(*ARGV) if $PROGRAM_NAME == __FILE__
