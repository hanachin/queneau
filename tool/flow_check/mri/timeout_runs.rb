# frozen_string_literal: true

# Only the checked timeout.rb is loaded. Use the scheduler branch so the
# probe and its interrupt counter always run in a single thread.
class TimeoutRuns
  SOURCE = '0ec7ff3e2653ee199a8011e766524f42dcfe3f4e41af84733a7833e3dc1335bf'
  PATH = '<queneau-vm-test>'
  INPUTS = %i[negative nil zero positive failure interrupt early early_interrupt replace coerce complex
              invalidate].freeze

  # An input that can raise before the sign comparison or use Integer#coerce.
  class Value
    def initialize(mode)
      @mode = mode
    end

    def zero?
      raise IOError if @mode == :early
      raise Interrupt if @mode == :early_interrupt

      false
    end

    def coerce(left) = [left, -1]
  end

  def self.samples(dir, side)
    text = $stdin.read
    text = text.sub('0 > sec', 'sec.negative?') if side == '1'
    opt = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    image = RubyVM::InstructionSequence.compile_prism(text, PATH, PATH, 1, opt)
    name = File.join(dir, "#{side}.#{image.source_hash}")
    File.binwrite(name, image.to_binary)
    puts name
    image.eval
    INPUTS.each do |mode|
      runner = new(mode)
      Fiber.define_singleton_method(:current_scheduler) { runner }
      warn "S #{side} #{mode}"
      warn "R #{runner.run}"
    end
  end

  def initialize(mode)
    @mode = mode
    @events = []
  end

  def timeout_after(sec, klass, message)
    raise 'wrong arguments' unless sec == 12 && klass == RuntimeError && message == 'execution expired'

    @events << :start
    yield sec
  ensure
    @events << :finish
  end

  def input
    case @mode
    when :negative then -7
    when :nil then nil
    when :zero then 0
    when :coerce, :early, :early_interrupt then Value.new(@mode)
    when :complex then Complex(1, 2)
    else 12
    end
  end

  def trial
    n = input
    Timeout.timeout(n, RuntimeError) do |arg|
      raise 'changed value' unless n.equal?(arg)

      @events << :yield
      raise IOError if @mode == :failure
      raise Interrupt if @mode == :interrupt

      42
    ensure
      @events << :ensure
    end
  rescue NoMethodError => e
    "#{e.class}(#{e.name})"
  rescue Interrupt, ArgumentError, IOError => e
    e.class.name
  end

  # Replace only the local read by the comparison. The argument passed
  # by this caller is still the positive integer 12.
  def replaced
    point = TracePoint.new(:line) do |hit|
      next unless hit.path == PATH && hit.lineno == 280

      @events << :write
      hit.binding.local_variable_set(:sec, @mode == :replace ? -7 : nil)
    end
    point.enable { trial }
  end

  def run
    value = %i[replace invalidate].include?(@mode) ? replaced : trial
    [value, *@events].join(' ')
  end
end

TimeoutRuns.samples(*ARGV.drop(1)) if $PROGRAM_NAME == __FILE__ && ARGV.first == '--samples'
