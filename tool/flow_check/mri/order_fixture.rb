# frozen_string_literal: true

# Only this fixed fixture is executed. The receiver and its length are
# both effectful. The second visit can fail, retry, or break a premise.
class OrderedPredicate
  PATH = '<queneau-vm-test>'
  SOURCE = <<~RUBY
    class OrderedPredicate
      def length
        sample
      end

      def one(xs = self)
        if 0 < current(xs).length
          record(:hit)
        else
          record(:miss)
        end
      ensure
        record(:exit)
      end

      def both
        [one, one(self)]
      rescue Again
        record(:retry)
        retry
      ensure
        record(:ensure)
      end
    end
  RUBY
  TARGET = SOURCE.sub('0 < current(xs).length', 'current(xs).length.positive?').freeze
  CASES = %i[normal negative retry receiver failure interrupt].freeze
  INVALID = %i[absent alternative].freeze
  LAWS = %w[numeric-predicates integer-order:length].freeze

  class Again < StandardError; end

  # Coercion makes 0 < value true, but positive? returns false.
  class Other
    def coerce(value)
      [value, 17]
    end

    def positive? = false
  end

  def record(event)
    @events << event
    event
  end

  def current(items)
    @n += 1
    record(@n)
    raise ArgumentError if @kind == :receiver && @n == 2

    items
  end

  def sample
    record(:length)
    if @n == 2
      case @kind
      when :negative then return -1
      when :retry then raise Again
      when :failure then raise ArgumentError
      when :interrupt then raise Interrupt
      when :absent then return nil
      when :alternative then return Other.new
      end
    end
    @n % 2
  end

  def run(kind)
    @kind = kind
    @events = []
    @n = 0
    [both, @events]
  rescue Interrupt, StandardError => e
    [e.class.name, @events]
  end

  def self.samples(dir)
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    [SOURCE, TARGET].each_with_index do |text, side|
      image = RubyVM::InstructionSequence.compile_prism(text, PATH, PATH, 1, options)
      path = File.join(dir, "#{side}.#{image.source_hash}")
      File.binwrite(path, image.to_binary)
      puts path
      image.eval
      (CASES + INVALID).each do |kind|
        warn "S #{side} #{kind}"
        warn "R #{new.run(kind).inspect}"
      end
    end
  end
end
