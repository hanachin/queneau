# frozen_string_literal: true

# Only this fixed program runs in the instrumented interpreter. The
# method writes a global, a block reads and writes its current parent,
# and two other methods use contracts on each visit.
class MixedFrames
  PATH = '<queneau-vm-test>'
  LAWS = ['numeric-predicates', 'global-alias:$>:$DEFAULT_OUTPUT'].freeze
  SOURCE = <<~CODE
    class MixedFrames
      def empty(xs)
        n = xs.length
        n == 0
      end

      def output(io = $>)
        io
      end

      def copy(rest, xs = self)
        remember { |v| rest = v }
        old, $mixed_marker = $mixed_marker, nil
        cleared(old, $mixed_marker)
        val = nil
        2.times do
          has_arg, val = empty(xs), rest
          visit(has_arg, val, output)
        end
        val
      rescue Again
        record(:retry)
        retry
      ensure
        record(:ensure)
      end
    end
  CODE
  FINAL = SOURCE.sub('n == 0', 'n.zero?').sub('$>', '$DEFAULT_OUTPUT')
                .sub('old, $mixed_marker = $mixed_marker, nil', 'old = $mixed_marker; $mixed_marker = nil')
                .sub('has_arg, val = empty(xs), rest', 'has_arg = empty(xs); val = rest').freeze
  CASES = %i[normal update retry failure].freeze
  BROKEN = %i[bad_number bad_alias].freeze
  POINTS = %w[normal method-leave block-leave method-pop block-pop rescue-miss rescue-pop ensure-pop].freeze

  class Again < StandardError; end

  def remember(&scope)
    @scope = scope
  end

  def record(event)
    @events << event
  end

  def cleared(old, current)
    record([:clear, old, current])
  end

  def length
    @count += 1
    record(@count)
    if @count == 2
      @scope.call(19) if @kind == :update
      raise Again if @kind == :retry
      raise ArgumentError if @kind == :failure
      return nil if @kind == :bad_number

      alias $DEFAULT_OUTPUT $mixed_marker if @kind == :bad_alias # rubocop:disable Style/GlobalVars
    end
    (@count - 1) % 2
  end

  def visit(left, right, stream)
    record([left, right, stream.equal?($stdout)])
  end

  def run(kind)
    @kind = kind
    @events = []
    @count = 0
    $mixed_marker = 23 # rubocop:disable Style/GlobalVars
    alias $DEFAULT_OUTPUT $>
    [kind == :normal ? copy(17, self) : copy(17), @events]
  rescue Interrupt, StandardError => e
    [e.class.name, @events]
  ensure
    alias $DEFAULT_OUTPUT $>
  end

  def self.samples(dir)
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    [SOURCE, FINAL].each_with_index do |text, side|
      image = RubyVM::InstructionSequence.compile_prism(text, PATH, PATH, 1, options)
      path = File.join(dir, "#{side}.#{image.source_hash}")
      File.binwrite(path, image.to_binary)
      puts path
      image.eval
      (CASES + BROKEN).each do |kind|
        warn "S #{side} #{kind}"
        warn "R #{new.run(kind).inspect}"
      end
    end
  end
end
