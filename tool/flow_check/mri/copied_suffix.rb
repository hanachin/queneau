# frozen_string_literal: true

# Copied literals on both sides of a call. Only this fixed program runs
# on the instrumented VM. The CLI test checks the same two sources.
class CopiedSuffix
  SOURCE = <<~RUBY
    # frozen_string_literal: false
    class CopiedSuffix
      def wrapped(i)
        'start[' + i.to_s + ']'
      end

      def elements
        'Vector[' + @elements.join(', ') + ']'
      end

      def both
        [wrapped(self), elements]
      ensure
        @events << :ensure
      end
    end
  RUBY
  TARGET = SOURCE.sub("'start[' + i.to_s + ']'", "\"start[\#{i.to_s}]\"")
                 .sub("'Vector[' + @elements.join(', ') + ']'", %q("Vector[#{@elements.join(', ')}]")).freeze
  CASES = %i[normal error interrupt].freeze
  POINTS = %w[observe method-leave caller-leave method-pop ensure-pop].freeze

  def to_s
    @events << (@events.size + 1)
    if @events.length == 2
      raise ArgumentError if @kind == :error
      raise Interrupt if @kind == :interrupt
    end
    @events.last.to_s
  end

  def run(kind)
    @kind = kind
    @events = []
    @elements = [self]
    [both, @events]
  rescue ArgumentError, Interrupt => e
    [e.class.name, @events]
  end

  def self.samples
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    path = '<queneau-vm-test>'
    [SOURCE, TARGET].each_with_index do |text, side|
      RubyVM::InstructionSequence.compile_prism(text, path, path, 1, options).eval
      CASES.each do |kind|
        warn "S #{side} #{kind}"
        warn "R #{new.run(kind).inspect}"
      end
    end
  end

  def self.check(ruby)
    POINTS.product([false, true]).sum do |point, specialized|
      caller = point == 'caller-leave'
      env = BranchSamples.environment(0, jumps: true, specialized: specialized, handler_jumps: true, nested: true)
                         .merge('QUENEAU_TEST_UNWIND' => caller ? 'method-leave' : point,
                                'QUENEAU_TEST_SECOND' => caller ? '1' : nil)
      _, trace, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--samples')
      abort trace unless status.success?

      rows = ComposedCalls.observations(trace)
      CASES.each do |kind|
        left, right = [0, 1].map { |side| rows.fetch([side, kind]) }
        want = expected(point, kind)
        abort "#{point} #{kind}: #{left} / #{right}" unless left == right && left.last == "R #{want.inspect}"
      end
      CASES.size
    end
  end

  def self.expected(point, kind)
    return ['Interrupt', [1, :ensure]] if point == 'method-leave'

    result = case kind
             when :normal then point == 'caller-leave' ? 'Interrupt' : %w[start[1] Vector[2]]
             when :error then %w[method-pop ensure-pop].include?(point) ? 'Interrupt' : 'ArgumentError'
             when :interrupt then 'Interrupt'
             end
    [result, [1, 2, :ensure]]
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  CopiedSuffix.samples
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  require_relative 'composed_calls'
  puts "#{CopiedSuffix.check(ARGV.fetch(0))} paired runs with string copies, calls, exceptions and polls"
end
