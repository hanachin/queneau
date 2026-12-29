# frozen_string_literal: true

# Everything but the compiled methods is the observer. In particular,
# the compared images never call binding. Only the control experiment
# uses a TracePoint to let a returning interrupt change one local.
class NumberStoreFixtures
  PATH = '<queneau-vm-test>'

  FORMS = {
    'immediate' => 'x = xs.size',
    'join' => 'if flag; x = xs.size; else; x = xs.length; end',
    'carry' => "x = xs.to_i\n    step(:between) if flag",
    'resume' => <<~RUBY.chomp
      begin
        step(:enter)
      rescue ArgumentError
        step(:retry)
        retry
      end
      x = xs.size
    RUBY
  }.freeze

  def self.source(kind, after)
    <<~RUBY
      class NumberStoreFixtures
        def probe(xs, flag, y)
          #{FORMS.fetch(kind)}
          #{after ? 'x.zero?' : 'x == 0'} ? step(:zero) : step(:other)
        ensure
          step(:ensure)
        end
      end
    RUBY
  end

  def step(kind)
    @events << kind
    raise ArgumentError if kind == :enter && @events.size == 1
    raise ArgumentError if kind == :between && @mode == 'raise'

    kind
  end

  def size
    step(:size)
    raise ArgumentError if @mode == 'failed'

    @mode == 'nil' ? nil : 0
  end

  def length
    step(:length)
    1
  end

  def to_i
    step(:to_i)
    2
  end

  def observe(mode)
    @mode = mode
    @events = []
    call = -> { probe(self, mode != 'else', 79) }
    result = ENV.key?('QUENEAU_TEST_BRANCH_WRITE') ? trace(call) : call.call
  rescue Interrupt, StandardError => e
    result = e.class
  ensure
    warn "R #{result} #{@events.join(',')}"
  end

  def trace(call)
    watch = TracePoint.new(:line) do |event|
      @queneau_scope = event.binding if event.method_id == :probe && event.path == PATH
    end
    watch.enable(&call)
  end

  def self.execute(dir, kind, modes)
    [false, true].each do |after|
      text = source(kind, after)
      code = RubyVM::InstructionSequence.compile_prism(text, PATH, PATH, 1, specialized_instruction: false)
      path = File.join(dir, "#{kind}-#{after}.#{code.source_hash}")
      File.binwrite(path, code.to_binary)
      puts path
      code.eval
      modes.each do |mode|
        warn "S #{after} #{mode}"
        new.observe(mode)
      end
    end
  end
end

NumberStoreFixtures.execute(ARGV.shift, ARGV.shift, ARGV) if $PROGRAM_NAME == __FILE__
