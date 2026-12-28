# frozen_string_literal: true

# Fixed synthetic methods only. The surrounding driver and audit are
# outside the instrumented ISeq so an injection targets check or its child.
class ReceiverFixtures
  PATH = '<queneau-vm-test>'
  SIMPLE = 'x = nil; :itself'
  LOOP = 'mark; x = nil; :itself'
  RETRY = 'begin; mark; x = nil; :itself; rescue ArgumentError; retry if once; raise; ensure; clean; end'
  REDO = 'begin; mark; x = nil; redo if once; :itself; ensure; clean; end'
  BREAK = 'begin; mark; x = nil; break :itself if second?; :itself; ensure; clean; end'
  FORMS = { simple: SIMPLE, effect: LOOP, cleanup: "begin; #{LOOP}; ensure; clean; end",
            retry: RETRY, redo: REDO, break: BREAK, reread: SIMPLE, returning: 'return 3',
            nested: 'audit { x = nil }; :itself' }.freeze
  ACCEPT = %i[simple effect cleanup retry redo break].freeze
  INPUTS = { none: 0, one: 1, two: 2, failed: 2, cleanup: 2, exhausted: 2, missed: 2 }.freeze

  def self.source(form, after: false)
    call = "audit { #{FORMS.fetch(form)} }"
    how = form == :reread ? "name = #{call}; " : ''
    arg = form == :reread ? 'name' : call
    dot = after ? '.' : '&.'
    "def check(x); if x; #{how}return 42 if x#{dot}respond_to?(#{arg}); end; 0; end\n"
  end

  def audit
    warn 'E audit'
    INPUTS.fetch(@test).times do |i|
      @index = i + 1
      warn "E yield #{@index}"
      result = yield
      warn "E resumed #{@index} #{result.inspect}"
    end
    :itself
  ensure
    warn "E end #{$!.class}" # rubocop:disable Style/SpecialGlobalVars
  end

  def second?
    @index == 2
  end

  def once
    return false unless second? && !@again

    @again = true
  end

  def mark
    @visits += 1
    warn "E mark #{@visits}"
    raise TypeError, 'outside rescue' if @test == :missed && second?
    raise ArgumentError, 'second call' if (@test == :failed && @visits == 2) || (@test == :exhausted && second?)
  end

  def clean
    warn "E clean #{@index} #{$!.class}" # rubocop:disable Style/SpecialGlobalVars
    raise 'cleanup' if @test == :cleanup && second?
  end

  def run(test, receiver)
    @test = test
    @visits = 0
    check(receiver).inspect
  rescue Interrupt, ArgumentError, RuntimeError, TypeError => e
    [e.class, e.message, e.cause&.class].join(' ')
  end

  def self.compile(dir, form, after)
    image = RubyVM::InstructionSequence.compile_prism(source(form, after: after), PATH, PATH, 1)
    key = "#{form}-#{after}"
    file = File.join(dir, "#{key}.#{image.source_hash}")
    File.binwrite(file, image.to_binary)
    puts file
    image.eval
    INPUTS.each_key do |test|
      [true, false, nil].each do |x|
        warn "A #{key} #{test} #{x.inspect}"
        warn "R #{new.run(test, x)}"
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  ReceiverFixtures::FORMS.each_key do |form|
    [false, true].each { |after| ReceiverFixtures.compile(ARGV.fetch(0), form, after) }
  end
end
