# frozen_string_literal: true

require_relative 'argument_fixtures'

# Only the code compiled under the fixture path is traced. This callback
# stays outside it so the exception can be raised on a chosen invocation.
class Session
  def initialize(fail_at)
    @fail_at = fail_at
    @calls = 0
  end

  def effect
    @calls += 1
    warn "E #{@calls}"
    raise 'callback' if @calls == @fail_at

    :missing
  end

  FORMS = {
    ignored: 'id',
    once: 'yield; id',
    twice: 'yield; yield; id',
    named: 'block.call; id',
    keyword: 'yield; id',
    result: 'yield',
    without: 'block_given? ? nil : id',
    guarded: 'yield; yield; id'
  }.freeze

  def self.source(kind, after)
    signature = { named: 'id, &block', keyword: 'id:' }.fetch(kind, 'id')
    input = kind == :keyword ? 'id: input' : 'input'
    body = kind == :result ? ':missing' : 'effect'
    call = "lookup(#{input}) { #{body} }"
    test = "#{after ? '.' : '&.'}respond_to?(:itself)"
    check = "return 42 if #{call}#{test}"
    check = "if (who = #{call}); return 42 if who#{test}; end" if kind == :guarded
    <<~RUBY
      class Session
        def lookup(#{signature})
          #{FORMS.fetch(kind)}
        end
        def label(input)
          #{check}
          0
        end
      end
    RUBY
  end

  def self.run(dir, kind, after)
    path = ArgumentFixtures::PATH
    image = RubyVM::InstructionSequence.compile_prism(source(kind, after), path, path, 1)
    file = File.join(dir, "#{kind}-#{after}.#{image.source_hash}")
    File.binwrite(file, image.to_binary)
    puts file
    image.eval
    ArgumentFixtures::VALUES.each do |id, value|
      3.times do |stop|
        warn "A #{kind} #{after} #{id}-#{stop}"
        observe(value, stop)
      end
    end
  end

  def self.observe(value, stop)
    warn "R #{Session.new(stop).label(value)}"
  rescue Interrupt, RuntimeError => e
    warn "R #{e.class} #{e.message}"
  end
end

if $PROGRAM_NAME == __FILE__
  Session::FORMS.each_key do |kind|
    [false, true].each { |after| Session.run(ARGV.fetch(0), kind, after) }
  end
end
