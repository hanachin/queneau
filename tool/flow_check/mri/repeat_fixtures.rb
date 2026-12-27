# frozen_string_literal: true

require_relative 'nested_fixtures'

# Only these finite, fixed programs are evaluated. Old and new inputs
# get independent receivers. The second yield may change x.
module RepeatFixtures
  MODES = {
    'retry' => 'retry', 'redo' => 'redo',
    'thenretry' => 'recover; retry', 'thenredo' => 'recover; redo',
    'ifretry' => 'retry if recover', 'ifredo' => 'redo if recover',
    'outerretry' => 'redo if recover', 'outerredo' => 'retry if recover',
    'headerretry' => 'retry if recover', 'headerredo' => 'redo if recover',
    'cancel' => 'redo if recover', 'next' => 'next recover',
    'break' => 'break recover', 'return' => 'return recover', 'value' => 'recover'
  }.freeze
  TESTS = %w[zero once three second repeat recover cleanup finalize interrupt between header false nil].freeze

  def self.source(mode, saved, after)
    cleanup = mode == 'cancel' ? 'break' : 'value'
    source = NestedFixtures.source('value', 2, saved, after, cleanup).sub('recover', MODES.fetch(mode))
    return source.sub('    begin', "    redo if repeat?\n    begin") if mode.start_with?('header')
    return source.sub('fallback', 'retry if fallback') if mode == 'outerretry'
    return source.sub('fallback', 'redo if fallback') if mode == 'outerredo'

    source
  end

  # Mutations to the receiver survive all three kinds of re-entry.
  class Receiver < NestedFixtures::Receiver
    def visit
      visits = { 'zero' => 0, 'once' => 1, 'three' => 3 }.fetch(@test, 2)
      1.upto(visits) do |index|
        @index = index
        @calls = @fallbacks = @cleanups = @guards = 0
        warn "E yield #{index}"
        value = yield argument, 'value'
        warn "E received #{token(value)}"
        raise 'between failed' if @test == 'between'
      end
      60
    end

    def repeat?
      @guards += 1
      warn "E guard #{@guards}"
      raise 'header failed' if @test == 'header' && @guards == 2

      @guards == 1 || @guards == 3
    end

    def ok?
      @calls += 1
      warn "E predicate #{@calls}"
      raise 'predicate failed' if @test == 'second' && @index == 2 && @calls == 1
      raise 'predicate failed' if @test == 'repeat' && @calls == 2

      @calls <= 2
    end

    def recover # rubocop:disable Naming/PredicateMethod
      observe('recover')
      raise 'recover failed' if @test == 'recover' && @calls == 2

      @calls < 2
    end

    def fallback # rubocop:disable Naming/PredicateMethod
      @fallbacks += 1
      observe('fallback')
      @fallbacks == 1
    end

    def cleanup
      @cleanups += 1
      observe('cleanup')
      raise 'cleanup failed' if @test == 'cleanup' && @cleanups == 2
      raise Interrupt, 'cleanup interrupted' if @test == 'interrupt' && @index == 2 && @cleanups == 1

      91
    end

    def finalize
      observe('finalize')
      raise 'finalize failed' if @test == 'finalize' && @index == 2
    end

    private

    def argument
      return self unless @index == 2

      { 'false' => false, 'nil' => nil }.fetch(@test, self)
    end

    def token(value)
      { nil => 'n', true => 't', false => 'f' }.fetch(value, value)
    end
  end
end

if $PROGRAM_NAME == __FILE__
  file = '<queneau-vm-test>'
  RepeatFixtures::MODES.keys.product([true, false], [false, true]).each do |mode, saved, after|
    src = RepeatFixtures.source(mode, saved, after)
    body = RubyVM::InstructionSequence.compile_prism(src, file, file, 1, specialized_instruction: false)
    key = [mode, saved, after].join('-')
    path = File.join(ARGV.fetch(0), "#{key}.#{body.source_hash}")
    File.binwrite(path, body.to_binary)
    puts path
    body.eval
    RepeatFixtures::TESTS.each do |test|
      warn "A #{key} #{test}"
      warn "R #{RepeatFixtures::Receiver.new(test).exercise}"
    end
  end
end
