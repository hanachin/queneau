# frozen_string_literal: true

require_relative 'branch_fixtures'

# Only the fixed examples below run on the instrumented VM.
module HandlerFixtures
  MODES = %w[both rescue ensure all matcher bare].freeze
  TESTS = %w[nil false yes no error convert match recover cleanup both interrupt].freeze

  def self.source(mode, saved, after)
    klass = { 'all' => 'Exception', 'matcher' => 'Matcher' }.fetch(mode, 'ArgumentError')
    tail = []
    clause = mode == 'bare' ? 'rescue' : "rescue #{klass}"
    tail << "#{clause}\n  recover" unless mode == 'ensure'
    tail << "ensure\n  cleanup" unless mode == 'rescue'
    BranchFixtures.source(saved, after, two: false).sub(/^end$/, (tail << 'end').join("\n"))
  end

  def self.reason(error)
    case error
    when RuntimeError then "RuntimeError:#{error.message.delete_suffix(' failed')}"
    when Interrupt
      where = error.message.delete_prefix('injected at ').delete_suffix(' interrupted')
      "Interrupt:#{where == 'branch checkpoint' ? 'gate' : where}"
    when ArgumentError
      raise 'unexpected message' unless error.message == 'invalid: value'

      'ArgumentError'
    when NoMethodError
      raise 'unexpected missing method' unless error.name == :ok?

      'NoMethodError'
    else raise error
    end
  end

  def self.chain(error)
    return '-' unless error

    names = []
    while error
      names << reason(error)
      error = error.cause
    end
    names.join('/')
  end

  # Both conversions fail after the same effect.
  class Message
    def to_str
      warn 'E convert'
      raise 'conversion failed'
    end
    alias to_s to_str
  end

  # The handler's own match can fail before recover is called.
  class Matcher
    def self.===(error)
      warn "E match #{HandlerFixtures.chain(error)}"
      raise 'match failed' if HandlerFixtures.test == 'match'

      # checkmatch passes through the return value of ===.
      0 if error.is_a?(ArgumentError)
    end
  end

  class << self
    attr_reader :test

    def ok?
      warn 'E predicate'
      raise 'predicate failed' if test == 'error'

      test != 'no'
    end

    # miniruby has no English library. Observe the active exception in this frame.
    def active
      HandlerFixtures.chain($!) # rubocop:disable Style/SpecialGlobalVars
    end

    def recover
      warn "E recover #{active}"
      raise 'recover failed' if %w[recover both].include?(test)
      raise Interrupt, 'recover interrupted' if test == 'interrupt'

      42
    end

    def cleanup
      warn "E cleanup #{active}"
      raise 'cleanup failed' if %w[cleanup both].include?(test)
      raise Interrupt, 'cleanup interrupted' if test == 'interrupt'

      17
    end

    def exercise(name)
      @test = name
      x = { 'nil' => nil, 'false' => false }.fetch(name, self)
      result = check(x, name == 'convert' ? Message.new : 'value')
      "return #{result.nil? ? 'n' : result}"
    rescue StandardError, Interrupt => e
      "raise #{HandlerFixtures.chain(e)}"
    end
  end
end

if $PROGRAM_NAME == __FILE__
  Matcher = HandlerFixtures::Matcher
  file = '<queneau-vm-test>'
  HandlerFixtures::MODES.product([true, false], [false, true]).each do |mode, saved, after|
    src = HandlerFixtures.source(mode, saved, after)
    body = RubyVM::InstructionSequence.compile_prism(src, file, file, 1, specialized_instruction: false)
    key = [mode, saved, after].join('-')
    path = File.join(ARGV.fetch(0), "#{key}.#{body.source_hash}")
    File.binwrite(path, body.to_binary)
    puts path
    body.eval
    HandlerFixtures::TESTS.each do |test|
      warn "A #{key} #{test}"
      warn "R #{HandlerFixtures.exercise(test)}"
    end
  end
end
