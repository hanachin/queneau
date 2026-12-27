# frozen_string_literal: true

require_relative 'handler_fixtures'

# Each continuation has an observable effect. The result alone cannot
# distinguish next from a normal value, or break from a normal visit.
module NestedFixtures
  ACTIONS = %w[value return break next].freeze
  MODES = ACTIONS.product([2, 3], ACTIONS).freeze
  TESTS = %w[nil false yes no error convert recover cleanup fallback cascade finalize visit finish interrupt].freeze

  def self.wrap(lines, klass, recover, cleanup)
    ["begin\n", *lines.map { |line| "  #{line}" }, "rescue #{klass}\n", "  #{recover}\n",
     "ensure\n", "  #{cleanup}\n", "end\n"]
  end

  def self.source(action, depth, saved, after, ensure_action = 'value')
    lines = BranchFixtures.source(saved, after, two: false).lines[2...-1].map { |line| line.delete_prefix('  ') }
    recovery = action == 'value' ? 'recover' : "#{action} recover"
    cleanup = ensure_action == 'value' ? 'cleanup' : "#{ensure_action} cleanup"
    lines = wrap(lines, 'ArgumentError', recovery, cleanup)
    lines = wrap(lines, 'Exception', 'fallback', 'finalize')
    lines = wrap(lines, 'Exception', 'last_chance', 'complete') if depth == 3
    <<~RUBY_SOURCE
      # frozen_string_literal: true
      def check
        result = visit do |x, arg|
      #{lines.map { |line| "    #{line}" }.join.chomp}
        end
        finish(result)
      end
    RUBY_SOURCE
  end

  # No special handling of a block exit inside visit. The code after
  # yield is entered only when the block returns a value or takes next.
  class Receiver
    def initialize(test)
      @test = test
    end

    def visit
      x = { 'nil' => nil, 'false' => false }.fetch(@test, self)
      value = yield x, @test == 'convert' ? HandlerFixtures::Message.new : 'value'
      warn "E visit #{value.nil? ? 'n' : value}"
      raise 'visit failed' if @test == 'visit'

      60
    end

    def token(value)
      value
    end

    def finish(value)
      warn "E finish #{token(value)}"
      raise 'finish failed' if @test == 'finish'

      70
    end

    def ok?
      warn 'E predicate'
      raise 'predicate failed' if @test == 'error'

      @test != 'no'
    end

    def observe(name)
      warn "E #{name} #{HandlerFixtures.chain($!)}" # rubocop:disable Style/SpecialGlobalVars
    end

    def recover
      observe('recover')
      raise 'recover failed' if %w[recover fallback cascade].include?(@test)

      42
    end

    def cleanup
      observe('cleanup')
      raise 'cleanup failed' if %w[cleanup cascade].include?(@test)
      raise Interrupt, 'cleanup interrupted' if @test == 'interrupt'

      91
    end

    def fallback
      observe('fallback')
      raise 'fallback failed' if %w[fallback cascade].include?(@test)

      37
    end

    def finalize
      observe('finalize')
      raise 'finalize failed' if %w[finalize cascade].include?(@test)
    end

    def last_chance
      observe('last_chance')
      81
    end

    def complete
      observe('complete')
    end

    def exercise
      "return #{token(check)}"
    rescue StandardError, Interrupt => e
      "raise #{HandlerFixtures.chain(e)}"
    end
  end
end

if $PROGRAM_NAME == __FILE__
  file = '<queneau-vm-test>'
  NestedFixtures::MODES.product([true, false], [false, true]).each do |(action, depth, ensure_action), saved, after|
    src = NestedFixtures.source(action, depth, saved, after, ensure_action)
    body = RubyVM::InstructionSequence.compile_prism(src, file, file, 1, specialized_instruction: false)
    key = ["#{action}#{depth}#{ensure_action}", saved, after].join('-')
    path = File.join(ARGV.fetch(0), "#{key}.#{body.source_hash}")
    File.binwrite(path, body.to_binary)
    puts path
    body.eval
    NestedFixtures::TESTS.each do |test|
      warn "A #{key} #{test}"
      warn "R #{NestedFixtures::Receiver.new(test).exercise}"
    end
  end
end
