# frozen_string_literal: true

# Closed set of inputs for the instrumented interpreter. Never evaluate
# a source file supplied by a caller.
module BranchFixtures
  # The common predicate can succeed, fail or raise.
  class Receiver
    def initialize(test)
      @test = test
    end

    def ok?
      raise 'predicate failed' if @test == 'error'

      @test == 'yes'
    end
  end

  def self.source(saved, after, two: true)
    guard = after ? 'x&.ok?' : 'x && x.ok?'
    condition = saved ? "v = #{guard}\n  if v" : "if #{guard}"
    yes = if after
            "raise ArgumentError, \"invalid: \#{arg}\""
          else
            'raise ArgumentError.new("invalid: " + arg)'
          end
    <<~RUBY
      # frozen_string_literal: true
      def check(x, arg)
        #{condition}
          #{yes}
        else
          #{two ? yes.sub('invalid', 'bad') : 'nil'}
        end
      end
    RUBY
  end

  def self.exercise(test)
    x = { 'nil' => nil, 'false' => false }.fetch(test) { Receiver.new(test) }
    raise 'unexpected return' unless check(x, 'value').nil?

    'no'
  rescue Interrupt => e
    raise unless e.message == 'injected at branch checkpoint'

    'interrupt'
  rescue ArgumentError => e
    { 'invalid: value' => 'yes', 'bad: value' => 'no' }.fetch(e.message)
  rescue NoMethodError => e
    raise unless e.name == :ok?

    'missing'
  rescue RuntimeError => e
    raise unless e.message == 'predicate failed'

    'error'
  end
end

if $PROGRAM_NAME == __FILE__
  file = '<queneau-vm-test>'
  [false, true].repeated_permutation(3) do |saved, two, after|
    src = BranchFixtures.source(saved, after, two: two)
    body = RubyVM::InstructionSequence.compile_prism(src, file, file, 1, specialized_instruction: false)
    key = [saved, two, after].join('-')
    path = File.join(ARGV.fetch(0), "#{key}.#{body.source_hash}")
    File.binwrite(path, body.to_binary)
    puts path
    body.eval
    %w[nil false yes no error].each do |test|
      warn "A #{key} #{test}"
      warn "R #{BranchFixtures.exercise(test)}"
    end
  end
end
