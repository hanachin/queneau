# frozen_string_literal: true

# Two closed examples. No code from the repository under test is run.
module FactoryFixtures
  BEFORE = <<~RUBY
    module FactoryFixtures
      def self.check(flag)
        if flag
          raise Problem.new(message)
        else
          raise Problem.new
        end
      end
    end
  RUBY
  AFTER = BEFORE.sub('Problem.new(message)', 'Problem, message').sub('Problem.new', 'Problem').freeze

  # Log construction and optionally fail inside the initializer.
  class OrdinaryProblem < StandardError
    def initialize(*values)
      FactoryFixtures.argument = values.first
      FactoryFixtures.record("initialize(#{values.size})")
      raise 'construct' if FactoryFixtures.failure == 'construct'

      super
    end
  end

  # .new and .exception intentionally disagree for the negative control.
  class DifferentProblem < OrdinaryProblem
    def self.exception(*)
      RuntimeError.new('another exception')
    end
  end

  class << self
    attr_reader :failure
    attr_accessor :argument

    def record(event)
      @events << event
    end

    def const_missing(name)
      return super unless name == :Problem

      record('lookup')
      raise NameError if failure == 'lookup'

      @klass
    end

    def message
      record('message')
      raise ArgumentError if failure == 'message'

      'bad'
    end

    def exercise(flag, mode, klass = OrdinaryProblem)
      @argument = nil
      @failure = mode
      @events = []
      @klass = klass
      block_given? ? yield : check(flag)
      abort 'expected an exception'
    rescue StandardError => e
      @events + [e.instance_of?(OrdinaryProblem) ? 'Problem' : e.class.name.split('::').last]
    end

    def run(dir)
      controls = []
      rows = []
      files = [BEFORE, AFTER].map.with_index do |text, i|
        code = RubyVM::InstructionSequence.compile_prism(text, '<factory>', '<factory>', 1,
                                                         specialized_instruction: false)
        file = File.join(dir, "exception#{i}.#{code.source_hash}")
        File.binwrite(file, code.to_binary)
        code.eval
        %w[none lookup message construct].product([false, true]).each do |mode, flag|
          rows << [i, mode, flag, exercise(flag, mode)]
        end
        controls << exercise(true, 'none', DifferentProblem)
        singleton_class.send(:remove_method, :check)
        file
      end
      [files, rows, controls]
    end
  end
end
