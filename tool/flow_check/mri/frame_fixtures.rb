# frozen_string_literal: true

# Closed inputs for mri/frames.rb. Only compile and execute these two
# strings, never a source file from a target repository.
module FrameFixtures
  BEFORE = <<~RUBY
    def check(n, choice = n < 0)
      if n > 0
        mark(choice)
        n == 0
      else
        n < 0
      end
    rescue
      retry if again?(n > 0)
      recover(n == 0)
    ensure
      finish(n > 0)
    end
  RUBY
  def self.predicates(src)
    src.gsub('n < 0', 'n.negative?').gsub('n > 0', 'n.positive?').gsub('n == 0', 'n.zero?')
       .gsub('depth > 0', 'depth.positive?').freeze
  end

  AFTER = predicates(BEFORE)
  CALLS = (BEFORE + <<~RUBY).freeze
    def drive(n, provided, depth, *history)
      record(history)
      if depth > 0
        drive(n, provided, depth - 1, depth, n)
      elsif provided
        check(n, n > 0)
      else
        check(n)
      end
    rescue
      caught(n == 0)
    end
  RUBY
  EDITED_CALLS = predicates(CALLS)
  DEPTHS = [0, 1, 3].freeze
  CASES = %w[negative zero positive rescued retry reraised miss cleanup double].freeze

  def self.mark(value)
    warn "M mark #{value}"
    @attempt += 1
    raise Interrupt if @mode == 'miss'
    return if %w[positive cleanup].include?(@mode) || @attempt > 1

    raise 'predicate failed'
  end

  def self.again?(value)
    warn "M again? #{value}"
    @mode == 'retry'
  end

  def self.recover(value)
    warn "M recover #{value}"
    raise ArgumentError if %w[reraised double].include?(@mode)

    value
  end

  def self.finish(value)
    warn "M finish #{value}"
    raise RangeError if %w[cleanup double].include?(@mode)
  end

  def self.record(history)
    warn "M route [#{history.join(',')}]"
    nil
  end

  def self.caught(value)
    warn "M caught #{value}"
    value
  end

  def self.exercise(mode, provided, depth)
    @attempt = 0
    @mode = mode
    number = { 'negative' => -1, 'zero' => 0 }.fetch(mode, 1)
    return drive(number, provided, depth) if depth

    provided ? check(number, true) : check(number)
  rescue Interrupt, StandardError => e
    e.class.name
  end
end

if $PROGRAM_NAME == __FILE__
  path = '<queneau-vm-test>'
  calls = ENV.key?('QUENEAU_TEST_CALLS')
  sources = calls ? [FrameFixtures::CALLS, FrameFixtures::EDITED_CALLS] : [FrameFixtures::BEFORE, FrameFixtures::AFTER]
  depths = calls ? FrameFixtures::DEPTHS : [nil]
  sources.each_with_index do |src, i|
    code = RubyVM::InstructionSequence.compile_prism(src, path, path, 1, specialized_instruction: false)
    file = File.join(ARGV.fetch(0), "#{i}.#{code.source_hash}")
    File.binwrite(file, code.to_binary)
    puts file
    code.eval
    depths.product([false, true]).each do |depth, provided|
      # The branch injector resets when the method starts at word zero.
      next if !calls && provided && ENV.fetch('QUENEAU_TEST_UNWIND') != 'none'

      FrameFixtures::CASES.each do |mode|
        warn "A #{i} #{[mode, depth].compact.join('-')} #{provided}"
        warn "R #{FrameFixtures.exercise(mode, provided, depth)}"
      end
    end
  end
end
