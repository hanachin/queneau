# frozen_string_literal: true

require_relative 'suspended_reads'

# A conditional assignment can suspend an entire argument list.
# MRI reserves space for the assignment result beneath the receiver.
class SuspendedArguments < SuspendedReads
  FORMS = { local: 'base[key]', literal: 'target[2]', getter: 'target[amount]',
            chain: 'target[amount]', match: 'target[amount]' }.freeze
  LAWS = %w[unobserved-branch-polls unobserved-forward-jumps stable-read:target
            stable-read:amount stable-read:local:base stable-read:local:key].freeze
  INPUTS = [*SuspendedReads::INPUTS, :target_error, :target_interrupt, :store_error, :store_interrupt].freeze

  def self.definition(kind, side)
    select = kind == :match ? 'case select_arm; when 1' : 'if decide(1)'
    middle = kind == :chain ? 'elsif decide(2); %sact(2); ' : ''
    code = "#{select}; %sact(1); #{middle}else; %sact(3); end"
    assignment = "#{FORMS.fetch(kind)} = "
    test = code.gsub('%s', side.zero? ? assignment : '')
    init = "base = self\n    key = 2\n    " if kind == :local
    wrap(kind, "#{init}value = #{assignment unless side.zero?}(#{test})")
  end

  def target
    raise ArgumentError if @input == :target_error
    raise Interrupt if @input == :target_interrupt

    self
  end

  def []=(key, value)
    record(:store)
    record(key)
    record(value)
    raise ArgumentError if @input == :store_error
    raise Interrupt if @input == :store_interrupt

    -1
  end

  # The same action can appear on different sides of a jump interrupt.
  class Expected < SuspendedReads::Expected
    def point(tag)
      poll(@before ? tag : "#{tag}2objectn")
    end

    def index
      return 2 if @form == :local

      throw :stop, :error if @input == :target_error
      throw :stop, :interrupt if @input == :target_interrupt

      @form == :literal ? 2 : amount
    end

    def store(key, value)
      @events.push(:store, key, value)
      throw :stop, :error if @input == :store_error
      throw :stop, :interrupt if @input == :store_interrupt
    end

    def read(_second)
      key = index unless @before
      value = arm
      key = index if @before
      @events << value
      throw :stop, :error if @input == :action_error
      throw :stop, :interrupt if @input == :action_interrupt

      jump = @form == :match ? value == 3 : value != 3
      poll("j#{value}#{key}objectn") if jump && !@before
      store(key, value)
      poll("j#{value}") if jump && @before
      value
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  SuspendedArguments.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  options = { injections: (0..6).to_a, jumps: true }
  count = BranchSamples.check_each_mode(ARGV.fetch(0), __FILE__, **options) do |rows, inject, specialized|
    SuspendedArguments.check(rows, inject, specialized: specialized)
  end
  puts "#{count} suspended arguments, assignment stores, live stacks, interrupts and retry"
end
