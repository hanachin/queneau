# frozen_string_literal: true

require_relative 'branch_choices'

# Compare the full live poll operands and visible effects around a
# suspended read. Some inputs intentionally invalidate stable-read.
class SuspendedReads < BranchChoices
  FORMS = { local: 'base', field: '@count', getter: 'amount', chain: 'amount', match: 'amount' }.freeze
  LAWS = %w[unobserved-branch-polls unobserved-forward-jumps
            stable-read:local:base stable-read:@count stable-read:amount].freeze
  INPUTS = %i[first second last nil error interrupt restart late_error late_interrupt
              action_error action_interrupt changed read_error read_interrupt].freeze

  def self.definition(kind, side)
    name = FORMS.fetch(kind)
    select = kind == :match ? 'case select_arm; when 1' : 'if decide(1)'
    middle = kind == :chain ? 'elsif decide(2); %sact(2); ' : ''
    code = "#{select}; %sact(1); #{middle}else; %sact(3); end"
    read = "#{name} + "
    test = code.gsub('%s', side.zero? ? read : '')
    init = "base = 2\n    " if kind == :local
    wrap(kind, "#{init}value = #{read unless side.zero?}(#{test})")
  end

  def initialize(input)
    super
    @count = 2
  end

  def amount
    raise ArgumentError if @input == :read_error
    raise Interrupt if @input == :read_interrupt

    @count
  end

  def select_arm
    record(:test)
    restart
    raise ArgumentError if @input == :error
    raise Interrupt if @input == :interrupt

    @count = 9 if @input == :changed
    return if @input == :nil

    { first: 1, second: 2, action_error: 1, action_interrupt: 1, changed: 1 }.fetch(@input, 3)
  end

  def decide(number)
    if number == 1
      arm = select_arm
      return arm && arm == 1
    end

    record(:again)
    raise ArgumentError if @input == :late_error
    raise Interrupt if @input == :late_interrupt

    @input == :second
  end

  def act(number)
    record(number)
    raise ArgumentError if @input == :action_error
    raise Interrupt if @input == :action_interrupt

    number
  end

  # Source-level oracle. Branch polls run before consuming the
  # condition. Case additionally retains its selector at the test.
  class Expected < BranchChoices::Expected
    def initialize(form, side, input, inject, specialized:)
      super(form, side, input, inject)
      @specialized = specialized
    end

    def start
      @events << :before
      poll('t')
      return unless @input == :restart

      @events.push(:test, :retry, :before)
      poll('t')
    end

    def point(tag)
      poll(@before ? tag : "#{tag}2")
    end

    def amount
      unless %i[local field].include?(@form)
        throw :stop, :error if @input == :read_error
        throw :stop, :interrupt if @input == :read_interrupt
      end
      @before && @input == :changed && @form != :local ? 9 : 2
    end

    def arm
      @events << :test
      throw :stop, :error if @input == :error
      throw :stop, :interrupt if @input == :interrupt

      if %i[first action_error action_interrupt changed].include?(@input)
        point('t1') if @form == :match && !@specialized
        return 1
      end
      point(@input == :nil ? 'n' : 'f') unless @form == :match
      return 3 unless @form == :chain

      remaining
    end

    def remaining
      @events << :again
      throw :stop, :error if @input == :late_error
      throw :stop, :interrupt if @input == :late_interrupt
      return 2 if @input == :second

      point('f')
      3
    end

    def read(_second)
      first = amount unless @before
      value = arm
      first = amount if @before
      @events << value
      throw :stop, :error if @input == :action_error
      throw :stop, :interrupt if @input == :action_interrupt

      if @form == :match ? value == 3 : value != 3
        poll(@before ? "j#{value + first}" : "j#{value}#{first}")
      end
      first + value
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  SuspendedReads.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  options = { injections: (0..6).to_a, jumps: true }
  count = BranchSamples.check_each_mode(ARGV.fetch(0), __FILE__, **options) do |rows, inject, specialized|
    SuspendedReads.check(rows, inject, specialized: specialized)
  end
  puts "#{count} suspended operands, condition effects, live stacks, exceptions and retry"
end
