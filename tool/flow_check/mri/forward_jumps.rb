# frozen_string_literal: true

# Only fixed fixtures are evaluated. The method doing the work occupies
# a separate ISeq so rescue/ensure in the caller do not change its tail.
class ForwardJumps
  PATH = '<queneau-vm-test>'
  LAW = 'unobserved-forward-jumps'
  INPUTS = %i[left middle right nil failure finish_error frozen].freeze
  FORMS = {
    local: ['x = ', %w[1 2]],
    field: ['@choice = ', %w[fetch(1) fetch(2)]],
    case_field: ['@choice = ', %w[fetch(1) fetch(2)]],
    global: ['$choice = ', %w[fetch(1) fetch(2)]],
    triple: ['x = ', %w[fetch(1) fetch(2) fetch(3)]],
    call: ['', %w[fetch(1) fetch(2)]],
    nested: ['', %w[fetch(1) fetch(2) fetch(3)]],
    rescued: ['', %w[fetch(1) fetch(2)]]
  }.freeze

  def self.headings(kind)
    return ["case flag\nwhen wanted?", 'else'] if kind == :case_field

    FORMS.fetch(kind).last.size == 3 ? ['if flag', 'elsif another?', 'else'] : ['if flag', 'else']
  end

  def self.body(kind, side)
    target, values = FORMS.fetch(kind)
    keys = headings(kind)
    parts = keys.zip(values).map do |test, value|
      assignment = side.zero? ? target : ''
      tail = side.zero? && target.empty? ? "\n  finish" : ''
      "#{test}\n  #{assignment}#{value}#{tail}"
    end
    parts << (side == 1 ? "#{' ' * target.length}end" : 'end')
    parts << 'finish' if side == 1 && target.empty?
    parts[0] = target + parts[0] if side == 1
    parts.join("\n")
  end

  def self.definition(kind, side)
    pre = kind == :rescued ? "    raise ArgumentError\n  rescue ArgumentError\n" : ''
    post = kind == :rescued ? "  ensure\n    cleanup\n" : ''
    code = body(kind, side).lines.map { |line| "    #{line}" }.join
    "class ForwardJumps\n  def probe(flag, x = 0)\n#{pre}#{code}\n#{post}  end\nend\n"
  end

  def initialize(input)
    @events = [:start]
    @input = input
  end

  def wanted?
    @events << :wanted
    true
  end

  def another?
    @events << :another
    @input == :middle
  end

  def fetch(number)
    @events << :"fetch#{number}"
    raise ArgumentError if @input == :failure

    number
  end

  def finish
    @events << :finish
    raise ArgumentError if @input == :finish_error

    42
  end

  def cleanup
    @events << :cleanup
  end

  # Observe the store at a precise interrupt checkpoint.
  # rubocop:disable Style/GlobalVars
  def sample
    $choice = @choice = 0
    freeze if @input == :frozen
    flag = %i[left failure].include?(@input) unless @input == :nil
    value = begin
      probe(flag)
    rescue Interrupt
      :interrupt
    rescue ArgumentError
      :error
    rescue FrozenError
      :frozen
    ensure
      @events << :ensure
    end
    "#{value} #{$choice} #{@choice} #{@events.join(',')}"
  end

  # rubocop:enable Style/GlobalVars

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    FORMS.each_key do |kind|
      [0, 1].each do |side|
        RubyVM::InstructionSequence.compile_prism(definition(kind, side), PATH, PATH, 1, **options).eval
        INPUTS.each do |input|
          warn "S #{kind} #{side} #{input}"
          warn "R #{new(input).sample}"
        end
      end
    end
  end

  # The instrumented VM numbers taken branch checks in each method.
  # In the rescue ISeq it also numbers the forward jump, independently
  # of the dedicated handler-selection probes in live.inc.
  def self.select_path(kind, input, events, poll)
    if kind == :case_field
      events << :wanted
      return 2 unless %i[left failure].include?(input)

      poll.call('tt')
      return 1
    end
    return 1 if %i[left failure].include?(input)

    poll.call(input == :nil ? 'n' : 'f') unless kind == :rescued
    return 2 if FORMS.fetch(kind).last.size == 2

    events << :another
    return 2 if input == :middle

    poll.call('f')
    3
  end

  def self.extra_jump?(kind, value)
    # MRI emits the else clause first for case, last for if.
    kind == :case_field ? value == 2 : value < FORMS.fetch(kind).last.size
  end

  def self.outcome(kind, side, input, events, poll)
    value = select_path(kind, input, events, poll)
    if kind != :local
      events << :"fetch#{value}"
      return :error if input == :failure
    end
    target = FORMS.fetch(kind).first
    poll.call(target.empty? ? 'j' : "j#{value}") if side == 1 && extra_jump?(kind, value)
    return :frozen if input == :frozen && %i[field case_field].include?(kind)
    return value unless target.empty?

    events << :finish
    input == :finish_error ? :error : 42
  end

  def self.expected(kind, side, input, inject)
    events = [:start]
    polls = []
    poll = lambda do |mark|
      polls << mark
      throw :stop, :interrupt if inject == polls.size
    end
    value = catch(:stop) { outcome(kind, side, input, events, poll) }
    events << :cleanup if kind == :rescued
    choice = kind == :global && value.is_a?(Integer) ? value : 0
    field = %i[field case_field].include?(kind) && value.is_a?(Integer) ? value : 0
    [polls, [value.to_s, choice.to_s, field.to_s, (events << :ensure).join(',')]]
  end

  def self.check(rows, inject)
    FORMS.keys.product([0, 1], INPUTS).each do |kind, side, input|
      actual = rows.fetch([kind, side, input])
      want = expected(kind, side, input, inject)
      abort "jumps #{[kind, side, input, inject, want, actual].inspect}" unless actual == want
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  ForwardJumps.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  opts = { jumps: true, handler_jumps: true, injections: [0, 1, 2], nested: true }
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, **opts, &ForwardJumps.method(:check))
  puts "#{count} branch and jump checkpoints with calls, failures, rescue, ensure and injected interrupts"
end
