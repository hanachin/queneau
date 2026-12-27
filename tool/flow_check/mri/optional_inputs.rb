# frozen_string_literal: true

# Only these fixed methods execute. The same sources exercise the CLI
# and the instrumented VM, with a separate caller to capture exceptions.
class OptionalInputs
  PATH = '<queneau-vm-test>'
  NUMERIC = ['n > 0', 'n.positive?'].freeze
  READ = ['n && n.to_s', 'n&.to_s'].freeze
  HELD = %i[absent boolean wrong].freeze
  FORMS = {
    zero: ['n = 0', '', NUMERIC],
    dynamic: ['n = initial', '', NUMERIC],
    rest: ['n = 42, other = touch, *tail', '', NUMERIC],
    conditional: ['flag, n = initial', "n = update if flag\n", NUMERIC],
    guarded: ['n = nil', '', NUMERIC.map { |test| "#{test} if n" }],
    overwritten: ['n = false', "n = 2\n", NUMERIC],
    maybe: ['n = nil', '', READ],
    absent: ['n = nil', '', NUMERIC],
    boolean: ['n = false', '', READ],
    wrong: ['flag, n = 0', "n = nil if flag\n", NUMERIC]
  }.freeze
  INPUTS = %i[omitted value other replace raise_default raise_update rest].freeze

  def self.definition(name, side)
    arguments, prefix, tests = FORMS.fetch(name)
    body = (prefix + tests.fetch(side)).lines.map { |line| "    #{line}" }.join
    "class OptionalInputs\n  def probe(#{arguments})\n#{body}\n  end\nend\n"
  end

  def initialize(name, input)
    @name = name
    @input = input
    @events = [:start]
  end

  def initial
    @events << :initial
    raise ArgumentError if @input == :raise_default

    -2
  end

  def touch
    @events << :touch
    :ok
  end

  def update
    @events << :update
    raise ArgumentError if @input == :raise_update

    3
  end

  def arguments
    values = { value: [5], other: [-8], rest: [0] }.fetch(@input, [])
    values.push(6, 7, 8) if @name == :rest && @input == :rest
    values.unshift(%i[replace raise_update].include?(@input)) if %i[conditional wrong].include?(@name)
    values
  end

  def sample
    value = begin
      probe(*arguments)
    rescue Interrupt
      :interrupt
    rescue ArgumentError
      :argument
    rescue NoMethodError => e
      e.name
    ensure
      @events << :ensure
    end
    "#{value.inspect} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    FORMS.each_key do |name|
      [0, 1].each do |side|
        RubyVM::InstructionSequence.compile_prism(definition(name, side), PATH, PATH, 1, **options).eval
        INPUTS.each do |input|
          warn "S #{name} #{side} #{input}"
          warn "R #{new(name, input).sample}"
        end
      end
    end
  end

  def self.check(rows, inject)
    (FORMS.keys - HELD).product(INPUTS).each do |name, input|
      before, after = [0, 1].map { |side| rows.fetch([name, side, input]) }
      abort "different #{[name, input, inject, before, after].inspect}" unless before == after
    end
    check_outcomes(rows, inject)
  end

  def self.expected(inject)
    branch = inject == 1 ? ':interrupt' : 'false'
    supplied = inject == 1 ? ':interrupt' : 'true'
    {
      %i[conditional raise_default] => %w[:argument start,initial,ensure],
      %i[conditional raise_update] => %w[:argument start,initial,update,ensure],
      %i[conditional omitted] => [branch, 'start,initial,ensure'],
      %i[conditional value] => [supplied, 'start,ensure'],
      %i[rest rest] => %w[false start,ensure],
      %i[rest value] => %w[true start,touch,ensure]
    }
  end

  def self.check_outcomes(rows, inject)
    lookup = ->(name, input) { [0, 1].map { |side| rows.fetch([name, side, input]).last } }
    expected(inject).each do |(name, input), want|
      got = lookup.call(name, input).first
      abort [name, input, inject, got, want].inspect unless got == want
    end
    branch = inject == 1 ? ':interrupt' : 'false'
    { absent: [:omitted, %w[:> :positive?]], boolean: [:omitted, [branch, '"false"']],
      wrong: [:replace, %w[:> :positive?]] }.each do |name, (input, want)|
      got = lookup.call(name, input).map(&:first)
      abort [name, input, inject, got, want].inspect unless got == want
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  OptionalInputs.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, &OptionalInputs.method(:check))
  puts "#{count} omitted and supplied arguments, defaults, reassignments, faults and interrupts"
end
