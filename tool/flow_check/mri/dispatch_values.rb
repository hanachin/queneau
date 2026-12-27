# frozen_string_literal: true

# Only these fixed programs are executed. All callers start with the
# same constant. A later argument can rebind it before dispatch.
class DispatchValues
  PATH = '<queneau-vm-test>'
  LAWS = %w[returns:Receiver.make/1/kw/enabled=true/tail:Array
            returns:Receiver.make/1/block/kw/enabled=true/tail:Array identity:Array:to_a].freeze
  FORMS = {
    call: 'Receiver.make(self, enabled: true, tail: touch)',
    with_block: 'Receiver.make(self, enabled: true, tail: touch) { visit }',
    choice: 'Receiver.make(self, enabled: true, tail: flag ? touch : skip)',
    value: 'Receiver.make(self, enabled: (flag ? enabled? : true), tail: touch)',
    condition: 'Receiver.make(self, enabled: (flag ? true : true), tail: touch)',
    owner: '(flag ? Receiver : Receiver).make(self, enabled: true, tail: touch)',
    wrong: 'Receiver.make(self, enabled: (flag ? true : false), tail: touch)',
    alternate: '(flag ? Receiver : Other).make(self, enabled: true, tail: touch)'
  }.freeze
  HELD = %i[value wrong alternate].freeze
  INPUTS = %i[yes no frozen replace argument producer block1 block2 disabled subclass decorated nil].freeze

  # Calls the supplied block twice before returning the array.
  class Primary
    def self.make(sample, enabled:, tail:)
      sample.record(:original)
      sample.record(tail)
      if block_given?
        yield
        yield
      end
      sample.output(enabled)
    end
  end

  # Used as a negative control and as a replacement during argument evaluation.
  class Other
    def self.make(sample, enabled:, tail:)
      sample.record(enabled ? :other : :disabled)
      sample.record(tail)
      sample.output(false)
    end
  end

  class Child < Array; end
  Receiver = Primary

  def self.definition(name, side)
    call = FORMS.fetch(name)
    call += '&.to_a.to_a' if side.zero?
    "class DispatchValues\n  def probe(flag)\n    #{call}\n  end\nend\n"
  end

  def self.restore(klass)
    remove_const(:Receiver)
    const_set(:Receiver, klass)
  end

  def initialize(input)
    @input = input
    @events = []
    @count = 0
  end

  def record(event)
    @events << event
  end

  def touch
    record(:argument)
    raise ArgumentError if @input == :argument

    self.class.restore(Other) if @input == :replace
    :touched
  end

  def skip
    record(:skip)
    :skipped
  end

  def enabled?
    @input != :disabled
  end

  def visit
    @count += 1
    record(@count)
    raise ArgumentError if @input.to_s == "block#{@count}"
  end

  def output(enabled)
    record(:output)
    raise ArgumentError if @input == :producer

    @object = enabled && @input != :nil ? array : nil
  end

  def array
    case @input
    when :subclass then Child.new
    when :frozen then [].freeze
    when :decorated
      events = @events
      row = []
      row.define_singleton_method(:to_a) do
        events << :convert
        self
      end
      row
    else []
    end
  end

  def sample
    result = begin
      probe(@input != :no).equal?(@object) ? :same : :copy
    rescue ArgumentError
      :error
    rescue Interrupt
      :interrupt
    ensure
      record(:ensure)
      self.class.restore(Primary) if @input == :replace
    end
    "#{result} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    FORMS.each_key do |name|
      [0, 1].each do |side|
        RubyVM::InstructionSequence.compile_prism(definition(name, side), PATH, PATH, 1, **options).eval
        INPUTS.each do |input|
          warn "S #{name} #{side} #{input}"
          warn "R #{new(input).sample}"
        end
      end
    end
  end

  def self.check(rows, inject)
    abort 'missing result examples' unless rows.size == FORMS.size * INPUTS.size * 2
    FORMS.keys.product(INPUTS).each do |name, input|
      before, after = [0, 1].map { |side| rows.fetch([name, side, input]) }
      keys = [name, input, inject, before, after]
      if violation?(name, input)
        abort "missing counterexample #{keys.inspect}" if inject.zero? && before == after
      elsif before != after
        abort "unexpected difference #{keys.inspect}"
      end
    end
    check_examples(rows, inject)
  end

  def self.violation?(name, input)
    %i[nil decorated subclass].include?(input) || (name == :value && input == :disabled) ||
      (%i[wrong alternate].include?(name) && input == :no)
  end

  def self.check_examples(rows, inject)
    expected = {
      %i[call replace] => %w[same argument,original,touched,output,ensure],
      %i[call argument] => %w[error argument,ensure],
      %i[call producer] => %w[error argument,original,touched,output,ensure],
      %i[with_block replace] => %w[same argument,original,touched,1,2,output,ensure],
      %i[with_block block1] => %w[error argument,original,touched,1,ensure],
      %i[with_block block2] => %w[error argument,original,touched,1,2,ensure],
      %i[call decorated] => %w[same argument,original,touched,output,convert,convert,ensure]
    }
    expected.each do |(name, input), want|
      actual = rows.fetch([name, 0, input]).last
      abort [name, input, want, actual].inspect unless actual == want
    end
    want = inject == 1 ? 'interrupt' : 'copy'
    abort 'nil result did not expose the guard' unless rows.fetch([:call, 0, :nil]).last.first == want
    return unless inject == 1

    abort 'missing common interrupt' unless rows.fetch([:choice, 1, :no]).last == %w[interrupt ensure]
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  DispatchValues.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, jumps: true, injections: [0, 1, 2],
                                    &DispatchValues.method(:check))
  puts "#{count} receiver and keyword executions including rebindings, two yields, faults and interrupts"
end
