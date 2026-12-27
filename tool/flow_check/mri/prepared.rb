# frozen_string_literal: true

# Check actual dispatch after evaluating the argument. A local may be
# rebound, the receiver itself changed, or one implementation replaced.
class PreparedReceiver
  PATH = '<queneau-vm-test>'
  EXPRESSIONS = {
    hash: ['source.has_key?(lookup(binding, true).first)', 'source.key?(lookup(binding, true).first)'],
    dynamic: ['source[lookup(binding, true).first..-1]', 'source[lookup(binding, true).first..]'],
    literal: ['obtain[1..-1]', 'obtain[1..]']
  }.freeze

  def self.inputs(kind)
    common = %i[normal missing error interrupt downstream override]
    kind == :literal ? common : common + %i[rebind clear]
  end

  def self.definition(kind, side)
    <<~RUBY
      class PreparedReceiver
        def probe(source)
          if #{EXPRESSIONS.fetch(kind).fetch(side)}
            mark(:hit)
          else
            mark(:miss)
          end
        rescue ArgumentError
          :failed
        rescue Interrupt
          :interrupt
        ensure
          @events << :ensure
        end
      end
    RUBY
  end

  def mark(result)
    @events << result
    raise ArgumentError if @input == :downstream

    result
  end

  def prepare
    @events << :prepare
    raise ArgumentError if @input == :error
    raise Interrupt if @input == :interrupt

    @source.clear if %i[clear missing].include?(@input)
    return unless @input == :override

    if @kind == :hash
      @source.define_singleton_method(:key?) { |_key| false }
    else
      @source.define_singleton_method(:[], &:end)
    end
  end

  def lookup(frame, included)
    prepare
    frame.local_variable_set(:source, nil) if @input == :rebind
    [included ? 1 : 0]
  end

  def obtain
    prepare
    @source
  end

  def sample(kind, input)
    @kind = kind
    @input = input
    @source = kind == :hash ? { 1 => :ok } : %i[first last]
    @events = []
    "#{probe(@source)} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    EXPRESSIONS.each_key do |kind|
      2.times do |side|
        RubyVM::InstructionSequence.compile_prism(definition(kind, side), PATH, PATH, 1, **options).eval
        inputs(kind).each do |input|
          warn "S #{kind} #{side} #{input}"
          warn "R #{new.sample(kind, input)}"
        end
      end
    end
  end

  def self.expected(kind, input, side, inject)
    case input
    when :error then return [[], %w[failed prepare,ensure]]
    when :interrupt then return [[], %w[interrupt prepare,ensure]]
    when :downstream then return [[], %w[failed prepare,hit,ensure]]
    end
    miss = %i[missing clear].include?(input) || (input == :override && side == 1)
    return [[], %w[hit prepare,hit,ensure]] unless miss

    poll = kind == :hash ? 'f' : 'n'
    [[poll], inject == 1 ? %w[interrupt prepare,ensure] : %w[miss prepare,miss,ensure]]
  end

  def self.check(rows, inject)
    EXPRESSIONS.each_key do |kind|
      inputs(kind).product([0, 1]).each do |input, side|
        actual = rows.fetch([kind, side, input])
        want = expected(kind, input, side, inject)
        abort "receiver #{[kind, input, side, inject, want, actual].inspect}" unless actual == want
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  PreparedReceiver.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, &PreparedReceiver.method(:check))
  puts "#{count} receiver executions checked, including rebinding, mutation, dispatch changes and branch polls"
end
