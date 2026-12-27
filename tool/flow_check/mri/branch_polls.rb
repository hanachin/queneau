# frozen_string_literal: true

# A retained producer can fail, cause retry, or run under several
# short circuits. Only a *taken* branch invokes the MRI interrupt check.
class BranchPolls
  PATH = '<queneau-vm-test>'
  FORMS = {
    simple: 'value = item.to_s || fallback',
    chain: 'value = item.to_s || fallback || another',
    prior: 'value = head? || item.to_s || fallback',
    discarded: "item.to_s || fallback\n    value = :done",
    twice: "first = item.to_s || fallback\n    save(first)\n    value = item.to_s || fallback"
  }.freeze
  LAWS = %w[truthy:to_s unobserved-branch-polls].freeze
  INPUTS = %i[ok early error interrupt restart nil false_value second_error second_false].freeze
  class Again < StandardError; end

  def self.definition(kind, side)
    expr = FORMS.fetch(kind)
    expr = expr.gsub(/ \|\| fallback(?: \|\| another)?/, '') if side == 1
    <<~RUBY
      class BranchPolls
        def probe(item = self)
          before? || fallback
          #{expr}
          after? || fallback
          value
        rescue Again
          record(:retry)
          retry
        rescue ArgumentError
          :error
        rescue Interrupt
          :interrupt
        ensure
          record(:ensure)
        end
      end
    RUBY
  end

  def initialize(input)
    @events = []
    @input = input
    @count = 0
  end

  def record(event)
    @events << event
  end

  def before?
    record(:before)
    true
  end

  def after?
    record(:after)
    true
  end

  def head?
    record(:head)
    @input == :early
  end

  def save(value)
    record(value || :absent)
  end

  def fallback
    record(:fallback)
    'fallback'
  end

  def action
    return :restart if @input == :restart && @count == 1
    return :error if @input == :second_error && @count == 2
    return :false_value if @input == :second_false && @count == 2

    @input unless @input == :restart
  end

  def to_s
    @count += 1
    record(@count)
    case action
    when :restart then raise Again
    when :error then raise ArgumentError
    when :interrupt then raise Interrupt
    when :nil then nil
    when :false_value then false
    else 'ok'
    end
  end

  def sample(explicit)
    result = explicit ? probe(self) : probe
    "#{result.inspect} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    FORMS.keys.product([0, 1]).each do |kind, side|
      RubyVM::InstructionSequence.compile_prism(definition(kind, side), PATH, PATH, 1, **options).eval
      [false, true].product(INPUTS).each do |explicit, input|
        warn "S #{kind} #{side + (explicit ? 2 : 0)} #{input}"
        warn "R #{new(input).sample(explicit)}"
      end
    end
  end

  # Compare at corresponding retained PCs, not just equal ordinals.
  # In these fixtures the omitted polls are the only ones on String
  # results. The prefix split uses true and therefore stays visible.
  module Results
    HIDDEN = %w[object objectobject].freeze

    def self.fail_at(keys, observed)
      abort "branch polls #{keys.inspect}: #{observed.inspect}"
    end

    def self.hidden_count(kind, input)
      return 0 if %i[error interrupt].include?(input) || (kind == :prior && input == :early)
      return 2 if kind == :twice && input != :second_error

      1
    end

    def self.valid?(plain, changed, key)
      kind, input = key
      violated = %i[nil false_value].include?(input) || (kind == :twice && input == :second_false)
      if violated
        fail_at(key, plain) unless plain.last.last.include?('fallback') && plain.last != changed.last
        return false
      end

      visible = plain.first - HIDDEN
      expected = Array.new(hidden_count(kind, input), kind == :discarded ? 'object' : 'objectobject')
      fail_at(key, plain) unless plain.first.select { |poll| HIDDEN.include?(poll) } == expected
      fail_at(key, changed) unless changed == [visible, plain.last]
      true
    end

    def self.interrupted(row, probes, index, key)
      trace, result = row
      fail_at(key, result) unless result.first == ':interrupt' && result.last.end_with?('ensure')
      fail_at(key, trace) unless trace == probes.take(index + 1)
      [trace - HIDDEN, result]
    end

    def self.align(series, key)
      kind, input = key
      original = series.map { |rows| rows.fetch([kind, 0, input]) }
      corrected = series.map { |rows| rows.fetch([kind, 1, input]) }
      return unless valid?(original.first, corrected.first, key)

      probes = original.first.first
      fail_at(key, probes) unless probes.size < series.size
      visible = 0
      probes.each_with_index do |poll, index|
        aligned = interrupted(original[index + 1], probes, index, key)
        next if HIDDEN.include?(poll)

        visible += 1
        fail_at(key, aligned) unless corrected[visible] == aligned
      end
    end

    def self.check(series)
      FORMS.keys.product(INPUTS).each do |kind, input|
        align(series, [kind, input])
        series.each do |rows|
          2.times do |side|
            row = rows.fetch([kind, side, input])
            fail_at([kind, side, input], row) unless row == rows.fetch([kind, 2 + side, input])
          end
        end
      end
      before = series[2].fetch([:simple, 0, :ok])
      after = series[2].fetch([:simple, 1, :ok])
      fail_at(:before, before) unless before.last == [':interrupt', 'before,1,ensure']
      fail_at(:after, after) unless after.last == [':interrupt', 'before,1,after,ensure']
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  BranchPolls.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = [false, true].sum do |spec|
    series = (0..5).map do |n|
      BranchSamples.collect(ARGV.fetch(0), __FILE__, n, specialized: spec, jumps: true)
    end
    BranchPolls::Results.check(series)
    series.sum(&:size)
  end
  puts "#{count} conditional polls before and after a retained call, including interruptions and retry"
end
