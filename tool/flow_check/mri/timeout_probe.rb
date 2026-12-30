# frozen_string_literal: true

require 'digest/sha2'
require_relative 'timeout_runs'
require_relative 'timeout_pairs'
require_relative 'guarded_numbers'
require_relative 'number_inputs'

# Match the local operand and Boolean on each side to the actual IBF.
# Also run the specialized opcodes as a separate execution control.
class TimeoutProbe
  TERMS = %w[numeric-predicates integer-order:sec].freeze
  POINTS = %w[normal first comparison jump block-leave method-leave block-pop method-pop].freeze
  EVENTS = 'start yield ensure finish'
  RESULTS = { negative: 'ArgumentError', nil: '42 yield ensure', zero: '42 yield ensure',
              positive: "42 #{EVENTS}", failure: "IOError #{EVENTS}", interrupt: "Interrupt #{EVENTS}",
              early: 'IOError', early_interrupt: 'Interrupt', replace: 'ArgumentError write' }.freeze

  def initialize(ruby, dir)
    @ruby = File.realpath(ruby)
    @dir = dir
    @source = File.binread(File.join(File.dirname(@ruby), 'lib/timeout.rb'))
    abort 'unexpected timeout.rb' unless Digest::SHA256.hexdigest(@source) == TimeoutRuns::SOURCE
  end

  def run
    POINTS.product([false, true]).sum do |point, specialized|
      @point = point
      @specialized = specialized
      images, traces = [0, 1].map { |side| execute(side) }.transpose
      verify(images, traces) if point == 'normal' && !specialized
      observe(traces)
      traces.sum(&:size)
    end
  end

  private

  def execute(side)
    inject = { 'first' => 1, 'comparison' => 2, 'jump' => 3 }.fetch(@point, 0)
    env = BranchSamples.environment(inject, jumps: true, specialized: @specialized, nested: true)
    env['QUENEAU_TEST_UNWIND'] = @point
    runner = File.join(__dir__, 'timeout_runs.rb')
    files, trace, status = Open3.capture3(env, @ruby, '--disable-gems', runner, '--samples', @dir, side.to_s,
                                          stdin_data: @source)
    abort trace unless status.success?

    chunks = trace.split(/^S #{side} /).drop(1)
    abort 'different trial count' unless chunks.size == TimeoutRuns::INPUTS.size

    rows = chunks.to_h do |chunk|
      key, *records = chunk.lines(chomp: true)
      [key.to_sym, records]
    end
    abort trace unless rows.keys == TimeoutRuns::INPUTS

    [files.chomp, rows]
  end

  def verify(images, traces)
    %w[Collected OrderedVisits].each { |unit| GuardedNumbers.check_module(@dir, unit) }
    out = GuardedNumbers.lean(@dir, '--run', 'experiments/OrderedVisitTests.lean',
                              'timeout', *images, *TimeoutPairs.images(@dir))
    abort out unless out.lines.last == "checked local order on visits\n"

    site = local_order(images)
    order = site.fetch('order_test')
    names = order.fetch_values('comparison', 'intermediate', 'predicate', 'literal')
    abort order.inspect unless names == ['>', '<', 'negative?', 0]

    pcs = order.fetch('producer_pc')
    abort pcs.inspect unless pcs == [27, 26]

    pcs.each_with_index do |pc, side|
      verify_side(traces.fetch(side), pc, site.fetch(side.zero? ? 'before' : 'after'), side)
    end
  end

  def local_order(images)
    proof = NumberInputs.inspect_pair(images, TERMS)
    sites = proof.fetch('sites')
    abort proof.inspect unless proof['changed'] == 1 && sites.one?

    site = sites.first
    abort site.inspect unless site.fetch('requires') == TERMS && site.fetch_values('record', 'subject') == [7, 'sec']

    source = site.fetch('numeric_source')
    identity = source.fetch_values('slot', 'argument', 'via', 'pc', 'reversed')
    abort source.inspect unless identity == [6, 0, 'formal', 26, true]

    site
  end

  def verify_side(rows, position, interval, side)
    start, stop = interval
    suffix = side.zero? ? ' 0' : ''
    abort 'wrong zero position' unless position == start + (side.zero? ? 1 : 0) && stop == position + 5
    abort 'missed write' unless rows[:invalidate].include?("I #{position + 2} send n#{suffix}")

    load = "I #{position} getlocal_WC_0#{suffix}"
    %i[nil zero early early_interrupt].each do |key|
      abort "unexpected read for #{key}" if rows.fetch(key).include?(load)
    end
    verify_operands(rows, load, interval, suffix)
  end

  def verify_operands(rows, load, interval, suffix)
    start, stop = interval
    { negative: -7, positive: 12, failure: 12, interrupt: 12, replace: -7 }.each do |key, value|
      sequence = [load, "I #{stop - 3} send #{value}#{suffix}",
                  "I #{stop} branchunless #{value.negative? ? 't' : 'f'}"]
      sequence.unshift("I #{start} putobject_INT2FIX_0_") unless suffix.empty?
      abort "wrong operand for #{key}" unless rows.fetch(key).each_cons(sequence.size).one?(sequence)
    end
  end

  def observe(traces)
    RESULTS.each do |key, expected|
      left, right = traces.map { |rows| rows.fetch(key).reject { |row| row.start_with?('I ') } }
      abort "#{key} at #{@point}: #{left} #{right}" unless left == right && left.last.start_with?('R ')
      abort "wrong #{key}" if @point == 'normal' && left.last != "R #{expected}"
    end
    if @point == 'normal'
      controls(*traces)
    else
      checkpoint(traces.first)
    end
  end

  def controls(left, right)
    written = [left, right].map { |rows| rows.fetch(:invalidate).last }
    abort 'missed nil write' unless written == ['R ArgumentError write', 'R NoMethodError(negative?) write']
    %i[coerce complex].zip(%w[ArgumentError NoMethodError(>)]).each do |key, error|
      abort "missed #{key}" unless left[key].last == "R #{error}" && right[key].last == 'R NoMethodError(negative?)'
    end
  end

  def checkpoint(rows)
    if %w[first comparison jump].include?(@point)
      records = rows.fetch(:positive)
      abort "missed #{@point}" unless records.last == 'R Interrupt' && records.count('B') == POINTS.index(@point)
    else
      key = @point.end_with?('pop') ? :failure : :positive
      abort "missed #{@point}" unless rows[key].include?("K #{@point}") && rows[key].last == "R Interrupt #{EVENTS}"
    end
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.mktmpdir do |dir|
    puts "#{TimeoutProbe.new(ARGV.fetch(0), dir).run} Timeout runs with local comparisons and interrupt checks"
  end
end
