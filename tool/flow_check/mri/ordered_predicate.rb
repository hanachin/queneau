# frozen_string_literal: true

require_relative 'order_fixture'

# Check the saved literal, the producer and the continuation on each visit.
class OrderedPredicate
  POINTS = %w[normal branch jump method-leave caller-leave method-pop rescue-miss rescue-pop ensure-pop].freeze
  FIRST = [1, :length, :hit, :exit].freeze
  SECOND = [*FIRST, 2, :length, :exit].freeze

  def self.collect(ruby, point, specialized)
    inject = %w[branch jump].include?(point) ? 1 : 0
    env = BranchSamples.environment(inject, jumps: point != 'branch', specialized: specialized,
                                            handler_jumps: true, nested: true)
    outer = point == 'caller-leave'
    env['QUENEAU_TEST_UNWIND'] = outer ? 'method-leave' : point
    env['QUENEAU_TEST_SECOND'] = outer ? '1' : nil
    Dir.mktmpdir do |dir|
      files, trace, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--samples', dir)
      abort trace unless status.success?

      verify(files.lines(chomp: true), trace) if point == 'normal' && !specialized
      ComposedCalls.observations(trace)
    end
  end

  # Compare the actual sender PCs against the proof. The literal is
  # private below both sends on the left. The next branch must see only
  # the Boolean, including the second, different result.
  def self.verify(files, trace)
    proof = NumberInputs.inspect_pair(files, LAWS, mode: 4096)
    sites = proof.fetch('sites')
    abort proof.inspect unless proof['changed'] == 1 && sites.one? && sites.first.fetch('requires') == LAWS

    pair = sites.first.fetch('order_test')
    abort pair.inspect unless pair.values_at('comparison', 'intermediate', 'predicate') == %w[< > positive?]

    pair.fetch('producer_pc').each_with_index do |pc, side|
      rows = trace.split("S #{side} normal\n").fetch(1).split(/^R /).first.lines(chomp: true)
      verify_inputs(rows, pc, side.zero? ? ' 0' : '')
    end
  end

  def self.verify_inputs(rows, offset, tail)
    abort 'wrong receiver' unless rows.count("I #{offset} send object#{tail}") == 2

    sends = rows.grep(/\AI #{offset + 3} send /)
    expected = [1, 0].map { |n| "I #{offset + 3} send #{n}#{tail}" }
    abort 'wrong comparison inputs' unless sends == expected
    abort 'wrong branch input' unless rows.grep(/ branchunless /).map { |r| r.split.drop(3) } == [%w[t], %w[f]]
  end

  def self.normal(rows)
    success = [%i[hit miss], [*FIRST, 2, :length, :miss, :exit, :ensure]]
    expected = { normal: success, negative: success,
                 retry: [%i[hit miss], [*SECOND, :retry, 3, :length, :hit, :exit, 4, :length, :miss, :exit, :ensure]],
                 receiver: ['ArgumentError', [*FIRST, 2, :exit, :ensure]],
                 failure: ['ArgumentError', [*SECOND, :ensure]],
                 interrupt: ['Interrupt', [*SECOND, :ensure]] }
    expected.each do |kind, result|
      abort "wrong #{kind}" unless rows.fetch([0, kind]).last == "R #{result.inspect}"
    end
    # Here the caller's declared integer return is false on the second visit.
    %w[ArgumentError NoMethodError].each_with_index do |error, side|
      abort 'missed nil' unless rows.fetch([side, :absent]).last == "R #{[error, [*SECOND, :ensure]].inspect}"
    end
    other = [%i[hit hit], [*FIRST, 2, :length, :hit, :exit, :ensure]]
    abort 'missed coerce' unless rows.fetch([0, :alternative]).last == "R #{other.inspect}"
    abort 'missed positive?' unless rows.fetch([1, :alternative]).last == "R #{success.inspect}"
  end

  def self.interrupted(rows, point)
    kind, effects = case point
                    when 'method-leave' then [:normal, [1, :length, :exit]]
                    when 'caller-leave', 'jump' then [:normal, FIRST]
                    when 'branch' then [:normal, SECOND]
                    when 'rescue-pop' then [:retry, [*SECOND, :retry]]
                    else [:failure, SECOND]
                    end
    want = ['Interrupt', [*effects, :ensure]]
    abort "missed interrupt at #{point}" unless rows.fetch([0, kind]).last == "R #{want.inspect}"
  end

  def self.check(ruby)
    POINTS.product([false, true]).sum do |point, specialized|
      rows = collect(ruby, point, specialized)
      CASES.each do |kind|
        l, r = [0, 1].map { |side| rows.fetch([side, kind]) }
        abort "#{kind} at #{point}: #{l.inspect} #{r.inspect}" unless l == r && l.last.start_with?('R ')
      end
      point == 'normal' ? normal(rows) : interrupted(rows, point)
      CASES.length
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV.first == '--samples'
  OrderedPredicate.samples(ARGV.fetch(1))
elsif $PROGRAM_NAME == __FILE__
  require_relative 'number_inputs'
  require_relative 'branch_samples'
  require_relative 'composed_calls'
  puts "#{OrderedPredicate.check(ARGV.fetch(0))} paired runs with exchanged predicates, retries and polls"
end
