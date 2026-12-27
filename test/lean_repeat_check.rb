# frozen_string_literal: true

require_relative 'test_helper'
require_relative 'lean_pair'
require_relative '../tool/flow_check/mri/repeats'

# Decode whole RuboCop edits, including the caller and both rescue ISeqs.
class LeanRepeatTest < RepoTest
  include LeanPair

  LAWS = LiveRepeats::LAWS
  DRIVER = LiveRepeats::DRIVER
  COPS = %w[Style/SafeNavigation Style/StringConcatenation Style/RaiseArgs].freeze
  ACTIONS = { 'thenretry' => 'retry-after-call', 'thenredo' => 'redo-after-call',
              'ifretry' => 'retry-if', 'ifredo' => 'redo-if', 'cancel' => 'redo-if',
              'headerretry' => 'retry-if', 'headerredo' => 'redo-if',
              'outerretry' => 'redo-if', 'outerredo' => 'retry-if' }.freeze

  def pair(mode = 'ifretry', saved: true)
    [false, true].map { |after| RepeatFixtures.source(mode, saved, after) }
  end

  def test_real_edits_across_restarts
    inspector = Queneau::Inspector.new(COPS)
    RepeatFixtures::MODES.each_key do |mode|
      [true, false].each do |saved|
        before, expected = pair(mode, saved: saved)
        after = COPS.reduce(before) do |src, cop|
          batch = inspector.propose('example.rb', src, cop)
          assert_operator batch.pending, :>, 0
          batch.text
        end
        assert_equal expected, after
        result = check(before, after)
        assert_equal 'Repeat.binary_sound', result.fetch('conditional')
        outer = { 'outerretry' => 'retry-if', 'outerredo' => 'redo-if' }.fetch(mode, 'value')
        assert_equal [ACTIONS.fetch(mode, mode), outer], result.fetch('actions')
        assert_equal [mode == 'cancel' ? 'break' : 'value', 'value'], result.fetch('cleanup_actions')
        assert_equal 'visit', result.fetch('requires_sync_yield')
        base = mode == 'cancel' ? 1 : 0
        assert_equal mode.start_with?('header') ? [1, 9] : [base, base], result.values_at('redo_pc', 'retry_pc')
        assert result.fetch('requires_each_entry')
        assert result.fetch('requires_non_false')
        assert_equal !saved, result.fetch('requires_nil_poll_agreement')
      end
    end
  end

  def test_restarts_have_distinct_targets_and_effects
    %w[retry redo thenretry thenredo ifretry ifredo outerretry outerredo].permutation(2) do |from, to|
      assert_nil check(pair(from).first, pair(to).last), "#{from} -> #{to}"
    end
    before, after = pair
    { 'recover' => 'recover_again', 'cleanup' => 'prepare', 'retry if' => 'retry unless',
      'fallback' => 'retry if fallback', 'finish(result)' => 'finish(nil)' }.each do |from, to|
      assert_nil check(before, after.sub(from, to)), to
    end
  end

  def test_call_contract_and_body_obligations
    LAWS.each { |name| assert_nil check(*pair, LAWS - [name]) }
    assert_nil check(*pair, LiveNested::LAWS)
    renamed = pair.map { |source| source.sub('visit do', 'each_item do') }
    assert_nil check(*renamed)
    result = check(*renamed, LiveBranches::LAWS + %w[sync-yield:each_item yield-truthy:each_item:x])
    assert_equal 'each_item', result.fetch('requires_sync_yield')
  end

  def test_contract_binds_the_method_and_the_actual_block_parameter
    weaker = LiveBranches::LAWS + %w[sync-yield:visit yield-non-false:visit:x]
    assert_equal 'yield-non-false:visit:x', check(*pair, weaker).fetch('requires_input')
    assert_equal 'yield-truthy:visit:x', check(*pair(saved: false)).fetch('requires_input')
    assert_nil check(*pair(saved: false), weaker)
    %w[non-false:x truthy:x yield-truthy:visit:v yield-truthy:visit:arg yield-truthy:other:x].each do |arg|
      assert_nil check(*pair, LiveBranches::LAWS + ['sync-yield:visit', arg])
    end
    renamed = pair.map { |src| src.gsub(/\bx\b/, 'item') }
    assert_nil check(*renamed)
    assert check(*renamed, LiveBranches::LAWS + %w[sync-yield:visit yield-non-false:visit:item])
  end

  def test_packaged_checker_handles_only_the_edits_that_were_authorized
    inspector = Queneau::Inspector.new(COPS)
    versions = (0..7).map do |bits|
      COPS.each_with_index.reduce(pair('outerredo').first) do |src, (cop, i)|
        bits[i] == 1 ? inspector.propose('example.rb', src, cop).text : src
      end
    end
    # bit 0 changes the guard, bit 1 the message, bit 2 the factory.
    [[[], 0], [%w[string-concatenation], 0], [%w[string-concatenation string:arg], 2],
     [%w[exception-construction], 4], [LiveBranches::LAWS, 6]].each do |args, mask|
      laws = %w[sync-yield:visit yield-non-false:visit:x] + args
      Queneau::VerificationPool.open(1, assume: laws) do |pool|
        pool.map([0, 2, 4, 6]) do |first, worker|
          verifier = worker.verifier(versions[first], 'example.rb')
          [1, 3, 5, 7].each do |last|
            got = verifier.compare(versions[last])
            if last.allbits?(first) && (first | mask | 1).allbits?(last)
              assert_equal 'prism_sync_yield', got.matched_by
            else
              assert got.reason, "#{first} to #{last} with #{args}"
            end
          end
          assert verifier.compare(versions.last.sub('cleanup', 'other')).reason
        end
      end
    end
  end

  def test_cli_preserves_the_input_contract_when_rechecking_a_commit
    before, = pair('headerretry')
    call = '--assume=sync-yield:visit'
    value = '--assume=yield-non-false:visit:x'
    only = %w[--only Style/SafeNavigation -j1]
    project({ 'example.rb' => before }) do
      assert_equal 0, cli(call, *only, '--preview').last[:changed]
      assert_equal 0, cli(call, '--assume=truthy:x', *only, '--preview').last[:changed]
      assert_equal 1, cli(value, call, *only, '--commit').last[:commits]
      assert_equal before.sub('x && x.', 'x&.'), File.read('example.rb')
      assert_includes git('log', '-1', '--format=%B'), 'Assumptions: yield-non-false:visit:x,sync-yield:visit'
      assert_includes cli(call, '--verify', 'HEAD~1..HEAD', exit_code: 2), 'verification failed'
      verified = cli('--lean', call, value, '--verify', 'HEAD~1..HEAD')
      assert_equal 'prism_sync_yield', verified.first[:matched_by][:'example.rb']
    end
  end

  def test_cli_requires_truthy_for_direct_condition_and_rechecks_the_whole_edit
    before, after = pair('headerredo', saved: false)
    call = '--assume=sync-yield:visit'
    value = '--assume=yield-truthy:visit:x'
    text = '--assume=string-concatenation,string:arg'
    factory = '--assume=exception-construction'
    flags = [call, value, text, factory]
    project({ 'example.rb' => before }) do
      result = cli(call, '--assume=yield-non-false:visit:x', '--only', COPS.first, '--preview', '-j1')
      assert_equal 0, result.last[:changed]
      assert_equal 1, cli('--lean', *flags, '--only', COPS.join(','), '--commit=all', '-j2').last[:commits]
      assert_equal after, File.read('example.rb')
      verify = %w[--verify=all HEAD~1..HEAD]
      assert_equal 'prism_sync_yield', cli(*flags, *verify).first[:matched_by][:'example.rb']
      [value, text, factory].each do |missing|
        assert_includes cli(*(flags - [missing]), *verify, exit_code: 2), 'verification failed'
      end
    end
  end

  def test_guard_must_keep_its_method_and_branches
    before, after = pair('headerretry')
    assert_nil check(before, after.sub('repeat?', 'another?'))
    assert_nil check(before, pair('ifretry').last)
    assert_nil check(*pair('headerretry').map { |src| src.sub('redo if', 'redo unless') })
  end

  def test_unmodeled_edges_are_rejected
    { 'retry if recover' => 'retry if recover && ok?', 'cleanup' => 'redo if cleanup',
      'visit do' => 'visit(1) do', 'visit do |x, arg|' => 'visit do |x, arg = nil|' }.each do |from, to|
      assert_nil check(*pair.map { |source| source.sub(from, to) }), to
    end
  end

  def test_redirecting_retry_to_redo_or_the_reverse_fails
    rows = [4, 3, 9, 42, 43, 0, 0, 7, 42, 43, 9, 0, 5, 5, 9, 43, 48, 1,
            6, 3, 9, 48, 49, 0, 0, 7, 48, 49, 9, 0, 7, 5, 9, 49, 54, 1,
            0, 11, 1, 54, 1, 0, 0, 13, 1, 54, 54, 0]
    { 10 => 1, 28 => 1, 40 => 9 }.each do |index, destination|
      result = check(*pair('headerretry')) do |binary|
        table = rows.map { |v| (2 * v) + 1 }.pack('C*')
        start = binary.index(table)
        refute_nil start
        binary.setbyte(start + index, (2 * destination) + 1)
        binary
      end
      assert_nil result
    end
  end

  def test_mutated_restart_ranges_targets_and_stack_heights
    fields = [4, 3, 0, 33, 34, 0, 0, 7, 33, 34, 0, 0, 5, 5, 0, 34, 39, 1,
              6, 3, 0, 39, 40, 0, 0, 7, 39, 40, 0, 0, 7, 5, 0, 40, 45, 1,
              0, 11, 0, 45, 0, 0, 0, 13, 0, 45, 45, 0]
    table = fields.map { |v| (2 * v) + 1 }.pack('C*')
    [6, 24, 36].each do |row|
      6.times do |i|
        result = check(*pair('outerretry')) do |binary|
          start = binary.index(table)
          refute_nil start
          refute binary.index(table, start + 1)
          pos = start + row + i
          binary.setbyte(pos, binary.getbyte(pos) ^ 2)
          binary
        end
        assert_nil result, "accepted mutation at #{row + i}"
      end
    end
  end
end
