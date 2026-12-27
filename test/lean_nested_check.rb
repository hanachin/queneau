# frozen_string_literal: true

require_relative 'test_helper'
require_relative 'lean_pair'
require_relative '../tool/flow_check/mri/nested'

# Compile RuboCop's complete output rather than patching individual
# instructions. Exercise both frame targets and the surrounding code.
class LeanNestedTest < Minitest::Test
  include LeanPair

  LAWS = LiveNested::LAWS
  DRIVER = LiveNested::DRIVER
  COPS = %w[Style/SafeNavigation Style/StringConcatenation Style/RaiseArgs].freeze

  def pair(action = 'return', depth = 2)
    [false, true].map { |after| NestedFixtures.source(action, depth, true, after) }
  end

  def test_three_real_edits_under_nested_handlers
    inspector = Queneau::Inspector.new(COPS)
    NestedFixtures::MODES.product([true, false]).each do |(action, depth, ensure_action), saved|
      before = NestedFixtures.source(action, depth, saved, false, ensure_action)
      after = COPS.reduce(before) do |source, cop|
        batch = inspector.propose('example.rb', source, cop)
        assert_operator batch.pending, :>, 0
        batch.text
      end
      assert_equal NestedFixtures.source(action, depth, saved, true, ensure_action), after
      result = check(before, after)
      assert_equal 'Nested.binary_sound', result.fetch('conditional')
      assert_equal [action] + (['value'] * (depth - 1)), result.fetch('actions')
      assert_equal [ensure_action] + (['value'] * (depth - 1)), result.fetch('cleanup_actions')
      base = ensure_action == 'value' ? 0 : 1
      assert_equal (saved ? [36, 33] : [30, 29]).map { |pc| pc + base }, result.fetch('stops')
      assert result.fetch('requires_non_false')
      assert_equal !saved, result.fetch('requires_nil_poll_agreement')
      assert_equal 'visit', result.fetch('requires_live_single_yield')
    end
  end

  def test_exit_kinds_are_never_interchangeable
    NestedFixtures::ACTIONS.permutation(2) do |from, to|
      assert_nil check(pair(from).first, pair(to).last), "#{from} -> #{to}"
    end
    # The outer rescue may also transfer to a target.
    both = pair('break', 3).map { |src| src.sub('fallback', 'next fallback') }
    assert_equal %w[break next value], check(*both).fetch('actions')
  end

  def test_ensure_must_keep_the_same_target
    before, after = pair('break')
    NestedFixtures::ACTIONS.permutation(2) do |from, to|
      left = from == 'value' ? before : before.sub('cleanup', "#{from} cleanup")
      right = to == 'value' ? after : after.sub('cleanup', "#{to} cleanup")
      assert_nil check(left, right), "ensure #{from} -> #{to}"
    end
    both = [before, after].map { |src| src.sub('cleanup', 'next cleanup').sub('finalize', 'return finalize') }
    assert_equal %w[next return], check(*both).fetch('cleanup_actions')
  end

  def test_changes_in_the_surrounding_context
    before, after = pair
    [
      ['cleanup', 'reset'], ['finalize', 'reset'], ['fallback', 'recover'], ['visit', 'once'],
      ['finish(result)', 'finish(nil)'], ['rescue Exception', 'rescue StandardError'],
      ['if v', 'if x'], ['x&.', 'arg&.'], ['invalid:', 'bad:']
    ].each do |pattern, replacement|
      assert_nil check(before, after.sub(pattern, replacement)), pattern
    end
    assert_nil check(before, pair('return', 3).last)
    LAWS.each { |law| assert_nil check(before, after, LAWS - [law]) }
  end

  def test_yield_assumption_is_scoped_to_the_call
    renamed = pair.map { |src| src.sub('visit do', 'once do') }
    assert_nil check(*renamed)
    result = check(*renamed, LiveBranches::LAWS + %w[single-yield:once])
    assert_equal 'once', result.fetch('requires_live_single_yield')
  end

  def test_unsupported_targets_on_both_sides
    [
      ['return recover', 'retry'], ['return recover', 'redo'], ['cleanup', 'return cleanup if ok?'],
      ['visit do', 'lambda do'], ['visit do', 'visit(1) do'], ['finish(result)', 'result']
    ].each do |pattern, replacement|
      assert_nil check(*pair.map { |src| src.sub(pattern, replacement) }), replacement
    end
  end

  def test_table_ranges_continuations_tags_and_stack_heights
    fields = [4, 3, 0, 33, 34, 0, 0, 7, 33, 34, 0, 0, 5, 5, 0, 34, 39, 1,
              6, 3, 0, 39, 40, 0, 0, 7, 39, 40, 0, 0, 7, 5, 0, 40, 45, 1,
              0, 11, 0, 45, 0, 0, 0, 13, 0, 45, 45, 0]
    [fields, [3, 9, 0, 4, 4, 0]].each do |rows|
      table = rows.map { |v| (2 * v) + 1 }.pack('C*')
      rows.each_index do |i|
        result = check(*pair) do |binary|
          start = binary.index(table)
          refute_nil start
          assert_nil binary.index(table, start + 1)
          binary.setbyte(start + i, binary.getbyte(start + i) ^ 2)
          binary
        end
        assert_nil result, "accepted mutation at offset #{i} of #{rows.length}"
      end
    end
  end
end
