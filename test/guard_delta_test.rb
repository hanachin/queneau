# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/guard_delta'

class GuardDeltaTest < Minitest::Test
  Delta = CopAudit::GuardDelta
  Cases = CopAudit::GuardCases

  def test_refuse_unpaired_observations_and_stale_results
    control = { source: Cases.source(434, :condition), use: 'condition', index: 434, all: true,
                profiles: { itself: {}, first_nil: {}, always_nil: {} }, differences: 0,
                matched_by: nil, with_preserved_stack: 'prism_guards' }
    now = control.merge(matched_by: 'prism_guards')
    extra = now.merge(profiles: { second_nil: {} })
    Delta.validate(434, control, now, extra)
    assert_raises(RuntimeError) { Delta.validate(434, control, now, extra.merge(matched_by: nil)) }
    assert_raises(RuntimeError) { Delta.validate(434, control, now.merge(differences: 1), extra) }
    assert_raises(RuntimeError) { Delta.validate(146, control, now, extra) }
    assert_raises(RuntimeError) { Delta.contrast({}, 434) }
    assert_nil Delta.contrast({ 434 => { contrast: nil } }, 434)
    assert_equal %w[stack plain none], Delta.transition(434, control, now, extra, nil)
  end

  def test_keep_the_first_difference_and_reject_a_match_on_any_witness
    held = { matched_by: nil, with_preserved_stack: nil, differences: 0 }
    stack = held.merge(with_preserved_stack: 'prism_guards')
    plain = stack.merge(matched_by: 'prism_guards')
    changed = held.merge(differences: 1)
    write = { slot: 'y', poll: 1 }
    assert_equal %w[held held baseline], Delta.transition(146, changed, held, changed, write)
    assert_equal %w[held held second_nil], Delta.transition(1010, held, held, changed, write)
    assert_equal %w[held held resumption], Delta.transition(413, held, held, held, write)
    [plain, stack].each do |row|
      assert_raises(RuntimeError) { Delta.transition(146, changed, row, held, nil) }
      assert_raises(RuntimeError) { Delta.transition(1010, held, row, changed, nil) }
      assert_raises(RuntimeError) { Delta.transition(413, held, row, held, write) }
    end
  end
end
