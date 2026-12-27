# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/mri/handlers'

# Read both actual compiler outputs, including their child ISeqs.
class LeanHandlerTest < Minitest::Test
  COPS = %w[Style/SafeNavigation Style/StringConcatenation Style/RaiseArgs].freeze

  def check(left, right, laws = LiveBranches::LAWS)
    Dir.mktmpdir do |dir|
      paths = [left, right].each_with_index.map do |text, i|
        body = Queneau::Lean::Binary.compile(text, 'example.rb', specialized_instruction: false)
        path = File.join(dir, "#{i}.#{body.stamp}")
        File.binwrite(path, block_given? && i == 1 ? yield(body.bytes.dup) : body.bytes)
        path
      end
      out, err, status = Open3.capture3(LiveHandlers::DRIVER, *paths, *laws)
      assert status.success?, err
      JSON.parse(out)
    end
  end

  def test_rubocop_corrections_under_handlers
    inspector = Queneau::Inspector.new(COPS)
    HandlerFixtures::MODES.product([true, false]).each do |mode, saved|
      before = HandlerFixtures.source(mode, saved, false)
      after = COPS.reduce(before) do |source, cop|
        batch = inspector.propose('example.rb', source, cop)
        assert_operator batch.pending, :>, 0
        batch.text
      end
      assert_equal HandlerFixtures.source(mode, saved, true), after
      result = check(before, after)
      assert_equal 'Handlers.binary_sound', result.fetch('conditional')
      assert_equal saved, result.fetch('saved')
      assert result.fetch('requires_non_false')
      assert_equal !saved, result.fetch('requires_nil_poll_agreement')
      assert_equal saved ? [36, 33] : [30, 29], result.fetch('stops')
      assert_equal mode != 'rescue', result.fetch('ensure')
      assert_equal mode != 'ensure', !!result.fetch('rescue')
    end
  end

  def test_bare_rescue_and_constant_lookup_remain_distinct
    bare = [false, true].map { |after| HandlerFixtures.source('bare', true, after) }
    named = bare.map { |src| src.sub(/^rescue$/, 'rescue StandardError') }
    assert_equal '(bare)', check(*bare).fetch('rescue')
    assert_equal 'StandardError', check(*named).fetch('rescue')
    assert_nil check(bare.first, named.last)
    assert_nil check(named.first, bare.last)
  end

  def test_handler_changes_and_unrelated_edits
    old = HandlerFixtures.source('both', true, false)
    corrected = HandlerFixtures.source('both', true, true)
    assert_nil check(old, corrected.sub('rescue ArgumentError', 'rescue Exception'))
    assert_nil check(old, corrected.sub('recover', 'fallback'))
    assert_nil check(old, corrected.sub('cleanup', 'reset'))
    assert_nil check(old, corrected.sub('if v', 'if x'))
    assert_nil check(old, corrected.sub('invalid:', 'bad:'))
    assert_nil check(old, "#{corrected}warn 'extra'\n")
    assert_nil check(old, HandlerFixtures.source('rescue', true, true))
    assert_nil check(old, HandlerFixtures.source('ensure', true, true))
    LiveBranches::LAWS.each { |law| assert_nil check(old, corrected, LiveBranches::LAWS - [law]) }
  end

  def test_unsupported_control_flow_on_both_sides
    pair = [false, true].map { |after| HandlerFixtures.source('both', true, after) }
    [
      ['recover', 'retry'], ['recover', 'return recover'], ['recover', "recover\nrescue TypeError\n  fallback"],
      ['cleanup', 'return cleanup'], ['cleanup', 'cleanup if x'], ['x, arg', 'x, arg = nil']
    ].each do |pattern, replacement|
      assert_nil check(*pair.map { |src| src.sub(pattern, replacement) }), replacement
    end
  end

  def test_every_catch_table_field_matters
    # These compact unsigned fields all fit in one byte. Never load
    # mutated IBF in MRI. Only the Lean reader receives the changed file.
    fields = [3, 3, 0, 33, 34, 0, 0, 7, 33, 34, 0, 0, 4, 5, 0, 34, 39, 1]
    table = fields.map { |v| (2 * v) + 1 }.pack('C*')
    pair = [false, true].map { |after| HandlerFixtures.source('both', true, after) }
    fields.each_index do |i|
      result = check(*pair) do |binary|
        start = binary.index(table)
        refute_nil start
        binary.setbyte(start + i, binary.getbyte(start + i) ^ 2)
        binary
      end
      assert_nil result, "accepted mutation of catch field #{i}"
    end
  end
end
