# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/mri/branch_fixtures'
require_relative '../tool/flow_check/mri/branches'

# The experimental recognizer receives only IBF images and declarations.
class LeanBranchTest < Minitest::Test
  COPS = %w[Style/SafeNavigation Style/StringConcatenation Style/RaiseArgs].freeze

  def check(left, right, laws = LiveBranches::LAWS)
    Dir.mktmpdir do |dir|
      paths = [left, right].each_with_index.map do |text, i|
        body = Queneau::Lean::Binary.compile(text, 'example.rb', specialized_instruction: false)
        path = File.join(dir, "#{i}.#{body.stamp}")
        File.binwrite(path, body.bytes)
        path
      end
      out, err, status = Open3.capture3(LiveBranches::DRIVER, *paths, *laws)
      assert status.success?, err
      JSON.parse(out)
    end
  end

  def test_actual_corrections_and_reported_requirements
    inspector = Queneau::Inspector.new(COPS)
    [true, false].repeated_permutation(2) do |saved, two|
      before = BranchFixtures.source(saved, false, two: two)
      after = COPS.reduce(before) do |source, cop|
        batch = inspector.propose('example.rb', source, cop)
        assert_operator batch.pending, :>, 0
        batch.text
      end
      assert_equal BranchFixtures.source(saved, true, two: two), after
      result = check(before, after)
      assert_equal 'Branches.binary_sound', result.fetch('conditional')
      assert_equal saved, result.fetch('saved')
      assert result.fetch('requires_non_false')
      assert_equal !saved, result.fetch('requires_nil_poll_agreement')
      assert_equal two ? 2 : 1, result.fetch('raise_arms')
    end
  end

  def test_wrong_guards_arms_and_exterior
    old = BranchFixtures.source(true, false)
    new_source = BranchFixtures.source(true, true)
    assert_nil check(old, new_source.sub('if v', 'if x'))
    assert_nil check(old, new_source.sub('if v', 'unless v'))
    assert_nil check(old, new_source.sub('x&.', 'arg&.'))
    assert_nil check(old, new_source.sub('ok?', 'other?'))
    assert_nil check(old, new_source.sub('ok?', 'ok?(1)'))
    assert_nil check(old, new_source.sub('bad:', 'different:'))
    assert_nil check(old, new_source.sub('bad:', 'invalid:'))
    assert_nil check(old, new_source.sub('invalid:', 'bad:'))
    assert_nil check(old, new_source.sub('v =', 'warn; v ='))
    assert_nil check(old, "#{new_source}warn 'extra'\n")
    assert_nil check(old, BranchFixtures.source(false, true))
    assert_nil check(old, old)
    LiveBranches::LAWS.each { |name| assert_nil check(old, new_source, LiveBranches::LAWS - [name]) }
  end

  def test_handler_and_optional_entry_are_outside_this_proof
    old = BranchFixtures.source(false, false)
    new_source = BranchFixtures.source(false, true)
    assert_nil check(old.sub('x, arg', 'x, arg = nil'), new_source.sub('x, arg', 'x, arg = nil'))
    assert_nil check(old.sub(/^end$/, "rescue ArgumentError\n  nil\nend"),
                     new_source.sub(/^end$/, "rescue ArgumentError\n  nil\nend"))
  end
end
