# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/replay'

class ReplayTest < RepoTest
  def test_both_modes_start_from_the_same_unmodified_input
    project({ 'a.rb' => "original\n" }) do
      audit = CopAudit::Replay.new('a.rb')
      source = "if a and b\n  p 1\nend\n"
      row = { cop: 'Style/AndOr', safe: true, versions: [source, 'wrong'] }
      unsafe = audit.replay(row)
      assert_equal 'unchanged', unsafe[:safe_mode]
      assert_equal 'prism_ast', unsafe[:all_mode]
      refute unsafe[:same_output]
      assert_nil audit.replay(row.merge(safe: false, versions: [source, 'another correction']))
      assert_equal 'unchanged', audit.replay(row.merge(cop: 'Style/RedundantReturn'))[:all_mode]

      safe = audit.replay(cop: 'Style/RedundantReturn', versions: ["def f\n  return 42\nend\n"])
      assert_equal 'prism_flow', safe[:safe_mode]
      assert_equal 'prism_flow', safe[:all_mode]
      assert safe[:same_output]
      assert_equal "original\n", File.read('a.rb')
      assert_equal source, row[:versions].first
    end
  end

  def test_input_errors_are_separate_from_held_corrections
    project({ 'a.rb' => "p 1\n" }) do
      audit = CopAudit::Replay.new('absent.rb')
      unsupported = audit.replay(cop: 'Style/AndOr', versions_b64: ['/w=='])
      assert_match(/UTF-8/, unsupported[:unsupported])
      refute unsupported.key?(:all_mode)
      held = audit.replay(cop: 'Style/RedundantReturn', versions: ["def f(x)\n  return *x\nend\n"])
      assert_equal 'ISeq', held[:safe_mode]
      assert held[:same_output]
      refute_path_exists 'absent.rb'
    end
  end
end
