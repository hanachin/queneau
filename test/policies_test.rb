# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/policies'

class PoliciesTest < Minitest::Test
  def test_counts_gains_and_losses_even_when_totals_match
    pair = CopAudit::SourceBenchmark::Pair
    inputs = [
      pair.new('a.rb', 'def f(x) = x', 'def f(y) = y', true),
      pair.new('b.rb', 'def g; return 1; end', 'def g; 1; end', false),
      pair.new('c.rb', 'def (', 'p 1', true)
    ]
    results = CopAudit::Policies.new(inputs).run.to_h { |row| [row.fetch(:policy), row] }
    keys = %i[total accepted safe unsafe added removed]
    assert_equal [3, 1, 1, 0, 0, 0], results.fetch(:default).values_at(*keys)
    assert_equal [3, 1, 0, 1, 1, 1], results.fetch(:names_lines_flow).values_at(*keys)
    assert_equal [3, 2, 1, 1, 1, 0], results.fetch(:flow_added).values_at(*keys)
  end

  def test_flow_does_not_admit_additional_observed_differences
    examples = fixture_matches('core')
    expected = %w[blockproc coverage error_pos line operator_binding operator_eval prism
                  rdoc rescue_names trace unused_eval]
    assert_equal expected, examples.fetch(:default)
    assert_equal examples.fetch(:default), examples.fetch(:flow_added)
    assert_equal %w[coverage error_pos prism rdoc trace], examples.fetch(:names_lines_flow)
    assert_equal %w[prism], examples.fetch(:all_checks)
    assert_equal %w[parens self], examples.fetch(:ignore_vcall) - examples.fetch(:default)
  end

  def test_extension_examples_still_require_evidence_for_changes_in_calls
    fixture_matches('extensions').each do |name, ids|
      assert_equal ['space_spec'], ids, name
    end
  end

  private

  def fixture_matches(name)
    path = File.join(__dir__, 'fixtures', 'autocorrection', "#{name}.jsonl")
    ids = File.foreach(path).map { |line| JSON.parse(line).fetch('id') }
    pairs = CopAudit::SourceBenchmark.read([path])
    assert_equal ids.size, pairs.size
    audit = CopAudit::Policies.new(pairs)
    CopAudit::Policies::POLICIES.transform_values do |options|
      ids.values_at(*audit.matches(options))
    end
  end
end
