# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/benchmark_sources'

class SourceBenchmarkTest < Minitest::Test
  def test_spec_duplicates_and_repeated_real_edits_follow_the_classifier
    Dir.mktmpdir do |dir|
      file = File.join(dir, 'pairs.jsonl')
      pair = { cop: 'Style/Example', safe: true, versions: ['p 1', 'p  1'] }
      real = pair.merge(path: 'lib/example.rb')
      encoded = { cop: pair[:cop], safe: true, versions_b64: pair[:versions].map { |text| [text].pack('m0') } }
      rows = [pair, encoded, pair.merge(safe: false), pair.merge(cop: 'Style/Other'), real, real]
      File.write(file, rows.map { |row| JSON.generate(row) }.join("\n"))
      assert_equal 5, CopAudit::SourceBenchmark.read([file]).size
    end
  end

  def test_measures_all_orders_and_records_the_first_match_only
    pair = CopAudit::SourceBenchmark::Pair
    inputs = [
      pair.new('a.rb', 'p 42', 'p  42', true),
      pair.new('b.rb', "def f\n  return 42\nend", "def f\n  42\nend", false),
      pair.new('c.rb', 'p 1', 'p 2', true),
      pair.new('d.rb', 'def (', 'p 1', false)
    ]
    results = {}
    CopAudit::SourceBenchmark.new(inputs).run(rounds: 1) do |row|
      results[[row[:sources], row[:parsers]]] = row
      assert_equal 4, row[:total]
      assert_operator row[:seconds], :>=, 0
      assert_equal row[:accepted], row[:matches].values.sum
    end
    assert_equal 16, results.size
    full = results.fetch([%w[ast iseq], %w[prism parse.y]])
    assert_equal [2, 1, 1], full.values_at(:accepted, :safe, :unsafe)
    assert_equal({ 'prism_ast' => 1, 'parsey_iseq' => 1 }, full[:matches])
    assert_equal({ 'parsey_iseq' => 2 }, results.fetch([%w[iseq ast], %w[parse.y prism]])[:matches])
    assert_equal 1, results.fetch([%w[iseq], %w[prism]])[:accepted]

    results.clear
    CopAudit::SourceBenchmark.new(inputs).run(rounds: 1, sources: Queneau::Verifier::SOURCES) do |row|
      results[[row[:sources], row[:parsers]]] = row[:matches]
    end
    assert_equal 60, results.size
    assert_equal({ 'prism_flow' => 2 }, results.fetch([%w[flow iseq ast], %w[prism parse.y]]))
    assert_equal({ 'prism_ast' => 1, 'prism_flow' => 1 }, results.fetch([%w[ast iseq flow], %w[prism]]))
  end
end
