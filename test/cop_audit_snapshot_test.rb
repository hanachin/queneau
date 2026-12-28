# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/snapshot'
require_relative '../tool/cop_audit/initial_offenses'

class CopAuditSnapshotTest < RepoTest
  def test_initial_candidates_are_individual_offenses_even_in_one_file
    original = "x if a and b\ny if c and d\n"
    project({ 'sample.rb' => original }) do
      rows = CopAudit::InitialOffenses.new.each.to_a.select { |row| row[:cop] == 'Style/AndOr' }
      assert_equal 2, rows.size
      assert_equal 2, rows.map { |row| row[:id] }.uniq.size
      assert_equal([original, original], rows.map { |row| row[:versions].first })
      corrected = rows.map { |row| row[:versions].last }
      assert_equal ["x if a && b\ny if c and d\n", "x if a and b\ny if c && d\n"], corrected
      filtered = CopAudit::InitialOffenses.new(only: ['Style/AndOr'])
      inputs = []
      filtered.each_source('sample.rb', original) { |row| inputs << row }
      assert_equal rows, inputs
      assert_equal original, File.read('sample.rb')
    end
  end

  def test_comparison_is_by_stable_id_not_row_number
    assert_empty difference([row(1), row(2)], [row(2), row(1)])[:changes]
    left = [row(1), row(2, held)]
    right = [row(2), row(1, held)]
    result = difference(left, right)
    assert_equal 1, result[:counts]['all_mode'][:plain][:before]
    assert_equal 1, result[:counts]['all_mode'][:plain][:after]
    assert_equal(%w[lost gained], result[:changes].map { |change| change[:change] })
  end

  def test_missing_duplicates_or_changed_inputs_do_not_compare
    original = [row(1), row(2)]
    [[row(1)], [row(1), row(1)], [row(1), row(2), row(3)], []].each do |candidate|
      assert_raises(ArgumentError) { difference(original, candidate) }
    end
    { path: 'b.rb', cop: 'Other', before: 'f' * 64, after: 'f' * 64, mode: 'safe_mode', id: 0 }.each do |key, value|
      assert_raises(ArgumentError) { difference(original, [row(1), row(2).merge(key => value)]) }
    end
    assert_raises(ArgumentError) { difference(original, original, source: 'core@2') }
    assert_raises(ArgumentError) { difference(original, original, settings: { assume: ['other'] }) }
    assert_raises(ArgumentError) { difference(original, original, rows: 99) }
  end

  def test_proof_changes_and_switches_are_not_counted_as_new_adoptions
    old = row(1).merge(declared: matched(%w[a b]))
    result = difference([old], [row(1).merge(declared: matched(['a']))])
    assert_equal(['fewer'], result[:changes].map { |change| change[:change] })
    result = difference([old], [row(1).merge(declared: matched(['c']))])
    assert_equal(['replaced'], result[:changes].map { |change| change[:change] })
    result = difference([old], [row(1).merge(declared: matched(%w[a b c]))])
    assert_equal(['more'], result[:changes].map { |change| change[:change] })
  end

  def test_an_incomplete_report_cannot_count_as_a_discharge
    assert_raises(ArgumentError) { snapshot([row(1, matched(['a']))]) }
    assert_raises(ArgumentError) { snapshot([row(1).merge(declared: matched(['other']))]) }
    missing = matched.merge(proof: { kind: 'unavailable' })
    assert_raises(ArgumentError) { snapshot([row(1, missing)]) }
    assert_raises(ArgumentError) { snapshot([row(1), row(1)]) }
  end

  private

  def row(index, plain = matched)
    { id: index, mode: 'all_mode', cop: 'Style/AndOr', path: 'sample.rb',
      before: 'b' * 64, after: 'a' * 64, plain: plain, declared: matched(['a']) }
  end

  def matched(laws = [])
    { status: 'matched', matched_by: 'prism_guards', proof: { kind: 'internal', assume: laws } }
  end

  def held
    { status: 'held', reason: 'ISeq', proof: { kind: 'unresolved' } }
  end

  def snapshot(rows, **changes)
    header = { source: 'core@1', settings: { assume: %w[a b c] }, build: 'old' }.merge(changes.except(:rows))
    data = [header, *rows, { rows: changes.fetch(:rows, rows.size) }]
    CopAudit::Snapshot.read(StringIO.new(data.map { |r| JSON.generate(r) }.join("\n")))
  end

  def difference(before, after, **changes)
    snapshot(before).compare(snapshot(after, build: 'new', **changes))
  end
end
