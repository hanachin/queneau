# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/number_reference'
require_relative '../tool/cop_audit/number_revision'

class CopAuditNumbersTest < RepoTest
  PATH = 'sample.rb'
  INITIAL = { PATH => '0 < n' }.freeze
  FINAL = { PATH => 'n.positive?' }.freeze
  REVISION = CopAudit::NumberRevision

  def test_key_tracks_the_input_not_the_output_position
    point = interval
    key = REVISION.key(PATH, point)
    assert_equal key, REVISION.key(PATH, point.merge('after' => [18, 23]))
    refute_equal key, REVISION.key('other.rb', point)
    REVISION::FIELDS.each { |field| refute_equal key, REVISION.key(PATH, point.merge(field => nil)), field }
    assert_raises(KeyError) { REVISION.key(PATH, point.except('numeric_source')) }
  end

  def test_replay_requires_the_verified_pair_and_unique_intervals
    point = interval
    other = point.merge('requires' => ['numeric-predicates'])
    entry = { 'status' => 'matched', 'before' => digest(INITIAL), 'after' => digest(FINAL),
              'proof' => { 'sites' => [other, point] } }
    assert_equal [REVISION.key(PATH, point)], read(entry)
    assert_raises(RuntimeError) { read(entry, 'held') }
    assert_raises(RuntimeError) { read(entry.merge('status' => 'held')) }
    assert_raises(RuntimeError) { read(entry.merge('before' => digest(FINAL))) }
    assert_raises(RuntimeError) { read(entry.merge('after' => digest(INITIAL))) }
    entry.fetch('proof').fetch('sites') << point
    assert_raises(RuntimeError) { read(entry) }
  end

  def test_scoped_replays_use_the_file_name_and_keep_the_exact_declaration
    time = 'lib/time.rb'
    prime = 'prime-0.1.4/lib/prime.rb'
    decimal = 'bigdecimal-4.1.3/lib/bigdecimal/math.rb'
    { 30 => [30, 30, 30], '30-prime' => [29, 30, 29], '32-gems' => [29, 30, 30], '39-gems' => [36, 37, 37] }
      .each do |version, expected|
        assert_equal(expected, [time, prime, decimal].map { |path| REVISION.reference(version, path) })
      end
    term = "file-number:#{prime}:%"
    site = interval.merge('subject' => '%', 'requires' => [term])
    input = { prime => [{ 'proof' => { 'sites' => [site] } }] }
    assert_equal [REVISION.key(prime, site)], REVISION.intervals(input)
    broad = site.merge('requires' => %w[numeric-predicates number:%])
    refute_equal REVISION.key(prime, site), REVISION.key(prime, broad)
  end

  def test_reference_preserves_other_sites_in_the_same_file
    global = %w[numeric-predicates number:%]
    local = "file-number:#{PATH}:%"
    broad = CopAudit::NumberReference.new(global)
    scoped = CopAudit::NumberReference.new(['numeric-predicates', local])
    remainder = interval.merge('subject' => '%', 'requires' => global)
    count = interval.merge('subject' => 'int_part', 'requires' => ['numeric-predicates'], 'record' => 2)
    tail = interval.merge('subject' => 'return', 'requires' => [], 'record' => 3)

    row = reference(global, [remainder, count, tail])
    expected = reference(['numeric-predicates', local], [remainder.merge('requires' => [local]), count, tail])
    assert_equal expected, scoped.translate(row)
    assert_equal row, broad.translate(expected)
    assert_equal global, remainder.fetch('requires')

    # With only an unconditional return next to %, the shared grant can disappear.
    row = reference(global, [remainder, tail])
    expected = reference([local], [remainder.merge('requires' => [local]), tail])
    assert_equal expected, scoped.translate(row)
    assert_equal row, broad.translate(expected)
    assert_equal row, CopAudit::NumberReference.new(['file-number:other.rb:%']).translate(row)
  end

  def test_reference_keeps_missing_requirements_visible
    global = %w[numeric-predicates number:%]
    local = "file-number:#{PATH}:%"
    remainder = interval.merge('subject' => '%', 'requires' => global)
    other = interval.merge('record' => 2)
    row = reference(global + ['number:n'], [remainder, other])
    expected = reference(['numeric-predicates', local, 'number:n'], [remainder.merge('requires' => [local]), other])
    assert_equal expected, CopAudit::NumberReference.new(['numeric-predicates', local]).translate(row)
  end

  def test_reference_rejects_unrelated_or_incomplete_evidence
    wide = %w[numeric-predicates number:%]
    scoped = CopAudit::NumberReference.new(["file-number:#{PATH}:%"])
    remainder = interval.merge('subject' => '%', 'requires' => wide)
    wrong = remainder.merge('subject' => 'n')
    assert_raises(RuntimeError) { scoped.translate(reference(wide, [wrong])) }
    assert_raises(RuntimeError) { scoped.translate(reference(wide, [])) }
    row = reference(wide, [remainder])
    row.fetch(PATH).first.fetch('proof').fetch('contracts').last['origin'] = 'builtin'
    assert_raises(RuntimeError) { scoped.translate(row) }
  end

  private

  def reference(terms, sites)
    contracts = terms.map do |term|
      { 'name' => term, 'origin' => term == 'numeric-predicates' ? 'builtin' : 'user' }
    end
    proof = { 'assume' => terms, 'contracts' => contracts, 'sites' => sites }
    { PATH => [{ 'proof' => proof }, { 'status' => 'matched' }] }
  end

  def interval
    { 'record' => 1, 'before' => [0, 6], 'after' => [0, 5], 'subject' => 'n',
      'numeric_source' => { 'kind' => 'local', 'slot' => 0, 'pc' => 0, 'reversed' => true },
      'rule' => 128, 'requires' => %w[numeric-predicates number:n] }
  end

  def digest(files)
    Digest::SHA256.hexdigest(files.fetch(PATH))
  end

  def read(entry, status = 'verified')
    Dir.mktmpdir do |dir|
      file = File.join(dir, 'endpoints.json')
      File.write(file, JSON.generate('all' => status, 'explanation' => { PATH => [entry] }))
      REVISION.sites(file, INITIAL, FINAL)
    end
  end
end
