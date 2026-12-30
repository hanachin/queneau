# frozen_string_literal: true

require_relative 'test_helper'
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
    site = interval.merge('subject' => '%', 'requires' => ['numeric-predicates', term])
    input = { prime => [{ 'proof' => { 'sites' => [site] } }] }
    assert_equal [REVISION.key(prime, site)], REVISION.intervals(input)
    broad = site.merge('requires' => %w[numeric-predicates number:%])
    refute_equal REVISION.key(prime, site), REVISION.key(prime, broad)
  end

  private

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
