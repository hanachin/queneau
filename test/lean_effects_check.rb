# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/experiments/effects'
require_relative '../tool/cop_audit/counterexamples'

# Development audit. The ordinary gem suite does not require the Lean targets.
class LeanEffectsTest < Minitest::Test
  def test_safe_corrections_and_their_observation_boundaries
    rows = []
    CopAudit::Counterexamples.each(binary: EffectAudit::CHECKER) { |row| rows << row }
    assert_equal 62, rows.size
    assert_equal 35, rows.map { |row| row.fetch(:cop) }.uniq.size
    default = rows.select { |row| row.dig(:default, :status) == 'matched' }
    assert_equal 11, default.size
    default.each { |row| assert_equal 'held', row.dig(:control, :status), row.fetch(:id) }
    assert_equal(['data'], rows.filter_map { |row| row[:id] if row.dig(:lean, :status) == 'skipped' })
    additional = rows.filter_map { |row| row[:id] if row.dig(:declared, :status) == 'matched' }
    assert_equal %w[condition_result early_read inspect_number nested_modifier nested_sole nil_compare
                    non_nil repeated_value subclass_array subclass_hash void], additional.sort
  end

  def test_guards_add_no_matches_among_observed_differences
    file = File.join(__dir__, 'fixtures', 'autocorrection', 'core.jsonl')
    rows = Dir.mktmpdir { |dir| EffectAudit::Survey.new(dir).run([file]) }
    accepted = rows.filter_map { |r| r[:id] if r[:status].start_with?('prism_') }
    assert_equal %w[coverage error_pos prism rdoc trace], accepted
    interpolation = rows.find { |r| r[:id] == 'frozen_interpolation' }
    assert_equal 'ISeq', interpolation.fetch(:status)
    assert_equal({ to_s: 1 }, interpolation.fetch(:fewer))
  end

  def test_rails_and_rspec_examples_match_the_observed_decisions_without_loading_plugins
    files = CopAudit::Counterexamples
    observations = files.rows('extension_observations')
    inputs = File.join(files::FIXTURES, 'extensions.jsonl')
    rows = Dir.mktmpdir { |dir| EffectAudit::Survey.new(dir).run([inputs]) }
    assert_equal(observations.map { |r| r[:id] }, rows.map { |r| r[:id] })
    assert_equal(10, observations.count { |r| r[:observations].uniq.size > 1 })
    observations.zip(rows).each do |expected, actual|
      lean = expected.fetch(:expected).fetch(:lean)
      assert_equal lean.fetch(:by), actual.fetch(:status), expected[:id]
      next if expected[:observations].uniq.one?

      assert_equal 'held', lean.fetch(:status), expected[:id]
      assert_equal 'ISeq', actual.fetch(:status), expected[:id]
    end
  end

  def test_conditional_proofs_do_not_accept_corrections
    pairs = %w[length size count].map { |name| ["self[#{name} - 1]", 'self[-1]'] }
    pairs << ['self[length - 2]', 'self[-2]']
    pairs << ['self[length - 1]', 'self[-2]']
    pairs << ['self[other - 1]', 'self[-1]']
    pairs << ['a.shuffle[1..(a.shuffle.length - 2)]', 'a.shuffle[1..-2]']
    pairs << ['self[length - 1]; warn', 'self[-1]']
    rows = audit(pairs)
    assert_equal ['ISeq'], rows.map { |row| row[:status] }.uniq
    assert_equal(%w[length size count], rows.take(3).map { |row| row.fetch(:conditional) })
    assert_empty(rows.drop(3).filter_map { |row| row[:conditional] })
    assert_equal 1, rows.fetch(6)[:fewer].fetch(:shuffle)
    assert_equal 3, EffectAudit.summary(rows)[:conditional].size
  end

  def test_two_sites_can_be_one_call_per_execution
    rows = audit([["if something\n  do_x\nelse\n  do_x\nend\n", "if something\nelse\nend\ndo_x\n"],
                  ['def f(x); if x; x ? foo : bar; else; bar; end; end', 'def f(x); if x; foo; else; bar; end; end']])
    assert_equal(%w[prism_flow prism_guards], rows.map { |row| row[:status] })
    assert_equal([{ do_x: 1 }, { bar: 1 }], rows.map { |row| row[:fewer] })
    assert_equal 0, EffectAudit.summary(rows)[:fewer]
  end

  def test_call_data_uses_operand_types
    assert_empty EffectAudit::Sites.calls([:duphash, { mid: :lookalike }])
    sites = EffectAudit::Sites.read(RubyVM::InstructionSequence.compile_prism('def f(x); x.foo(k: 42); end'))
    assert_equal :foo, sites.last.first[1]
    assert_equal [:k], sites.last.first.last
  end

  # Exercise both sides of this correction on real receivers.
  # rubocop:disable Style/NegativeArrayIndex
  def test_length_can_return_the_right_size_and_change_the_world
    klass = Class.new(Array) do
      attr_reader :reads

      def length
        @reads = @reads.to_i + 1
        super
      end
    end
    left = klass[42]
    right = klass[42]
    assert_equal left[left.length - 1], right[-1]
    assert_equal [1, 0], [left.reads, right.reads.to_i]

    left.define_singleton_method(:length) { raise 'length called' }
    assert_raises(RuntimeError) { left[left.length - 1] }
    assert_equal 42, left[-1]
  end

  def test_discarded_shuffle_advances_the_random_generator
    a = [1, 2, 3, 4]
    left = Random.new(12)
    right = Random.new(12)
    assert_equal a.shuffle(random: left)[1..(a.shuffle(random: left).length - 2)], a.shuffle(random: right)[1..-2]
    refute_equal left.rand(10_000), right.rand(10_000)
  end

  # rubocop:enable Style/NegativeArrayIndex

  private

  def audit(pairs)
    Dir.mktmpdir do |dir|
      file = File.join(dir, 'fixtures.jsonl')
      File.open(file, 'w') do |io|
        pairs.each { |versions| io.puts JSON.generate(cop: 'fixture', safe: false, versions: versions) }
      end
      EffectAudit::Survey.new(dir).run([file])
    end
  end
end
