# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/experiments/contracts'

# Development checks only. Using a convention must not alter the CLI result.
class LeanContractsTest < Minitest::Test
  EXAMPLE = File.expand_path('../tool/flow_check/experiments/conversions.json', __dir__).freeze

  def test_a_return_contract_preserves_the_call_but_does_not_justify_deleting_it
    pairs = [
      ['x.to_s&.strip', 'x.to_s.strip'],
      ['x.to_i&.zero?', 'x.to_i.zero?'],
      ['x.to_s.to_s', 'x.to_s'],
      ['x.to_s', 'x'],
      ["'abc'.to_s", "'abc'"]
    ]
    rows = audit(pairs)
    assert_equal pairs.size, rows.size
    assert_equal 2, ContractAudit.summary(rows)[:covered]
    assert(rows.all? { |r| r[:status] == 'ISeq' })
    assert_equal(%w[to_s to_i], rows.filter_map { |r| r.dig(:contract, :method) })
    assert_equal(%w[non-nil non-nil], rows.filter_map { |r| r[:assumed] })
    assert_equal [1, 2], rows.first.fetch(:contract).values_at(:record, :pc)

    plain = audit(pairs, assumptions: nil)
    assert_equal(plain, rows.map { |row| row.except(:assumed) })
  end

  def test_hypotheses_apply_only_to_the_declared_call_form
    rows = audit([['x.to_s(16)&.strip', 'x.to_s(16).strip'],
                  ['to_s&.strip', 'to_s.strip'],
                  ['x.empty?&.to_s', 'x.empty?.to_s']])
    assert_equal 3, rows.size
    assert_equal(%w[non-nil non-nil non-nil], rows.map { |r| r.dig(:contract, :requires) })
    assert_equal 0, ContractAudit.summary(rows)[:covered]
  end

  def test_the_same_method_can_need_different_return_properties
    rows = audit([['x.size&.odd?', 'x.size.odd?'],
                  ['s = x.size; s && s.odd?', 's = x.size; s&.odd?'],
                  ['s = x.size; s.odd? if s', 's = x.size; s&.odd?']])
    needs = rows.map { |r| r.fetch(:contract) }
    assert_equal(%w[non-nil non-false truthy], needs.map { |c| c[:requires] })
    assert_equal([%w[non-nil truthy], %w[non-false truthy], %w[truthy]], needs.map { |c| c[:sufficient] })
    assert_nil Enumerator.new { |y| y << 1 }.size
  end

  def test_a_promise_about_one_pc_does_not_transfer_across_calls_or_bodies
    rows = audit([['s = x.to_s; run; s&.strip', 's = x.to_s; run; s.strip'],
                  ['x.to_s&.strip', 'x.to_s.upcase'],
                  ['x.to_s&.strip; x.to_s&.strip', 'x.to_s.strip; x.to_s.strip'],
                  ['x.to_s&.strip; def g = 1', 'x.to_s.strip; def g = 2']])
    assert_equal 4, rows.size
    assert_empty(rows.filter_map { |r| r[:contract] })
  end

  def test_no_known_counterexample_is_explained_by_the_sample_contracts
    files = %w[core extensions].map { |name| File.join(__dir__, 'fixtures', 'autocorrection', "#{name}.jsonl") }
    rows = ContractAudit.run(files, assumptions: ContractAudit::Assumptions.new(EXAMPLE))
    assert_equal 0, ContractAudit.summary(rows)[:covered]
    assert_equal 'ISeq', rows.find { |r| r[:id] == 'refined_to_s' }.fetch(:status)
  end

  private

  def audit(pairs, assumptions: ContractAudit::Assumptions.new(EXAMPLE))
    Dir.mktmpdir do |dir|
      file = File.join(dir, 'pairs.jsonl')
      File.open(file, 'w') do |io|
        pairs.each do |pair|
          versions = pair.map { |body| "def f(x); #{body}; end" }
          io.puts JSON.generate(cop: 'fixture', safe: true, versions: versions)
        end
      end
      ContractAudit.run([file], assumptions:)
    end
  end
end

# Run against the packaged checker and the same worker paths as --verify.
class StringConversionTest < RepoTest
  ENABLED = "#{CONFIG}Lint/RedundantTypeConversion:\n  Enabled: true\n".freeze
  ASSUME = '--assume=string-conversion'
  PROOF = 'prism_conversion_guards'
  COPS = %w[--only Lint/RedundantTypeConversion,Lint/RedundantSafeNavigation].freeze

  def test_assumption_only_adds_matches_in_both_modes
    project({ 'a.rb' => "p 'x'.to_s\n", 'b.rb' => "x.to_s&.strip\n" }, config: ENABLED) do
      [[], ['--lean'], %w[--lean --sources=iseq,flow,guards]].each do |mode|
        assert_equal 0, cli(*COPS, *mode, '--preview', '-j1').last[:changed]
        rows = cli(*COPS, *mode, ASSUME, '--preview', '-j1')
        assert_equal rows, cli(*COPS, ASSUME, *mode, '--preview', '-j2')
        assert_equal ['string-conversion'], rows.first[:assume]
        assert_equal([PROOF, PROOF], rows.filter_map { |r| r[:matched_by] })
      end
      assert_empty git('status', '--porcelain')
    end
  end

  def test_stdin_keeps_default_comparisons_and_exposes_conditional_matches
    project({}, config: ENABLED) do
      [["'x'.to_s", "'x'"], ["'x'&.to_s.bar", "'x'.bar"],
       ["def f; 'x'.to_s; end", "def f; 'x'; end"], ['x.to_s&.strip', 'x.to_s.strip']].each do |text, expected|
        out = StringIO.new
        err = StringIO.new
        args = [ASSUME, *COPS, '-j1', '-']
        assert_equal 0, Queneau::CLI.run(args, out: out, err: err, input: StringIO.new("#{text}\n")), err.string
        assert_equal "#{expected}\n", out.string
        assert_includes err.string, PROOF
      end
    end
  end

  def test_assumptions_do_not_enable_disabled_cops
    project({ 'a.rb' => "'x'.to_s\n" }) do
      assert_equal 0, cli(*COPS, ASSUME, '--preview', '-j1').last[:changed]
    end
  end

  def test_commit_and_verify_recompute_the_same_proof
    project({ 'a.rb' => "'x'.to_s\n", 'b.rb' => "x.to_s&.strip\n" }, config: ENABLED) do
      %w[cop all].each do |mode|
        result = cli(ASSUME, *COPS, '-j2', "--commit=#{mode}", '--branch', mode)
        assert_equal(mode == 'all' ? 1 : 2, result.last[:commits])
        assert_includes git('log', '-1', '--format=%B', mode), 'Assumptions: string-conversion'
        verify = ["--verify=#{mode}", "main..#{mode}"]
        assert_includes cli(*verify, exit_code: 2), 'verification failed'
        checks = cli(ASSUME, *verify)
        assert_equal([PROOF, PROOF], checks.flat_map { |r| r.fetch(:matched_by).values })
        assert(checks.all? { |r| r[:assume] == ['string-conversion'] })
      end
    end
  end

  def test_literal_identity_and_result_properties_are_separate
    Queneau::VerificationPool.open(1, assume: %w[string-conversion]) do |pool|
      ['true', 'false', nil].each do |setting|
        header = setting ? "# frozen_string_literal: #{setting}\n" : ''
        assert_equal PROOF, decision(pool, "#{header}'x'.to_s", "#{header}'x'").matched_by
      end
      assert_equal 'prism_ast', decision(pool, 'p  1', 'p 1').matched_by
      assert_equal PROOF, decision(pool, 'def f(x); x.to_s&.strip; end', 'def f(x); x.to_s.strip; end').matched_by
      assert_equal PROOF, decision(pool, "s = 'x'.to_s", "s = 'x'").matched_by
      assert_equal 'comments', decision(pool, "'x'.to_s # a", "'x' # b").reason
      assert_equal 'ISeq', decision(pool, 'x.to_s', 'x').reason
    end
  end

  def test_effectful_arguments_are_compared_after_the_result_guard
    Queneau::VerificationPool.open(1, assume: %w[string-conversion]) do |pool|
      [
        ['foo.to_s&.respond_to?(:class)', 'foo.to_s.respond_to?(:class)'],
        ['begin; x.to_s&.include?(read); ensure; close; end', 'begin; x.to_s.include?(read); ensure; close; end']
      ].each do |before, after|
        assert_equal PROOF, decision(pool, before, after).matched_by
        assert_equal 'ISeq', decision(pool, before, after.sub(/:class|read/, 'other')).reason
      end
      assert_equal 'ISeq', decision(pool, 'x.to_s(16)&.include?(read)', 'x.to_s(16).include?(read)').reason
    end
  end

  def test_using_blocks_conversion_even_when_guarded_regions_are_combined
    args = %w[string-conversion program-name-alias]
    Queneau::VerificationPool.open(1, assume: args) do |pool|
      assert_equal PROOF, decision(pool, "p :using; 'x'.to_s", "p :using; 'x'").matched_by
      ['using Examples', 'module App; using Examples; end', 'using Examples; p $0'].each do |prefix|
        old = "#{prefix}; 'hello'.to_s"
        replacement = "#{prefix.sub('$0', '$PROGRAM_NAME')}; 'hello'"
        assert_equal 'ISeq', decision(pool, old, replacement).reason
      end
      unchanged = decision(pool, 'using Examples; p $0', 'using Examples; p $PROGRAM_NAME')
      assert_equal 'prism_program_name_alias', unchanged.matched_by
    end
  end

  def test_rejects_changes_outside_the_two_proved_cases
    Queneau::VerificationPool.open(1, assume: %w[string-conversion]) do |pool|
      [["'x'.to_s", "'y'"], ["'x'.to_s.bar", "'x'.baz"], ["'x'.to_s", "'x'.freeze"],
       ["'x'.to_s(16)", "'x'"], ["'x'.to_s", "'x'.dup"], ['x.to_s.to_s', 'x.to_s'],
       ['x.to_i&.zero?', 'x.to_i.zero?'], ['x.to_s(16)&.strip', 'x.to_s(16).strip'],
       ['x.to_s&.strip', 'y.to_s.strip'], ['x.to_s&.strip', 'x.to_s.upcase'],
       ['x.to_s&.strip; def g = 1', 'x.to_s.strip; def g = 2'],
       ['x.to_s; if x; x&.foo; end', 'x.to_s; if x; x.foo; end']].each do |before, after|
        assert decision(pool, before, after).reason, before
      end
      file = File.join(__dir__, 'fixtures/autocorrection/core.jsonl')
      rows = File.readlines(file).map { |line| JSON.parse(line) }
      row = rows.find { |r| r['id'] == 'refined_to_s' }
      assert_equal 'ISeq', decision(pool, *row.fetch('versions')).reason
    end
  end

  private

  def decision(pool, before, after)
    pool.map([before]) { |text, worker| worker.verifier(text, 'example.rb').compare(after) }.first
  end
end
