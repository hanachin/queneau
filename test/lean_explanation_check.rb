# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/recheck_explanations'

class LeanExplanationTest < RepoTest
  BIN = File.expand_path('../tool/flow_check/.lake/build/bin/flow-check', __dir__).freeze
  PROBES = Queneau::Lean::Probes::PAIRS
  PATH = 'session.rb'
  REPEAT = %w[non-false:current_user unobserved-repeat:current_user].freeze
  KEPT = ['def label = current_user&.name', 'def label = current_user.name'].freeze
  READ = ['def label = current_user && current_user.name', 'def label = current_user&.name'].freeze

  def compare(pair, *args, lean: BIN, jobs: 1, **)
    defaults = if lean
                 { sources: %w[iseq flow guards], compare_local_variable_names: true,
                   compare_line_numbers: true }
               else
                 {}
               end
    Queneau::VerificationPool.open(jobs, lean: lean, assume: args, explain: true) do |pool|
      pool.map([pair]) do |(left, right), worker|
        result = worker.verifier(left, PATH, **defaults, **).compare(right)
        checks = pool.stats
        step = pool.explainer.step(PATH, left, right, result)
        assert_equal checks, pool.stats
        assert_equal result.reason.to_s, step[:reason].to_s
        assert_equal result.matched_by.to_s, step[:matched_by].to_s
        JSON.parse(JSON.generate(step), symbolize_names: true)
      end.first
    end
  end

  def test_a_local_order_witness_replays_with_just_the_two_disclosed_terms
    pair = ["def f(sec)\n  0 > sec\nend\n", "def f(sec)\n  sec.negative?\nend\n"]
    terms = %w[numeric-predicates integer-order:sec]
    row = compare(pair, *terms, 'number:x', 'integer-order:x', jobs: 2)
    assert_equal 'prism_numeric_predicates', row[:matched_by]
    assert_equal terms, row.dig(:proof, :assume)
    site = row.fetch(:proof).fetch(:sites).fetch(0)
    assert_equal 'sec', site[:subject]
    assert_equal terms, site[:requires]
    assert_equal [0, 6], site[:before]
    assert_equal [0, 5], site[:after]
    assert_equal({ comparison: '>', intermediate: '<', predicate: 'negative?', literal: 0, producer_pc: [1, 0] },
                 site[:order_test])
    assert_equal({ kind: 'local', via: 'formal', slot: 0, pc: 0, argument: 0, reversed: true }, site[:numeric_source])
    assert_equal row, compare(pair, *site[:requires])
    terms.each { |term| assert_equal 'held', compare(pair, term)[:status] }
    number = %w[numeric-predicates number:sec]
    previous = compare(pair, *number)
    refute previous.dig(:proof, :sites, 0).key?(:order_test)
    assert_equal previous, compare(pair, *number, terms.last)
    assert_equal row, compare(pair, *terms, number.last)
  end

  def test_exact_and_flow_matches_do_not_spend_any_assumption
    [%w[iseq flow], %w[flow], %w[guards]].each do |sources|
      row = compare(['def f = 1', 'def f =  1'], 'truthy:other', sources: sources)
      assert_equal "prism_#{sources.first}", row[:matched_by]
      assert_equal({ kind: 'comparison', parser: 'prism', engine: 'lean', source: 'iseq' }, row[:proof])
    end
    proof = compare(['def f; return 1; end', 'def f; 1; end'], 'truthy:other')[:proof]
    assert_equal({ kind: 'internal', parser: 'prism', engine: 'lean', source: 'flow' }, proof)
    assert_equal 'input', compare(['1', '1 # text'], 'truthy:other').dig(:proof, :kind)
  end

  def test_unresolved_sufficient_condition_is_separate_from_a_match
    step = compare(KEPT, jobs: 2)
    assert_equal 'held', step[:status]
    proof = step.fetch(:proof)
    assert_equal 'lean', proof[:engine]
    assert_equal 'pending', proof[:status]
    refute proof.key?(:ticket)
    fact = proof.fetch(:conditions).fetch(0)
    assert_equal 'current_user', fact.dig(:site, :method)
    assert_equal 1, fact.dig(:site, :record)
    assert_equal 'non-nil', fact[:required]
    refute proof.key?(:assume)
    assert_equal 'restricted', compare(KEPT, compare_node_ids: true).dig(:proof, :status)
    assert_equal 'unsupported', compare(%w[1 2]).dig(:proof, :status)
  end

  def test_internal_and_conditional_paths_use_the_actual_guard_route
    input = 'def f(x); x&.name if x; end'
    proof = compare([input, input.sub('&.', '.')], 'preserved-stack')[:proof]
    assert_equal 'internal', proof[:kind]
    assert_equal 'guards', proof[:source]
    refute proof.key?(:assume)
    assert_equal 'truthy', proof.dig(:paths, 0, :value)
    assert_includes(proof.dig(:paths, 0, :path).map { |s| s[:op] }, 'branchunless')
    proof = compare(PROBES.fetch('preserved-stack').take(2), 'truthy:ignored', 'preserved-stack')[:proof]
    assert_equal ['preserved-stack'], proof[:assume]
    assert_equal 'conditional', proof[:kind]
    facts = proof.fetch(:paths).to_h { |f| [f[:path].find { |s| s[:edge] }.fetch(:edge), f[:value]] }
    assert_equal({ 'taken' => 'truthy', 'fall-through' => 'non-nil' }, facts)
  end

  def test_first_normalized_difference_is_separate_from_semantic_inequivalence
    pair = ['def f = 1', 'def f = 2']
    diff = compare(pair).dig(:proof, :difference)
    assert_equal 1, diff.fetch(:record)
    assert_includes diff[:sections], 'code'
    assert_equal 0, diff.dig(:instruction, :pc)
    names = pair.map do |source|
      iseq = RubyVM::InstructionSequence.compile_prism(source, PATH, PATH, 1)
      iseq.to_a.last.grep(Array).first.last.last.grep(Array).first.first.to_s
    end
    assert_equal names, diff.fetch(:instruction).values_at(:before, :after)
    literals = compare(["'secret'", "'hidden'"]).dig(:proof, :difference)
    assert_includes literals[:tables], 'literals'
    refute_includes literals.to_s, 'secret'
    signature = compare(['def f(x=1); x; end', 'def f(x); x; end']).dig(:proof, :difference)
    assert_includes signature[:sections], 'frame'
    assert_includes signature[:frame], 'optional'
    row = compare(['def f; return 1; end', 'def f; 1; end'], compare_node_ids: true)
    assert_equal 'restricted', row.dig(:proof, :status)
    assert_includes row.dig(:proof, :difference, :tables), 'node-ids'
  end

  def test_only_one_sufficient_subset_of_repeat_contracts
    pair = compare(READ, 'truthy:ignored', *REPEAT, 'truthy:current_user', 'string-conversion')
    assert_equal 'prism_repeated_read', pair[:matched_by]
    proof = pair.fetch(:proof)
    assert_equal 'conditional', proof[:kind]
    assert_equal REPEAT, proof[:assume]
    assert_equal pair[:matched_by], compare(READ, *proof[:assume])[:matched_by]
    assert_equal 'current_user', proof.dig(:sites, 0, :subject)
    assert_equal 1, proof.dig(:sites, 0, :record)
    assert_equal REPEAT.sort, proof.dig(:sites, 0, :requires).sort
    assert_equal %w[completes reference state polls], proof.dig(:contracts, 1, :requires)
    assert_equal 'user', proof.dig(:contracts, 0, :origin)
    assert_equal 'held', compare(READ, 'truthy:current_user')[:status]
  end

  def test_a_possible_contract_is_never_a_grant
    [[], ['truthy:current_user'], [REPEAT.last]].each do |args|
      held = compare(READ, *args)
      assert_equal 'held', held[:status]
      assert_equal 'pending', held.dig(:proof, :status)
      refute held[:proof].key?(:assume)
      hypothesis = held.dig(:proof, :hypothesis)
      assert_equal 'repeated-read', hypothesis.fetch(:source)
      assert_equal REPEAT.sort, hypothesis.dig(:sites, 0, :requires).sort
      assert_equal %w[completes reference state polls], hypothesis.dig(:sites, 0, :omission)
    end
    [[READ.first, READ.last.sub('name', 'another')], [READ.first.sub('&& current_user', '&& guest'), READ.last],
     ["#{READ.first}; 1", "#{READ.last}; 2"]].each do |pair|
      step = compare(pair)
      assert_equal 'held', step[:status]
      refute step[:proof].key?(:hypothesis)
    end
    refute compare(READ, compare_trace_events: true)[:proof].key?(:hypothesis)
  end

  def test_distinct_builtin_effects_and_user_supplied_refinements
    pair = PROBES.fetch('numeric-predicates').take(2)
    args = %w[numeric-predicates number:x]
    proof = compare(pair, 'hash-key-alias', *args, 'number:other')[:proof]
    assert_equal args, proof[:assume]
    assert_equal(%w[builtin user], proof.fetch(:contracts).map { |c| c[:origin] })
    assert_equal 'x', proof.dig(:sites, 0, :subject)
    assert_equal 1, proof.dig(:sites, 0, :record)
    assert_equal 'held', compare(pair, 'numeric-predicates')[:status]
    assert_equal 'matched', compare(pair, *proof[:assume])[:status]
    drop = compare(["'a'.to_s", "'a'"], 'non-false:item', 'string-conversion').fetch(:proof)
    assert_equal ['string-conversion'], drop[:assume]
    assert_equal 'builtin', drop.dig(:contracts, 0, :origin)
    assert_equal %w[completes reference state polls], drop.dig(:sites, 0, :omission)
    retained = compare(['x.to_s&.strip', 'x.to_s.strip'], 'string-conversion').fetch(:proof)
    refute retained.dig(:sites, 0, :omission)
  end

  def test_a_composite_comparison_reports_both_sites_and_both_projected_line_numbers
    left, right, *args = PROBES.fetch('combined')
    step = compare([left, right], *args, 'truthy:ignored')
    assert_equal 'prism_combined', step[:matched_by]
    proof = step[:proof]
    assert_equal args, proof[:assume]
    assert_equal args.sort, proof.fetch(:sites).flat_map { |s| s[:requires] }.sort
    assert_equal 'matched', compare([left, right], *proof[:assume])[:status]
    shifted = compare(["p __LINE__\n#{left}", "\np __LINE__\n#{right}"], *args, lean: nil, jobs: 2)
    assert_equal 'prism_combined', shifted[:matched_by]
    assert_equal args, shifted.dig(:proof, :assume)
    assert_equal(%w[before after], shifted.dig(:proof, :projections).map { |s| s[:lines] })
    assert_equal 'ruby', compare(['1', ' 1'], *args, lean: nil).dig(:proof, :engine)
  end

  def test_diagnostics_have_no_authority_or_access_to_the_main_request_stream
    Dir.mktmpdir('explainer') do |dir|
      wrapper = File.join(dir, 'probe')
      attempts = File.join(dir, 'launches')
      File.write(wrapper, <<~RUBY)
        #!/usr/bin/env ruby
        log = #{attempts.dump}
        File.open(log, 'a') { |f| f.puts 'start' }
        exec(#{BIN.dump}, *ARGV) if File.readlines(log).one?
        puts 'invalid'
      RUBY
      File.chmod(0o700, wrapper)
      Queneau::VerificationPool.open(1, lean: wrapper, assume: REPEAT, explain: true) do |pool|
        policy = { sources: %w[iseq flow guards], compare_local_variable_names: true, compare_line_numbers: true }
        pool.map([READ]) do |(left, right), worker|
          direct = worker.verifier('1', PATH, **policy).compare(' 1')
          assert_equal 'iseq', pool.explainer.step(PATH, '1', ' 1', direct).dig(:proof, :source)
          verifier = worker.verifier(left, PATH, **policy)
          result = verifier.compare(right)
          assert_equal 'prism_repeated_read', result.matched_by
          assert_equal 1, File.readlines(attempts).size
          step = pool.explainer.step(PATH, left, right, result)
          assert_equal 2, File.readlines(attempts).size
          assert_equal 'matched', step[:status]
          assert_equal 'unavailable', step.dig(:proof, :kind)
          refute step[:proof].key?(:assume)
          assert_equal 'ISeq', verifier.compare(right.sub('name', 'age')).reason
          assert_equal result.matched_by, verifier.compare(right).matched_by
        end
      end
    end
  end

  def test_a_rejected_line_projection_does_not_suggest_a_contract_for_the_whole_pair
    { 1 => 'after', 2 => 'before' }.each do |number, lines|
      pair = ["p __LINE__, #{number}; n < 0", "\np #{number}, __LINE__; n.negative?"]
      row = compare(pair, 'numeric-predicates', 'number:n', lean: nil)
      assert_equal 'held', row[:status]
      assert_equal 'projection', row.dig(:proof, :status)
      assert_equal lines, row.dig(:proof, :lines)
      assert row.dig(:proof, :difference)
      refute row[:proof].key?(:assume)
    end
  end

  def test_yielding_method_and_its_block_parameters_have_distinct_obligations
    %w[yield-guards sync-yield].each do |mode|
      left, right, *args = PROBES.fetch(mode)
      proof = compare([left, right], 'sync-yield:other', *args, 'yield-truthy:other:y')[:proof]
      assert_equal args, proof[:assume]
      row = proof.fetch(:sites).fetch(0)
      assert_equal args.first.split(':').last, row[:subject]
      assert_equal ['x'], row[:parameters]
      assert_equal args.sort, row[:requires].sort
      assert_operator row[:record], :>, 0
      assert_equal 'each-entry', row[:scope]
      assert_equal 'held', compare([left, right], args.first)[:status]
    end
  end

  def test_standalone_fallback_modes_locate_their_own_record
    args = %w[string-conversion non-nil:a]
    reader = Queneau::Lean::Checker.new(BIN, assume: args)
    begin
      [PROBES.fetch('returns'), PROBES.fetch('conversion-guards')].each_with_index do |(left, right, law), i|
        a, b = [left, right].map { |text| Queneau::Lean::Binary.compile(text, PATH) }
        proof = Queneau::Lean::Proof.new(a, b, i.zero? ? 32 : 16, 1)
        assert_equal [law], reader.sufficient([proof])
        row = reader.sites(proof, args).fetch(0)
        assert_equal [law], row['requires']
        assert_equal i.zero? ? 1 : 0, row['record']
        assert_equal i.zero? ? 'a' : 'to_s', row['subject']
        assert_equal i.positive?, row.key?('omission')
      end
      reader.finish!
    ensure
      reader.close
    end
  end

  def test_the_spec_audit_binds_its_inputs_and_replays_the_selected_subset
    Dir.mktmpdir('explanations') do |dir|
      input = File.join(dir, 'input')
      output = File.join(dir, 'output')
      example = { id: 1, line: 14, path: PATH, cop: 'Style/SafeNavigation', versions: READ }
      File.write(input, JSON.generate(example))
      extra = (1..8).map { |i| "truthy:other#{i}" }
      flags = { lean: BIN, assume: [*extra, *REPEAT] }
      plain = StringIO.new
      CopAudit::Assumptions.run([input], plain, **flags)
      File.open(output, 'w') { |out| CopAudit::Assumptions.run([input], out, **flags, explain: true) }
      detailed = JSON.parse(File.read(output))
      assert_equal JSON.parse(plain.string), detailed.except('explanation')
      assert_equal REPEAT, detailed.dig('explanation', 'after', 'proof', 'assume')
      audit = CopAudit::RecheckExplanations.new(BIN)
      audit.read(input, output)
      assert_equal({ sets: 1, comparisons: 1 }, audit.run)
      File.write(input, JSON.generate(example.merge(versions: READ.reverse)))
      assert_raises(RuntimeError) { audit.read(input, output) }
      File.write(input, JSON.generate(example))
      detailed['explanation']['after']['proof']['assume'] = REPEAT.take(1)
      File.write(output, JSON.generate(detailed))
      forged = CopAudit::RecheckExplanations.new(BIN)
      forged.read(input, output)
      assert_raises(RuntimeError) { forged.run }
    end
  end
end
