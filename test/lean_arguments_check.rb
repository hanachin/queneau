# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../lib/queneau/types/session'
require_relative '../tool/cop_audit/keyword_evidence'
require_relative '../tool/cop_audit/block_evidence'

module LeanCallFixtures
  SAMPLES = CopAudit::ArgumentEvidence
  BINARY = File.expand_path('../tool/flow_check/.lake/build/bin/flow-check', __dir__).freeze
  BASE = ["--lean=#{BINARY}", '--sources=iseq,flow,guards'].freeze
  MATCH = 'prism_scoped'
  ARG = '--trust=rbs:Session#lookup/1:non-nil'
  BODY = SAMPLES::CODE
  COP = SAMPLES::CALL
  ORIGINS = (%w[rbs typeprof] + (ENV['QUENEAU_TEST_SPINEL'] ? ['spinel'] : [])).freeze

  def fixture(id = :single, &)
    text, calls, signature = self.class::SAMPLES::CASES.fetch(id)
    project({ 'session.rb' => text, 'calls.rb' => "#{calls}\n", 'sig/session.rbs' => rbs(signature) }, &)
  end

  def rbs(signature)
    "class Session\n  def lookup: #{signature}\nend\n"
  end

  def preview(*, cop: COP)
    result = cli(*BASE, *, '--only', cop, '--preview', '--explain', '-j1', 'session.rb')
    row = result.find { |item| item[:event] == 'decision' && item[:pass] == 1 }
    assert row, result.inspect
    [row[:matched_by], row.dig(:explanation, 0, :proof)]
  end
end

class LeanArgumentsTest < RepoTest
  include LeanCallFixtures

  def test_same_call_different_authority
    fixture do
      refute preview.first
      status, hint = preview('--types=rbs')
      refute status
      assert_equal 'no applicable grant', hint.dig(:conditions, 0, :reason)
      %w[Session#lookup Session#lookup/2 Other#lookup/1 Session#other/1].each do |target|
        refute preview("--trust=rbs:#{target}:non-nil").first, target
      end
      result, report = preview(ARG)
      assert_equal MATCH, result
      detail = report.fetch(:conditions).first
      assert_equal 'lookup/1', detail.dig(:grant, :method)
      site = detail.fetch(:site)
      assert_equal [1, 20, 3, [0, 1, 3]], site.values_at(:argc, :flags, :pc, :route)
      wire = site.fetch(:forwarded)
      assert_equal ['Session', 'label', ['id'], [0], ['id']],
                   wire.values_at(:owner, :caller, :inputs, :slots, :parameters)
      assert_equal BODY, File.read('session.rb')
    end
  end

  def test_position_instead_of_spelling_and_no_stale_argument
    fixture(:double) do
      grant = '--trust=rbs:Session#lookup/2:non-nil'
      refute preview(ARG).first
      match, report = preview(grant)
      assert_equal MATCH, match
      assert_equal [1, 0], report.dig(:conditions, 0, :site, :forwarded, :slots)
      File.write('session.rb', SAMPLES::PAIR.sub('def lookup(id, fallback) = id', 'def lookup(a, b) = a'))
      match, report = preview(grant)
      assert_equal MATCH, match
      assert_equal %w[a b], report.dig(:conditions, 0, :site, :forwarded, :parameters)
      File.write('session.rb', SAMPLES::CASES.fetch(:swapped).first)
      refute preview(grant).first
    end
    %i[reassigned optional].each { |key| fixture(key) { refute preview(ARG).first, key } }
  end

  def test_possible_false_can_be_non_nil_but_not_truthy
    fixture(:falsy) do
      match, report = preview(ARG)
      assert_equal MATCH, match
      assert_equal ['(false) -> false'], report.dig(:conditions, 0, :reports, 0, :results)
      refute preview(ARG.sub('non-nil', 'truthy')).first
    end
    %i[absent nullable overloaded].each { |key| fixture(key) { refute preview(ARG).first, key } }
    fixture(:empty) do
      refute preview(ARG, cop: SAMPLES::EMPTY).first
      match, report = preview(ARG.sub('non-nil', 'truthy'), cop: SAMPLES::EMPTY)
      assert_equal MATCH, match
      assert_equal [1], report.dig(:conditions, 0, :site, :forwarded, :slots)
    end
  end

  def test_the_caller_and_declaration_are_independent_sources
    fixture do
      infer = ORIGINS.drop(1).map { |name| ARG.sub('rbs:', "#{name}:") }
      infer.each { |flag| assert_equal MATCH, preview(flag).first }
      File.write('calls.rb', SAMPLES::CASES[:nullable][1])
      infer.each { |flag| refute preview(flag).first, flag }
      # The unchanged signature still supplies an explicit (now false)
      # premise. A conflicting inference must prevent its joint use.
      assert_equal MATCH, preview(ARG).first
      refute preview(ARG, '--types=typeprof').first
      File.write('sig/session.rbs', rbs('(User?) -> User?'))
      refute preview(ARG).first
    end
  end

  def test_internal_matches_take_priority
    fixture(:internal) do
      [[], [ARG]].each { |flags| assert_equal 'prism_guards', preview(*flags).first }
    end
  end

  def test_a_cached_declaration_keeps_all_potential_overloads_for_each_arity
    signature = '() -> nil | (String) -> String | (String, Integer) -> String? | (String) { () -> nil } -> nil'
    types = Queneau::Types
    source = types::Project.new('session.rb' => BODY, 'sig/session.rbs' => rbs(signature))
    analysis = types::Analysis.new
    [1, 2, 0, 3, 1].each do |n|
      site = types::Site.new('session.rb', 'Session', 'label', 'lookup', [], [], 'session.rb',
                             types::Arguments.new(n, [], false))
      found = analysis.lookup('rbs', source, site)
      assert_equal n == 1, found.supports?('non-nil')
    end
    assert_equal 1, analysis.runner.starts
    assert_equal 4, analysis.hits
  end

  def test_a_possible_nil_return_cannot_be_excluded_by_an_assumed_input_type
    fixture do
      ['(String) -> String | (Integer) -> nil', '(String) -> String | (?Integer) -> nil',
       '(String) -> String | (*Integer) -> nil', '(String) -> String | (Integer) -> untyped'].each do |types|
        File.write('sig/session.rbs', rbs(types))
        refute preview(ARG).first, types
      end
    end
  end

  def test_both_historical_versions_must_supply_the_granted_property
    %w[cop all].each do |mode|
      fixture do
        start = git('rev-parse', 'HEAD')
        assert_equal 1, cli(*BASE, ARG, "--commit=#{mode}", '--only', COP, '-j2').last.fetch(:commits)
        assert_includes git('log', '-1', '--format=%B'), 'Type-Grants: rbs:Session#lookup/1:non-nil'
        assert_equal BODY.sub('&.', '.'), File.read('session.rb')
        verify = [*BASE, "--verify=#{mode}", "#{start}..HEAD", '--explain']
        File.write('sig/session.rbs', rbs('(User) -> User?'))
        assert_equal MATCH, cli(*verify, ARG).first.dig(:matched_by, :'session.rb')
        assert_includes cli(*verify, ARG.sub('/1', '/2'), exit_code: 2), 'verification failed'
        git('commit', '-qam', 'Change the contract in the correction', '--amend')
        assert_includes cli(*verify, ARG, exit_code: 2), 'verification failed'
      end
    end
  end
end

class LeanKeywordsTest < RepoTest
  include LeanCallFixtures

  SAMPLES = CopAudit::KeywordEvidence
  KEYWORD = '--trust=rbs:Session#lookup/0/kw/id:non-nil'
  MIXED = '--trust=rbs:Session#lookup/1/kw/fallback:non-nil'
  TWO = '--trust=rbs:Session#lookup/0/kw/id/fallback:non-nil'

  def test_the_same_argument_count_does_not_authorize_another_keyword
    fixture(:keyword) do
      refute preview.first
      refute preview('--types=rbs').first
      [ARG, KEYWORD.sub('id:', 'other:'), KEYWORD.sub('/0/', '/1/'), KEYWORD.sub('lookup', 'other')].each do |flag|
        refute preview(flag).first, flag
      end
      match, report = preview(KEYWORD)
      assert_equal MATCH, match
      detail = report.fetch(:conditions).first
      assert_equal 'lookup/0/kw/id', detail.dig(:grant, :method)
      assert_equal [36, 1, ['id']], detail.fetch(:site).values_at(:flags, :argc, :keywords)
      assert_equal [0], detail.dig(:site, :forwarded, :slots)
    end
  end

  def test_keyword_slots_and_mixed_calls
    fixture(:caller) do
      match, report = preview(KEYWORD)
      assert_equal MATCH, match
      assert_equal [['id'], [1]], report.dig(:conditions, 0, :site, :forwarded).values_at(:inputKeywords, :slots)
    end
    fixture(:mixed) do
      assert_equal MATCH, preview(MIXED).first
      refute preview(TWO).first
    end
    fixture(:two) do
      assert_equal MATCH, preview(TWO).first
      refute preview(MIXED).first
      refute preview(TWO.sub('id/fallback', 'fallback/id')).first
    end
    fixture(:swapped) { refute preview(TWO).first }
    %i[wrong_key dynamic wrong_signature nullable].each { |key| fixture(key) { refute preview(KEYWORD).first, key } }
  end

  def test_all_applicable_and_only_applicable_signatures
    fixture(:unrelated) do
      match, report = preview(KEYWORD)
      assert_equal MATCH, match
      assert_equal [SAMPLES::ONLY], report.dig(:conditions, 0, :reports, 0, :results)
      ['(?id: User) -> nil', '(id: User, ?other: User) -> nil', '(id: User, **User) -> nil',
       '(id: User) ?{ () -> nil } -> nil'].each do |other|
        File.write('sig/session.rbs', rbs("#{SAMPLES::ONLY} | #{other}"))
        refute preview(KEYWORD).first, other
      end
    end
    %i[overloaded rest].each { |key| fixture(key) { refute preview(KEYWORD).first, key } }
  end

  def test_inference_needs_the_same_keys_and_all_callers
    fixture(:keyword) do
      ORIGINS.drop(1).each do |origin|
        grant = KEYWORD.sub('rbs:', "#{origin}:")
        File.write('calls.rb', "#{SAMPLES::DEFAULT}\n")
        assert_equal MATCH, preview(grant).first
        refute preview(grant.sub('id:', 'other:')).first
        File.write('calls.rb', "#{SAMPLES::CASES[:nullable][1]}\n")
        refute preview(grant).first
      end
    end
    fixture(:internal) { [[], [KEYWORD]].each { |flags| assert_equal 'prism_guards', preview(*flags).first } }
  end

  def test_combining_sources_does_not_drop_the_ambiguous_signature
    %i[wrong_signature overloaded rest].each do |id|
      fixture(id) do
        tools = ORIGINS.drop(1).map { |name| KEYWORD.sub('rbs:', "#{name}:") }
        assert_equal MATCH, preview(*tools).first
        refute preview(KEYWORD, *tools).first, id
      end
    end
  end

  def test_history_pins_both_keyword_contracts
    fixture(:keyword) do
      start = git('rev-parse', 'HEAD')
      assert_equal 1, cli(*BASE, KEYWORD, '--commit', '--only', COP, '-j2').last.fetch(:commits)
      verify = [*BASE, '--verify=cop', "#{start}..HEAD"]
      signature = 'sig/session.rbs'
      File.write(signature, rbs('(other: User) -> User'))
      assert_equal MATCH, cli(*verify, KEYWORD).first.dig(:matched_by, :'session.rb')
      assert_includes cli(*verify, ARG, exit_code: 2), 'verification failed'
      git('commit', '-qam', 'Change the keyword on one side', '--amend')
      assert_includes cli(*verify, KEYWORD, exit_code: 2), 'verification failed'
    end
  end
end

class LeanBlockArgumentsTest < RepoTest
  include LeanCallFixtures

  SAMPLES = CopAudit::BlockEvidence
  BLOCK = '--trust=rbs:Session#lookup/1/block:non-nil'
  KEYWORD = '--trust=rbs:Session#lookup/0/block/kw/id:non-nil'

  def test_the_block_is_part_of_the_grant_and_identifies_both_children
    fixture(:once) do
      refute preview.first
      refute preview('--types=rbs').first
      [ARG, KEYWORD, BLOCK.sub('Session', 'Other'), BLOCK.sub('/1/', '/2/'),
       BLOCK.sub('lookup', 'find')].each { |grant| refute preview(grant).first, grant }
      match, report = preview(BLOCK)
      assert_equal MATCH, match
      claim = report.fetch(:conditions).first
      assert_equal 'lookup/1/block', claim.dig(:grant, :method)
      site = claim.fetch(:site)
      assert_equal [4, 1], site.values_at(:flags, :argc)
      assert_operator site[:block], :>, site[:record]
      wire = site.fetch(:forwarded)
      assert_equal ['id'], wire[:parameters]
      assert_equal [0], wire[:slots]
      %i[blockBefore blockAfter].each { |k| assert_operator wire.fetch(k), :>, 0 }
    end
  end

  def test_use_count_and_block_result_do_not_stand_in_for_the_method_contract
    %i[twice unused result optional].each { |key| fixture(key) { assert_equal MATCH, preview(BLOCK).first, key } }
    fixture(:named) do
      match, report = preview(BLOCK)
      assert_equal MATCH, match
      assert_equal 'block', report.dig(:conditions, 0, :site, :forwarded, :blockParameter)
    end
    fixture(:keyword) do
      refute preview(BLOCK).first
      refute preview(KEYWORD.sub('/block', '')).first
      match, report = preview(KEYWORD)
      assert_equal MATCH, match
      assert_equal [36, 1, ['id']], report.dig(:conditions, 0, :site).values_at(:flags, :argc, :keywords)
    end
    fixture(:empty) do
      refute preview(BLOCK, cop: SAMPLES::EMPTY).first
      assert_equal MATCH, preview(BLOCK.sub('non-nil', 'truthy'), cop: SAMPLES::EMPTY).first
    end
  end

  def test_a_mandatory_block_cannot_supply_an_answer_to_a_call_without_it
    fixture(:no_block) do
      refute preview(ARG).first
      refute preview(BLOCK).first
      File.write('sig/session.rbs', rbs('(User) ?{ () -> Symbol } -> User'))
      assert_equal MATCH, preview(ARG).first
      refute preview(BLOCK).first
    end
  end

  def test_trusting_a_false_postcondition_can_change_the_result
    text = SAMPLES::CASES.fetch(:missing).first.sub('respond_to?(:name)', 'respond_to?(:itself)')
    signature = '(Integer) -> Integer | (Integer) { () -> Symbol } -> nil'
    corrected = text.sub('&.', '.')
    [signature, signature.sub('-> nil', '-> Integer')].each do |decl|
      project({ 'session.rb' => text, 'sig/session.rbs' => rbs(decl) }) do
        # RuboCop skips :itself. Check the two hand-written versions directly.
        assert_equal 0, cli(*BASE, BLOCK, '--preview', '--only', COP).last.fetch(:changed)
        File.write('session.rb', corrected)
        git('commit', '-qam', 'Drop the nil check')
        check_contract(decl == signature)
      end
    end
    # Run just this checked-in fixture, never a caller's project.
    results = [text, corrected].map do |version|
      out, err, status = Open3.capture3(RbConfig.ruby, '--disable-gems', '-e', "#{version}\nputs Session.new.label(17)")
      assert status.success?, err
      out.chomp
    end
    assert_equal %w[0 42], results
  end

  def test_only_signatures_that_accept_a_block_apply
    fixture(:once) do
      signature = SAMPLES::SIGNATURE
      File.write('sig/session.rbs', rbs("(User) -> nil | #{signature}"))
      assert_equal MATCH, preview(BLOCK).first
      ['(User) ?{ () -> Symbol } -> User?', '(String) { () -> nil } -> nil',
       '(User) { (String) -> Symbol } -> untyped'].each do |extra|
        File.write('sig/session.rbs', rbs("#{signature} | #{extra}"))
        refute preview(BLOCK).first, extra
      end
    end
    %i[missing nullable conflicting not_declared].each { |key| fixture(key) { refute preview(BLOCK).first, key } }
  end

  def test_control_transfer_captures_and_block_pass_stay_outside_the_fragment
    %i[returning escaping capture dynamic].each do |id|
      fixture(id) do
        ORIGINS.each { |origin| refute preview(BLOCK.sub('rbs:', "#{origin}:")).first, "#{origin} #{id}" }
      end
    end
  end

  def test_a_branch_after_the_call_does_not_need_a_type
    fixture(:guarded) do
      File.write('sig/session.rbs', rbs('(User) { () -> Symbol } -> nil'))
      [[], [BLOCK]].each { |flags| assert_equal 'prism_guards', preview(*flags).first }
    end
  end

  def test_inference_agreement_and_ambiguity
    grants = ORIGINS.drop(1).map { |origin| BLOCK.sub('rbs:', "#{origin}:") }
    fixture(:once) { grants.each { |grant| assert_equal MATCH, preview(grant).first, grant } }
    %i[missing nullable].each { |id| fixture(id) { grants.each { |grant| refute preview(grant).first, grant } } }
    %i[conflicting not_declared].each do |id|
      fixture(id) do
        assert_equal MATCH, preview(*grants).first
        refute preview(*grants, BLOCK).first
      end
    end
  end

  def test_history_rechecks_the_implementation_and_the_contract
    %w[cop all].each do |mode|
      fixture(:once) do
        start = git('rev-parse', 'HEAD')
        assert_equal 1, cli(*BASE, BLOCK, "--commit=#{mode}", '--only', COP, '-j2').last.fetch(:commits)
        assert_includes git('log', '-1', '--format=%B'), 'Type-Grants: rbs:Session#lookup/1/block:non-nil'
        verify = [*BASE, "--verify=#{mode}", "#{start}..HEAD"]
        if mode == 'cop'
          File.write('sig/session.rbs', rbs('(User) { () -> Symbol } -> User?'))
        else
          File.write('session.rb', File.read('session.rb').sub(':missing', 'nil'))
        end
        assert_equal MATCH, cli(*verify, BLOCK).first.dig(:matched_by, :'session.rb')
        assert_includes cli(*verify, ARG, exit_code: 2), 'verification failed'
        git('commit', '-qam', 'Change one input of the evidence', '--amend')
        assert_includes cli(*verify, BLOCK, exit_code: 2), 'verification failed'
      end
    end
  end

  private

  def check_contract(nullable)
    verify = [*BASE, '--verify=all', 'HEAD~1..HEAD']
    assert_includes cli(*verify, '--types=rbs', exit_code: 2), 'verification failed'
    if nullable
      assert_includes cli(*verify, BLOCK, exit_code: 2), 'verification failed'
    else
      assert_equal MATCH, cli(*verify, BLOCK).first.dig(:matched_by, :'session.rb')
    end
  end
end
