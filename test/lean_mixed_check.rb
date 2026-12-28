# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/mixed_evidence'

# One actual RuboCop correction touches four different method bodies.
# Their proofs must all refer to the same pair of file images.
class LeanMixedFileTest < RepoTest
  include CopAudit::MixedFiles

  KEY_TEST = <<~RUBY
    class Keys
      def hit = { id: 1 }.has_key?(:id)
    end
  RUBY
  LEAN = "--lean=#{File.expand_path('../tool/flow_check/.lake/build/bin/flow-check', __dir__)}".freeze
  SOURCES = '--sources=iseq,flow,guards'
  DECLARED = "--trust=#{RBS_GRANT}".freeze
  INFERRED = "--trust=#{INFERRED_GRANT}".freeze
  BOTH = [LEAN, SOURCES, DECLARED, INFERRED].freeze
  COPS = "--only=#{CopAudit::BlockEvidence::CALL},Style/StringLiterals".freeze

  def fixture(text = FULL, signature: SIGNATURE, calls: CALLS, &)
    project({ 'session.rb' => text, 'calls.rb' => calls, 'sig/session.rbs' => signature }, &)
  end

  def test_both_histories_recompute_every_changed_record
    fixture do
      start = git('rev-parse', 'HEAD')
      single = cli(*BOTH, COPS, '--commit=all', '--branch', 'single', '--explain', '-j1')
      assert_equal 1, single.last.fetch(:commits)
      assert_equal start, git('rev-parse', 'HEAD')
      each = cli(*BOTH, COPS, '--commit=cop', '--explain', '-j2')
      assert_equal 2, each.last.fetch(:commits)
      assert_equal single.last.fetch(:tree), each.last.fetch(:tree)
      assert_equal FULL.gsub('&.', '.').sub('"Ada"', "'Ada'"), File.read('session.rb')
      assert_evidence(single.last[:explanation])
      assert_evidence(each.find { |item| item[:event] == 'step' }[:explanation])
      check_history(start, each, single)
    end
  end

  def test_only_the_selected_local_source_can_discharge_an_internal_change
    text = SESSION + LOCAL
    fixture(text) do
      manual(text)
      verify = [LEAN, '--verify=all', '--explain', '-j1']
      %w[iseq iseq,flow].each do |sources|
        assert_includes cli(*verify, DECLARED, "--sources=#{sources}", exit_code: 2), 'verification failed'
      end
      [[], ['--types=rbs'], [DECLARED.sub('/block', '')]].each do |grants|
        assert_includes cli(*verify, SOURCES, *grants, exit_code: 2), 'verification failed'
      end
      proof = cli(*verify, SOURCES, DECLARED).first.dig(:explanation, :'session.rb', 0, :proof)
      assert_equal [8], proof.fetch(:internal)
      assert_equal(['Session'], proof[:conditions].map { |row| row[:owner] })
    end
  end

  def test_without_grants_the_cli_commits_just_the_two_independently_proved_changes
    fixture do
      start = git('rev-parse', 'HEAD')
      flags = [LEAN, SOURCES, '--explain', '-j1']
      nav = "--only=#{CopAudit::BlockEvidence::CALL}"
      selected = SESSION + DIRECTORY + (LOCAL + GUARDED).gsub('&.', '.')
      out = StringIO.new
      log = StringIO.new
      status = Queneau::CLI.run([*flags, nav, '--stdin', 'session.rb'], input: StringIO.new(FULL), out: out, err: log)
      assert_equal 0, status, log.string
      assert_equal selected, out.string
      assert_equal FULL, File.read('session.rb')

      history = cli(*flags, nav, '--commit=all')
      decisions = history.select { |row| row[:event] == 'decision' }
      assert_equal([['partial', 2], ['held', 2]], decisions.map { |row| row.values_at(:status, :pending) })
      assert_equal(%w[matched matched held], decisions.first[:explanation].map { |s| s.fetch(:status) })
      assert_equal selected, File.read('session.rb')
      checked = cli(*flags, '--verify=all', "#{start}..HEAD").first
      assert_equal history.last.fetch(:explanation), checked.fetch(:explanation)
      proof = checked.dig(:explanation, :'session.rb', 0, :proof)
      assert_equal 'internal', proof.fetch(:kind)
      assert_equal([12, 14], proof.fetch(:paths).map { |path| path.fetch(:record) }.uniq)
    end
  end

  def test_two_distinct_block_children_and_an_ordinary_branch_need_no_grants
    text = GUARDED + LOCAL + SECOND
    fixture(text, signature: '', calls: '') do
      start = git('rev-parse', 'HEAD')
      report = cli(LEAN, SOURCES, COPS, '--commit=all', '--explain', '-j1')
      assert_equal text.gsub('&.', '.'), File.read('session.rb')
      assert_equal 1, report.last.fetch(:commits)
      proof = report.last.dig(:explanation, :'session.rb', 0, :proof)
      assert_equal 'internal', proof.fetch(:kind)
      assert_equal 3, proof.fetch(:paths).map { |row| row.fetch(:record) }.uniq.size
      assert_equal ['truthy'], proof.fetch(:paths).map { |row| row.fetch(:value) }.uniq
      verified = cli(LEAN, SOURCES, '--verify=all', "#{start}..HEAD", '--explain')
      assert_equal report.last.fetch(:explanation), verified.first.fetch(:explanation)
    end
    fixture(text) do
      manual(GUARDED + LOCAL + SECOND.sub(':unknown', ':missing'))
      assert_includes cli(LEAN, SOURCES, '--verify=all', exit_code: 2), 'verification failed'
    end
  end

  def test_a_guard_removes_one_required_grant_on_the_same_pair_of_commits
    text = SESSION + GUARDED
    extra = "--trust=#{EXTRA_GRANT}"
    fixture(text, calls: TWO_CALLERS, signature: TWO_SIGNATURES) do
      manual(text)
      flags = [LEAN, '--verify=all', '--explain', '-j1', DECLARED]
      compare = lambda do |*options|
        cli(*flags, *options).first.dig(:explanation, :'session.rb', 0, :proof)
      end
      before = compare.call('--sources=iseq,flow', extra)
      assert_equal(%w[Session Guarded], before[:conditions].map { |row| row.dig(:grant, :owner) })
      assert_includes cli(*flags, '--sources=iseq,flow', exit_code: 2), 'verification failed'
      [compare.call(SOURCES, extra), compare.call(SOURCES)].each do |proof|
        assert_equal [9], proof.fetch(:internal)
        assert_equal(['Session'], proof[:conditions].map { |row| row.dig(:grant, :owner) })
      end
    end
  end

  def test_only_the_same_records_are_accepted_for_all_worker_counts_and_explanations
    fixture(SESSION + LOCAL + GUARDED) do
      flags = [LEAN, SOURCES, DECLARED, COPS, '--preview']
      plain = cli(*flags, '-j1')
      detailed = cli(*flags, '-j2', '--explain')
      assert_equal(plain, detailed.map { |r| r.except(:explanation) })
      row = detailed.find { |r| r[:event] == 'decision' }
      assert_equal 'prism_scoped', row[:matched_by]
      proof = row.dig(:explanation, 0, :proof)
      assert_equal 2, proof.fetch(:internal).length
      assert_equal 1, proof.fetch(:conditions).length
      assert_equal SESSION + LOCAL + GUARDED, File.read('session.rb')
    end
  end

  def test_a_false_historical_signature_cannot_be_replaced_by_the_worktree_or_trailers
    text = SESSION + GUARDED
    fixture(text, signature: SIGNATURE.sub('-> User', '-> User?')) do
      manual(text)
      File.write('sig/session.rbs', SIGNATURE)
      %w[cop all].each do |mode|
        error = cli(LEAN, SOURCES, DECLARED, '--explain', "--verify=#{mode}", exit_code: 2)
        assert_includes error, 'verification failed for session.rb'
        rejected = JSON.parse(error.lines.first, symbolize_names: true)
        proof = rejected.dig(:explanation, :'session.rb', 0, :proof)
        assert_equal 1, proof.fetch(:internal).length
        assert_equal 'insufficient or conflicting type evidence', proof.dig(:conditions, 0, :reason)
      end
    end
  end

  def test_uncommitted_callers_cannot_replace_historical_callers
    fixture(FULL, calls: "#{CALLS}Directory.new.label(nil)\n") do
      manual(FULL)
      File.write('calls.rb', CALLS)
      error = cli(*BOTH, '--explain', '--verify=all', exit_code: 2)
      rejected = JSON.parse(error.lines.first, symbolize_names: true)
      proof = rejected.dig(:explanation, :'session.rb', 0, :proof)
      assert_equal 'rbs', proof.dig(:conditions, 0, :grant, :origin)
      refute proof.dig(:conditions, 1, :grant)
      assert_equal 'Directory', proof.dig(:conditions, 1, :owner)
    end
  end

  def test_one_unsupported_change_keeps_the_whole_file_out
    unguarded = LOCAL.sub('id && ', '')
    [[unguarded, unguarded], [LOCAL, LOCAL.sub('42', '43')], [GUARDED, GUARDED.sub(':missing', ':name')]].each do |a, b|
      fixture(SESSION + a) do
        manual(SESSION + b)
        assert_includes cli(LEAN, SOURCES, DECLARED, '--verify=all', exit_code: 2), 'verification failed'
      end
    end
  end

  def test_each_parent_can_pass_even_when_the_endpoints_do_not
    text = SESSION + KEY_TEST
    fixture(text, calls: "Session.new.label(User.new)\n") do
      base = git('rev-parse', 'HEAD')
      flags = [LEAN, SOURCES, DECLARED, '--assume=hash-key-alias', '--explain', '-j2']
      only = "#{COPS},Style/PreferredHashMethods"
      error = cli(*flags, only, '--commit=all', '--branch', 'combined', exit_code: 2)
      assert_includes error, 'combined changes fail verification for --commit=all'
      assert_empty git('branch', '--list', 'combined')
      assert_equal base, git('rev-parse', 'HEAD')
      assert_equal text, File.read('session.rb')
      assert_empty git('status', '--porcelain')
      steps = cli(*flags, only, '--commit=cop')
      assert_equal 3, steps.last.fetch(:commits)
      verified = cli(*flags, '--verify=cop', "#{base}..HEAD")
      assert_equal(explanations(steps).reverse, verified.map { |r| r.fetch(:explanation) })
      assert_equal(%w[prism_iseq prism_hash_key_alias prism_scoped], verified.map { |r| r[:matched_by][:'session.rb'] })
      check_grants_separately(verified)
      error = cli(*flags, '--verify=all', "#{base}..HEAD", exit_code: 2)
      assert_includes error, 'verification failed for session.rb'
    end
  end

  private

  def check_grants_separately(verified)
    exact, alias_step, typed = verified
    law = '--assume=hash-key-alias'
    args = [LEAN, SOURCES, '--verify=cop', '--explain', '-j1']
    [[exact, nil, nil], [alias_step, law, DECLARED], [typed, DECLARED, law]].each do |row, needed, other|
      range = "#{row.fetch(:base)}..#{row.fetch(:commit)}"
      repeated = cli(*args, *Array(needed), range).fetch(0)
      assert_equal row.fetch(:matched_by), repeated.fetch(:matched_by)
      assert_equal row.fetch(:explanation), repeated.fetch(:explanation)
      next unless other

      error = cli(*args, other, range, exit_code: 2)
      assert_includes error, 'verification failed for session.rb'
    end
  end

  def explanations(reports)
    reports.select { |r| r[:event] == 'step' }.map { |r| r.fetch(:explanation) }
  end

  def manual(text)
    File.write('session.rb', text.gsub('&.', '.'))
    git('commit', '-qam', "Correct calls\n\nType-Grants: rbs:Session#lookup/1/block:non-nil\nVerified-Files: 1")
  end

  def assert_evidence(explanation)
    proof = explanation.dig(:'session.rb', 0, :proof)
    assert_equal 'scoped', proof[:kind]
    assert_equal [12, 14], proof.fetch(:internal)
    rows = proof.fetch(:conditions)
    assert_equal([9, 11], rows.map { |r| r.dig(:site, :record) })
    assert_equal(%w[signature inference], rows.map { |r| r[:source] })
    assert_equal(%w[lookup/1/block find/0/kw/key], rows.map { |r| r.dig(:grant, :method) })
    refute_equal(*proof.fetch(:contexts))
  end

  def check_history(start, each, single)
    # Neither the current signature nor the set of local callers may leak
    # into a comparison of two committed versions.
    File.write('sig/session.rbs', SIGNATURE.sub('-> User', '-> User?'))
    File.write('calls.rb', "#{CALLS}Directory.new.label(nil)\n")
    history = cli(*BOTH, '--verify=cop', "#{start}..HEAD", '--explain', '-j1')
    assert_equal(explanations(each).reverse, history.map { |r| r.fetch(:explanation) })
    %w[single HEAD].each do |tip|
      report = cli(*BOTH, '--verify=all', "#{start}..#{tip}", '--explain', '-j2')
      assert_equal single.last.fetch(:explanation), report.first.fetch(:explanation)
    end
    [DECLARED, INFERRED].each do |grant|
      assert_includes cli(LEAN, SOURCES, grant, '--verify=all', "#{start}..HEAD", exit_code: 2), 'verification failed'
    end
  end
end
