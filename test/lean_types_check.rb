# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../lib/queneau/types/session'

class LeanTypesTest < RepoTest
  CHECKER = File.expand_path('../tool/flow_check/.lake/build/bin/flow-check', __dir__).freeze
  SESSION = <<~RUBY
    class User
      def name = "Ada"
    end

    class Session
      def initialize(user)
        @user = user
      end

      def current_user = @user
      def label = current_user&.name
    end

    Session.new(User.new).label
  RUBY
  GUEST = "Session.new(nil).label\n"
  REAL = SESSION.sub('def label = current_user&.name', <<~RUBY.strip).freeze
    def run = 42
      def label
        run if current_user&.respond_to?(:name)
      end
  RUBY
  SIGNATURE = "class Session\n  def current_user: () -> User\nend\n"
  GRANT = '--trust=rbs:Session#current_user:non-nil'
  INFER = '--trust=typeprof:Session#current_user:non-nil'
  SPINEL = '--trust=spinel:Session#current_user:non-nil'
  COP = 'Lint/RedundantSafeNavigation'

  def fixture(code: SESSION, **extra, &)
    project({ 'session.rb' => code, 'sig/session.rbs' => SIGNATURE }.merge(extra), &)
  end

  def with_pool(*args, jobs: 1)
    options = Queneau::ComparisonOptions.new
    parser = OptionParser.new
    options.register(parser)
    parser.parse(['--lean', *args])
    policy = options.policy
    Queneau::VerificationPool.open(jobs, lean: CHECKER, types: options.types) { |pool| yield pool, policy }
  end

  def compare(pool, policy, before = SESSION, after = before.sub('&.', '.'))
    pool.map([before]) do |text, worker|
      worker.verifier(text, 'session.rb', **policy).compare(after)
    end.first
  end

  def test_hints_not_trust_and_no_external_process_for_internal_matches
    fixture do
      with_pool do |pool, policy|
        assert_equal 'ISeq', compare(pool, policy).reason
        refute pool.stats.key?(:type_processes)
      end
      with_pool('--types=rbs') do |pool, policy|
        result = compare(pool, policy)
        assert_equal 'ISeq', result.reason
        assert_equal 'no applicable grant', result.evidence.dig(:conditions, 0, :reason)
        assert_equal ['truthy'], result.evidence.dig(:conditions, 0, :considered, 'rbs', 0, :values)
        assert_equal 1, pool.stats.fetch(:type_processes)
      end
      with_pool(GRANT, '--sources=iseq,flow,guards') do |pool, policy|
        assert_equal 'prism_iseq', compare(pool, policy, SESSION, "\n#{SESSION}").matched_by
        assert_equal 'comments', compare(pool, policy, SESSION, "#{SESSION}# added\n").reason
        assert_equal 'prism_guards', compare(pool, policy, 'def f(x); x&.name if x; end').matched_by
        assert_equal 0, pool.stats.fetch(:type_processes)
      end
    end
  end

  def test_rbs_targets_only_the_requested_class_and_only_normal_returns
    fixture do
      with_pool(GRANT, jobs: 2) do |pool, policy|
        result = compare(pool, policy)
        assert_equal 'prism_scoped', result.matched_by
        fact = result.evidence.fetch(:conditions).fetch(0)
        assert_equal [11, 14, 11, 26], fact.dig(:before, :span)
        assert_equal [10, 2, 10, 26], fact.dig(:after, :definition)
        assert_equal 'Session', fact[:owner]
        assert_equal 'label', fact[:caller]
        assert_equal 'current_user', fact.dig(:grant, :method)
        assert_equal 'non-nil', fact.dig(:grant, :property)
        assert_equal 'rbs', fact.dig(:grant, :origin)
        assert_equal 2, result.evidence.fetch(:contexts).uniq.size
        assert_equal 'prism_scoped', compare(pool, policy).matched_by
        assert_equal 1, pool.stats[:type_processes]
        assert_equal 3, pool.stats[:type_cache_hits]
        assert_equal 'ISeq', compare(pool, policy, SESSION.gsub('Session', 'Account')).reason
        assert_equal 'ISeq', compare(pool, policy, SESSION.sub('current_user&.', 'other.current_user&.')).reason
        assert_equal 'ISeq', compare(pool, policy, SESSION.sub('current_user&.', 'current_user(1)&.')).reason
        assert_equal 'ISeq', compare(pool, policy, SESSION.sub('current_user&.', 'current_user && current_user.'),
                                     SESSION).reason
        assert_equal 1, pool.stats[:type_processes]
        %w[self.current_user current_user()].each do |call|
          code = SESSION.sub('current_user&.', "#{call}&.")
          assert_equal 'prism_scoped', compare(pool, policy, code).matched_by
        end
      end
    end
  end

  def test_nullable_unknown_overloads_and_redefinitions
    fixture do
      with_pool(GRANT) do |pool, policy|
        ['() -> User?', '() -> untyped', '() -> (User | nil)', '() -> Object', '() -> Unknown',
         '() -> User | () -> nil', '() -> User | (?String) -> nil', '() -> User | ...',
         '() -> User | (?keyword: bool) -> untyped', '(String) -> User', 'invalid'].each do |type|
          File.write('sig/session.rbs', SIGNATURE.sub('() -> User', type))
          assert_equal 'ISeq', compare(pool, policy).reason, type
        end
        ['() -> bool', '() -> false', '() -> User | (String) -> nil', '() -> User | (key: String) -> nil',
         '() -> User | () -> false'].each do |type|
          File.write('sig/session.rbs', SIGNATURE.sub('() -> User', type))
          assert_equal 'prism_scoped', compare(pool, policy).matched_by, type
        end
        File.write('sig/session.rbs', SIGNATURE)
        ['class Session; def current_user = nil; end', 'class Other < Session; end', 'using Helpers',
         'Session.define_method(:current_user) { nil }', 'module Helpers; refine Session do; end; end',
         'class Session; alias current_user another; end'].each do |code|
          File.write('extra.rb', code)
          assert_equal 'ISeq', compare(pool, policy).reason, code
        end
      end
    end
  end

  def test_a_fact_does_not_imply_another_fact
    fixture do
      before = SESSION.sub('def label = current_user&.name', 'def label; x = current_user; x && x.name; end')
      after = before.sub('x && x.', 'x&.')
      with_pool(GRANT) do |pool, policy|
        assert_equal 'ISeq', compare(pool, policy, before, after).reason
        assert_equal 0, pool.stats[:type_processes]
      end
      with_pool('--trust=rbs:Session#current_user:non-false') do |pool, policy|
        assert_equal 'prism_scoped', compare(pool, policy, before, after).matched_by
        File.write('sig/session.rbs', SIGNATURE.sub('User', 'bool'))
        assert_equal 'ISeq', compare(pool, policy, before, after).reason
      end
    end
  end

  def test_inference_changes_with_an_untracked_caller
    origins = [INFER]
    origins << SPINEL if ENV['QUENEAU_TEST_SPINEL']
    origins.each do |grant|
      fixture do
        with_pool(grant) do |pool, policy|
          positive = compare(pool, policy)
          assert_equal 'prism_scoped', positive.matched_by, positive.evidence.inspect
          assert_equal grant.split('=').last.split(':').first, positive.evidence.dig(:conditions, 0, :grant, :origin)
          File.write('guest.rb', GUEST)
          negative = compare(pool, policy)
          assert_equal 'ISeq', negative.reason
          refute_equal positive.evidence[:contexts], negative.evidence[:contexts]
          with_default = SESSION.sub('current_user&.name', 'current_user&.name || "guest"')
          assert_equal 'ISeq', compare(pool, policy, with_default).reason
          File.write('guest.rb', "\n")
          assert_equal 'prism_scoped', compare(pool, policy).matched_by
        end
      end
    end
  end

  def test_disagreeing_providers_cannot_vote_one_another_out
    fixture('guest.rb' => GUEST) do
      [[INFER, GRANT], [GRANT, INFER], [GRANT, '--types=typeprof']].each do |grants|
        with_pool(*grants) do |pool, policy|
          result = compare(pool, policy)
          assert_equal 'ISeq', result.reason
          assert_nil result.evidence.dig(:conditions, 0, :grant)
        end
      end
    end
  end

  def test_one_proof_can_use_different_providers_for_different_calls
    code = SESSION + SESSION.lines.drop(4).join.gsub('Session', 'Other')
    fixture(code: code) do
      other = '--trust=typeprof:Other#current_user:non-nil'
      [GRANT, other].each do |grant|
        with_pool(grant) do |pool, policy|
          assert_equal 'ISeq', compare(pool, policy, code, code.delete('&')).reason
        end
      end
      with_pool(GRANT, other) do |pool, policy|
        result = compare(pool, policy, code, code.delete('&'))
        assert_equal 'prism_scoped', result.matched_by, result.evidence.inspect
        uses = result.evidence[:conditions].to_h { |c| [c[:owner], c.dig(:grant, :origin)] }
        assert_equal({ 'Session' => 'rbs', 'Other' => 'typeprof' }, uses)
        File.write('guest.rb', GUEST.sub('Session', 'Other'))
        assert_equal 'ISeq', compare(pool, policy, code, code.delete('&')).reason
      end
    end
  end

  def test_a_signature_can_suggest_a_guard_proof_but_never_substitute_for_it
    assigned = SESSION.sub('def label = current_user&.name',
                           'def label; if (x = current_user); x&.name; end; end')
    [SESSION, assigned].each do |code|
      fixture(code: code) do
        # Try the more expensive proof when a type report suggests that
        # nil can be excluded. Only the search order depends on the hint.
        selected = suggested_sources(code)
        assert_equal '--sources=iseq,flow,guards', selected
        first = with_pool(selected) { |pool, policy| compare(pool, policy, code) }
        File.write('sig/session.rbs', SIGNATURE.sub('User', 'User?'))
        File.write('guest.rb', GUEST)
        refute_equal selected, suggested_sources(code)
        replay = with_pool('--sources=iseq,flow,guards') { |pool, policy| compare(pool, policy, code) }
        assert_equal first, replay
        if code == assigned
          assert_equal 'prism_guards', replay.matched_by
        else
          assert_equal 'ISeq', replay.reason
        end
      end
    end
  end

  private

  def suggested_sources(code)
    project = Queneau::Types::Project.directory
    label = Queneau::Verifier.parse(code, 'session.rb').value.statements.body[1].body.body.last
    call = label.breadth_first_search { |n| n.type == :call_node && n.name == :current_user }
    site = { 'rootBefore' => label.node_id, 'nodeBefore' => call.node_id, 'flags' => 28, 'argc' => 0,
             'method' => 'current_user' }
    location = Queneau::Types::Site.locate(project, 'session.rb', site, 'Before')
    hint = Queneau::Types::Analysis.new.lookup('rbs', project, location)
    hint.supports?('non-nil') ? '--sources=iseq,flow,guards' : '--sources=iseq,flow'
  end
end

class LeanTypesCliTest < RepoTest
  LEAN = "--lean=#{LeanTypesTest::CHECKER}".freeze
  SOURCE = LeanTypesTest::REAL
  GRANT = LeanTypesTest::GRANT
  SIG = LeanTypesTest::SIGNATURE
  FLAGS = [LEAN, '--only', LeanTypesTest::COP].freeze

  def test_a_real_unsafe_correction_and_stdin
    project({ 'session.rb' => SOURCE, 'sig/session.rbs' => SIG }) do
      preview = cli(*FLAGS, GRANT, '--diff', '-j1')
      assert_includes preview, '+    run if current_user.respond_to?(:name)'
      assert_equal preview, cli(*FLAGS, GRANT, '--diff', '-j2')
      assert_empty cli(*FLAGS, '--types=rbs', '--diff')
      assert_empty cli(*FLAGS, '--diff')
      assert_equal SOURCE, File.read('session.rb')
      File.write('session.rb', 'unrelated code')
      out = StringIO.new
      err = StringIO.new
      status = Queneau::CLI.run([*FLAGS, GRANT, '--stdin', 'session.rb'], input: StringIO.new(SOURCE),
                                                                          out: out, err: err)
      assert_equal 0, status, err.string
      assert_equal SOURCE.delete('&'), out.string
      assert_equal 'unrelated code', File.read('session.rb')
    end
  end

  def test_history_uses_historical_signatures_and_rejects_a_changed_signature
    trees = %w[cop all].map do |mode|
      project({ 'session.rb' => SOURCE, 'sig/session.rbs' => SIG }) do
        decisions = cli(*FLAGS, GRANT, "--commit=#{mode}", '-j2')
        row = decisions.find { |r| r[:event] == 'decision' }
        assert_equal true, row[:unsafe]
        assert_equal 'prism_scoped', row[:matched_by]
        assert_equal SOURCE.delete('&'), File.read('session.rb')
        assert_includes git('log', '-1', '--format=%B'), 'Type-Grants: rbs:Session#current_user:non-nil'
        original_tree = git('rev-parse', 'HEAD^{tree}')
        verify = [LEAN, "--verify=#{mode}", 'HEAD^..HEAD']
        File.write('sig/session.rbs', SIG.sub('User', 'User?'))
        File.write('untracked.rb', "class Session; def current_user = nil; end\n")
        history = cli(*verify, GRANT)
        assert_equal 'prism_scoped', history.first.dig(:matched_by, :'session.rb')
        assert_includes cli(*verify, exit_code: 2), 'ISeq'
        File.write('session.rb', SOURCE)
        git('add', '--', 'session.rb', 'sig/session.rbs')
        git('commit', '-qm', 'start a separate comparison with a nullable signature')
        File.write('session.rb', SOURCE.delete('&'))
        git('commit', '-qam', 'unverified change')
        File.write('sig/session.rbs', SIG)
        assert_includes cli(*verify, GRANT, exit_code: 2), 'ISeq'
        original_tree
      end
    end
    assert_equal trees.first, trees.last
  end

  def test_one_grant_does_not_cover_another_class_in_a_parallel_batch
    other = SOURCE.lines.drop(4).join.gsub('Session', 'Other')
    project({ 'session.rb' => SOURCE, 'other.rb' => other, 'sig/session.rbs' => SIG }) do
      results = cli(*FLAGS, GRANT, '-j2')
      assert_equal SOURCE.delete('&'), File.read('session.rb')
      assert_equal other, File.read('other.rb')
      rows = results.select { |row| row[:event] == 'decision' }
      assert_equal(1, rows.count { |row| row[:matched_by] == 'prism_scoped' })
      assert_equal 1, results.last[:type_processes]
    end
  end
end
