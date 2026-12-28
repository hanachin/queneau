# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../lib/queneau/types/session'

class TypeAdaptersTest < Minitest::Test
  Types = Queneau::Types
  SESSION = "class Session\n  def current_user = User.new\n  def label = current_user&.name\nend\n"
  SOURCE = Types::Project.new('session.rb' => SESSION)
  CALL = Types::Site.new('session.rb', 'Session', 'label', 'current_user',
                         [3, 14, 3, 26], [2, 2, 2, 29], 'session.rb', Types::Arguments.new(0, [], false))
  EXPR = { file: 'session.rb', line: 3, col: 14, end_line: 3, end_col: 26,
           kind: 'CallNode', name: 'current_user', type: 'obj_User', rbs: 'User', nullable: false }.freeze
  DEFINITION = { file: 'session.rb', line: 2, col: 2, end_line: 2, end_col: 29,
                 kind: 'DefNode', name: 'current_user', owner: 'Session', signature: '() -> User',
                 return_nullable: false }.freeze

  # Fixed provider boundary. Never require Spinel in the ordinary test suite.
  class Reports
    def initialize(version: 'a04a6953', rows: [], diagnostics: [], output: nil)
      @version = version
      @json = output || JSON.generate(types: rows, diagnostics: diagnostics)
    end

    def open(*, &)
      Dir.mktmpdir(&)
    end

    def executable(name)
      name
    end

    def run(_dir, _executable, *args, **)
      args.include?('--version') ? "spinel unreleased (#{@version}) [gcc 14.2.0]\n" : @json
    end
  end

  def spinel(rows = [EXPR, DEFINITION], site: CALL, **)
    analysis = Types::Analysis.new(Reports.new(rows: rows, **))
    analysis.lookup('spinel', SOURCE, site)
  end

  def test_a_spinel_signature_cannot_cover_another_arity
    call = CALL.with(arguments: Types::Arguments.new(1, [], false))
    rows = [EXPR, DEFINITION.merge(signature: '(User) -> User')]
    assert spinel(rows, site: call).supports?('non-nil')
    assert_raises(Types::Unavailable) { spinel(rows) }
    ['() -> User', '(User, User) -> User', '(*User) -> User', '(User) -> User?',
     '(User) -> User | (User) -> nil'].each do |text|
      assert_raises(Types::Unavailable) { spinel([EXPR, DEFINITION.merge(signature: text)], site: call) }
    end
  end

  def test_all_candidates_and_both_spans_are_checked_independent_of_order
    assert spinel.supports?('non-nil')
    assert_equal spinel, spinel([DEFINITION, EXPR])
    assert_equal spinel, spinel([EXPR.merge(col: 4), EXPR, DEFINITION])
    refute spinel([EXPR.merge(nullable: true), DEFINITION]).supports?('non-nil')
    refute spinel([EXPR, DEFINITION.merge(signature: '() -> User?', return_nullable: true)]).supports?('non-nil')
    [[EXPR, EXPR, DEFINITION], [EXPR.merge(owner: 'Other'), DEFINITION], [DEFINITION],
     [EXPR.merge(nullable: nil), DEFINITION], [EXPR.except(:nullable), DEFINITION],
     [EXPR, DEFINITION.except(:return_nullable)], [EXPR.merge(widened: true), DEFINITION],
     [EXPR, DEFINITION.merge(owner: 'Elsewhere')], [EXPR, DEFINITION.merge(singleton: true)],
     [EXPR.merge(end_col: 25), DEFINITION], [EXPR, DEFINITION.merge(line: 3)]].each do |rows|
      assert_raises(Types::Unavailable) { spinel(rows) }
    end
  end

  def test_spinel_requires_an_explicit_slot_for_a_literal_block
    plain = CALL.with(arguments: Types::Arguments.new(1, [], false))
    with_block = CALL.with(arguments: Types::Arguments.new(1, [], true))
    ['(User) ?{ () -> untyped } -> User', '(User) { () -> untyped } -> User'].each do |text|
      rows = [EXPR, DEFINITION.merge(signature: text)]
      assert spinel(rows, site: with_block).supports?('non-nil')
      assert_raises(Types::Unavailable) { spinel(rows, site: plain) }
    end
    ['(User) -> User', '(User) { (User) -> untyped } -> User', '(User) { () -> untyped } -> User?',
     '(User) { () -> untyped } -> User | (User) -> nil'].each do |text|
      assert_raises(Types::Unavailable) { spinel([EXPR, DEFINITION.merge(signature: text)], site: with_block) }
    end
  end

  def test_malformed_or_incomplete_tool_output_is_not_evidence
    assert_raises(Types::Unavailable) { spinel(version: '00000000') }
    assert_raises(Types::Unavailable) { spinel(diagnostics: [{ 'severity' => 'warning' }]) }
    ['', 'garbage', 'null', '{"types":[1],"diagnostics":[]}', '{"types":[]}'].each do |output|
      assert_raises(Types::Unavailable) { spinel(output: output) }
    end
    [[], ['unexpected'], nil].each do |values|
      refute Types::Finding.new(values, {}).supports?('non-nil')
    end
  end

  def test_timeouts_diagnostics_and_unsuccessful_exits
    runner = Types::ProcessRunner.new(timeout: 0.5)
    runner.open({}) do |dir|
      ['sleep 20', 'puts "ok"; exit 1', 'puts "ok"; warn "diagnostic"', ''].each do |code|
        assert_raises(Types::Unavailable) { runner.run(dir, RbConfig.ruby, '-e', code) }
      end
      assert_equal 4, runner.starts
    end
    assert_raises(Types::Unavailable) { runner.open('../x.rb' => '') { flunk } }
  end

  def test_overlay_and_validation_detect_edits_during_a_run
    Dir.mktmpdir do |dir|
      Dir.chdir(dir) do
        File.write('session.rb', SESSION)
        File.write('untracked.rb', '')
        workspace = Types::Workspace.new
        workspace.directory('session.rb' => SESSION)
        left, right = workspace.versions('session.rb', SESSION, SESSION.delete('&'))
        assert_equal SESSION, left.files['session.rb']
        assert_equal SESSION.delete('&'), right.files['session.rb']
        workspace.staging('untracked.rb' => ['', 'Session.new(nil)']) do
          a, b = workspace.versions('session.rb', SESSION, SESSION.delete('&'))
          assert_equal '', a.files['untracked.rb']
          assert_equal 'Session.new(nil)', b.files['untracked.rb']
          refute_equal right.id, b.id
        end
        workspace.check!
        File.write('untracked.rb', 'Session.new(nil)')
        assert_raises(Queneau::Error) { workspace.check! }
      end
    end
  end
end
