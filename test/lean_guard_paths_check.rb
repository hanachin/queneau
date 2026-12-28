# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/conditions'
require_relative '../tool/cop_audit/guard_matrix'
require_relative '../tool/flow_check/mri/guard_paths'
require_relative '../tool/flow_check/mri/receiver_fixtures'

class LeanGuardPathsTest < Minitest::Test
  BINARY = File.expand_path('../tool/flow_check/.lake/build/bin/flow-check', __dir__).freeze

  def test_fixed_guard_pairs_distinguish_a_nil_return_from_a_copy
    rows = []
    CopAudit::GuardMatrix.run(BINARY, indices: [146, 434]) do |row|
      rows << row if row[:use] == :condition
    end
    call, copy = rows
    assert_equal([146, 434], rows.map { |row| row[:index] })
    rows.each do |row|
      assert_equal [false, true], row.values_at(:safe, :all)
      assert_equal 288, row.fetch(:runs)
    end
    assert_nil call[:with_preserved_stack]
    assert_equal ['prism_guards'] * 2, copy.values_at(:matched_by, :with_preserved_stack)
    assert_equal 0, copy.fetch(:differences)
    assert_equal([0, 32, 32], call.fetch(:profiles).values.map { |part| part[:differences] })
    first = call.fetch(:first)
    assert_equal :first_nil, first[:profile]
    assert_equal [1, 2], first[:calls]
    assert_equal [[:returned, 0], [:returned, 42]], first.values_at(:before, :after).map(&:first)
    assert_equal [:raised, 'TypeError'], call.dig(:profiles, :always_nil, :first, :after, 0)
  end

  def test_a_second_call_can_reassign_the_receiver_to_nil
    rows = []
    CopAudit::GuardMatrix.run(BINARY, indices: [1010, 1019, 1037, 1040], profiles: [:second_nil]) do |row|
      rows << row if row[:use] == :condition
    end
    assert_equal 4, rows.size
    rows.each do |row|
      assert_equal [false, true], row.values_at(:safe, :all)
      assert_nil row[:with_preserved_stack]
      assert_equal 64, row[:differences]
      assert_equal [2, 3], row.dig(:first, :calls)
      assert_equal [:returned, 0], row.dig(:first, :before, 0)
      assert_equal [:returned, 42], row.dig(:first, :after, 0)
    end
  end

  def with_checker(*assume)
    checker = Queneau::Lean::Checker.new(BINARY, assume: assume)
    yield checker
    checker.finish!
  ensure
    checker&.close
  end

  def packet(body, after = body.gsub('&.', '.'))
    left, right = [body, after].map { |text| "def f(x,a,b); #{text}; end" }
    Queneau::Lean::Candidate.new(left, 'a.rb', **CopAudit::Conditions::POLICY).compare(right)
  end

  def test_facts_of_a_value_survive_a_write_but_a_stale_link_does_not
    with_checker do |checker|
      ['(x = false)&.name', 'if x; (y=x)&.name; end', '(y = x = 42)&.name'].each do |text|
        assert_equal 'prism_guards', checker.compare(packet(text)).matched_by, text
      end
      ['(x = nil)&.name', 'if x; (x=nil)&.name; end', 'if x; x=nil; x&.name; end',
       'if x; audit; x&.name; end', 'if x; audit { x=nil }; x&.name; end',
       'begin; x&.name; rescue; x=nil; retry; end'].each do |text|
        assert_equal 'ISeq', checker.compare(packet(text)).reason, text
      end
    end
  end

  def test_a_branch_on_a_copy_constrains_each_slot_still_holding_the_same_value
    with_checker do |checker|
      [
        'if (y=x); x&.name; end',
        'if (y=x); y=nil; x&.name; end',
        'if (x=a); x=nil; a&.name; end',
        'z=x; if (y=x); z&.name; end',
        'if (a=b=x); x&.name; end',
        'a=b=x; if x; a&.name; end',
        'y=x; a=y; y=nil; if a; x&.name; end',
        'y=x; x=x; if y; x&.name; end'
      ].each do |body|
        pair = packet(body)
        assert_equal 'prism_guards', checker.compare(pair).matched_by, body
        assert_equal 'truthy', checker.guard_paths(pair).fetch(0)['value'], body
      end
    end
  end

  def test_a_retained_block_only_contributes_the_result_actually_tested_after_it
    with_checker do |checker|
      guarded = packet('if (y=lookup(x) { :missing }); y&.name; end')
      assert_equal 'prism_guards', checker.compare(guarded).matched_by
      assert_equal(['truthy'], checker.guard_paths(guarded).map { |row| row.fetch('value') })
      [
        'if (y=lookup(x) { :missing }); y=nil; y&.name; end',
        'if (y=lookup(x) { :missing }); audit; y&.name; end',
        'if (y=lookup(x) { x }); y&.name; end',
        'if (y=lookup(x) { return nil }); y&.name; end',
        'if (y=lookup(x) { break nil }); y&.name; end',
        'if (y=lookup(x) { |id| id }); y&.name; end',
        'if (y=lookup(x) { audit { :missing } }); y&.name; end',
        'if (y=lookup(x) { :missing }); lookup(x) { :missing }&.name; end',
        'if x; x&.respond_to?(lookup(a) { :missing }); end',
        'if x; lookup(a) { :missing }; x&.name; end'
      ].each do |body|
        pair = packet(body)
        assert_equal 'ISeq', checker.compare(pair).reason, body
        assert_nil checker.guard_paths(pair), body
      end
    end
  end

  def test_a_replaced_slot_or_an_unknown_resume_cannot_reuse_an_old_value
    with_checker('preserved-stack') do |checker|
      [
        'y=x; x=nil; if y; x&.name; end',
        'y=x; y=nil; if x; y&.name; end',
        'y=x; y=a; if y; x&.name; end',
        'y=x; x=a; if y; x&.name; end',
        'y=x; y=a; if x; y&.name; end',
        'y=x; if a; x=nil; end; if y; x&.name; end',
        'y=x; if a; y=nil; end; if x; y&.name; end',
        'if (y=x); x=nil; x&.name; end',
        'if (y=x); audit; x&.name; end',
        'if (y=x); audit { x=nil }; x&.name; end',
        'if (y=x); begin; x&.name; again; rescue; x=nil; retry; end; end'
      ].each do |body|
        pair = packet(body)
        assert_equal 'ISeq', checker.compare(pair).reason, body
        assert_nil checker.guard_paths(pair, preserve: true), body
      end
    end
  end

  def test_discard_only_a_provably_impossible_branch
    with_checker do |checker|
      {
        'if (y=x); x=y if x; x&.name; end' => %w[fall-through-only truthy],
        'x=false; (x ? nil : 1)&.name' => %w[taken-only false],
        'x=nil; (x ? nil : 1)&.name' => %w[taken-only nil]
      }.each do |body, expected|
        pair = packet(body)
        assert_equal 'prism_guards', checker.compare(pair).matched_by, body
        proof = checker.guard_paths(pair)
        assert_includes(proof.map { |fact| fact.values_at('change', 'value') }, expected, body)
      end
      ['(x ? nil : 1)&.name', 'x=false; (x ? 1 : nil)&.name',
       'x=false; audit; (x ? nil : 1)&.name', 'if y; x=y if x; y&.name; end'].each do |body|
        assert_equal 'ISeq', checker.compare(packet(body)).reason, body
      end
    end
  end

  def test_jump_requires_stack_preservation_unless_a_later_test_reestablishes_the_fact
    text = 'y=x ? false : 1; y&.name'
    with_checker do |checker|
      assert_equal 'ISeq', checker.compare(packet(text)).reason
      assert_equal 'prism_guards', checker.compare(packet('y=x ? a : b; y&.name if y')).matched_by
    end
    with_checker('preserved-stack') do |checker|
      [text, '(x ? false : 1)&.name', 'v=x ? "ok" : 1; v&.name'].each do |expr|
        assert_equal 'prism_preserved_stack', checker.compare(packet(expr)).matched_by, expr
      end
      ['y=x ? nil : 1; y&.name', 'y=x ? false : nil; y&.name',
       'if x; y=false; else; y=1; end; y&.name',
       'if x; audit; x&.name; end', 'if x; audit { x=nil }; x&.name; end',
       'begin; x&.name; rescue; x=nil; retry; end'].each do |expr|
        assert_equal 'ISeq', checker.compare(packet(expr)).reason, expr
      end
    end
  end

  def test_evidence_links_a_branch_to_the_right_stack_value
    with_checker do |checker|
      simple = packet('x&.name if x')
      assert_equal 'prism_guards', checker.compare(simple).matched_by
      fact = checker.guard_paths(simple).fetch(0)
      assert_equal [1, 6, 'stack', 'truthy'], fact.values_at('record', 'pcBefore', 'subject', 'value')
      assert_equal([0, 2, 4], fact.fetch('path').map { |entry| entry['pc'] })
      assert_equal 'fall-through', fact.dig('path', 1, 'edge')
      assert_equal([2, nil, 2], fact.fetch('path').map { |entry| entry['slot'] })
      copied = checker.guard_paths(packet('if x; y=x; y&.name; end')).fetch(0)
      assert_equal([3, nil, 3, 0, 0], copied.fetch('path').map { |entry| entry['slot'] })
      assert_equal(%w[getlocal_WC_0 branchunless getlocal_WC_0 setlocal_WC_0 getlocal_WC_0],
                   copied.fetch('path').map { |entry| entry['op'] })
      assert_equal 'truthy', copied.fetch('value')
      assert_nil checker.guard_paths(packet('if x; audit; x&.name; end'))
      assert_equal 'ISeq', checker.compare(packet('if x; audit; x&.name; end')).reason
    end
  end

  def test_a_test_of_an_assignment_uses_the_actual_copy_not_the_return_type
    with_checker do |checker|
      ['if y = current_user; y&.name; end', 'if y = x; y&.name; end',
       'if y = current_user; z=y; z&.name; end'].each do |expr|
        pair = packet(expr)
        assert_equal 'prism_guards', checker.compare(pair).matched_by, expr
        fact = checker.guard_paths(pair).fetch(0)
        assert_equal 'truthy', fact['value']
        ops = fact.fetch('path').map { |hop| hop['op'] }
        assert_includes ops.each_cons(3).to_a, %w[dup setlocal_WC_0 branchunless]
      end
      ['if y = current_user; audit; y&.name; end', 'if y = x; y = nil; y&.name; end',
       'if x; y = a; y&.name; end', 'if y = current_user; current_user&.name; end'].each do |expr|
        assert_equal 'ISeq', checker.compare(packet(expr)).reason, expr
      end
    end
  end

  def test_both_edges_reach_the_same_guard_at_the_join
    with_checker('preserved-stack') do |checker|
      guarded = packet('y=x ? a : b; y&.name if y')
      assert_equal 'prism_guards', checker.compare(guarded).matched_by
      assert_equal(%w[truthy truthy], checker.guard_paths(guarded).map { |entry| entry['value'] })
      direct = packet('y=x ? false : 1; y&.name')
      assert_nil checker.guard_paths(direct)
      paths = checker.guard_paths(direct, preserve: true)
      assert_equal([13, 13], paths.map { |entry| entry['pcBefore'] })
      assert_equal(%w[truthy non-nil], paths.map { |entry| entry['value'] })
      assert_equal([0, 2, 8, 9, 11], paths[0].fetch('path').map { |entry| entry['pc'] })
      assert_equal([0, 2, 4, 6, 9, 11], paths[1].fetch('path').map { |entry| entry['pc'] })
      assert_equal 'non-nil', paths.dig(1, 'path', 3, 'top')
      assert_nil checker.guard_paths(packet('y=x ? nil : 1; y&.name'), preserve: true)
    end
  end

  def test_actual_instrumented_programs_use_the_intended_proof
    expected = { GuardPaths::INTERNAL => 'prism_guards', GuardPaths::SUSPENDED => 'prism_preserved_stack',
                 GuardPaths::HOLD => 'ISeq' }
    with_checker('preserved-stack') do |checker|
      expected.each do |forms, outcome|
        forms.each_value do |expression|
          left, right = [0, 1].map { |i| GuardPaths.source(expression, i) }
          pair = Queneau::Lean::Candidate.new(left, GuardPaths::PATH, **CopAudit::Conditions::POLICY).compare(right)
          result = checker.compare(pair)
          assert_equal outcome, result.reason || result.matched_by, expression
        end
      end
    end
  end
end

class LeanGuardCommandsTest < RepoTest
  LEAN = "--lean=#{LeanGuardPathsTest::BINARY}".freeze
  FLAGS = [LEAN, '--sources=iseq,flow,guards', '--only', 'Lint/RedundantSafeNavigation'].freeze
  EXTRA = '--assume=preserved-stack'
  EXPR = <<~RUBY
    def test(x)
      y = x ? false : 1
      work if y&.respond_to?(:work)
    end
  RUBY

  def test_real_correction_uses_the_stack_condition_and_verification_checks_it_again
    project({ 'a.rb' => EXPR }) do
      cli(*FLAGS)
      assert_equal EXPR, File.read('a.rb')
      decisions = cli(*FLAGS, EXTRA, '--commit', '-j2')
      assert_equal EXPR.delete('&'), File.read('a.rb')
      assert_equal 'prism_preserved_stack', decisions.find { |row| row[:matched_by] }[:matched_by]
      assert_equal 'verified', cli(LEAN, EXTRA, '--verify=cop', 'HEAD^..HEAD').first[:event]
      assert_includes cli(LEAN, '--sources=iseq,flow,guards', '--verify=cop', 'HEAD^..HEAD', exit_code: 2), 'ISeq'
    end
  end

  def test_a_write_uses_no_extra_condition
    text = "def f; work if (y = false)&.respond_to?(:work); end\n"
    project({ 'a.rb' => text }) do
      rows = cli(*FLAGS)
      assert_equal text.delete('&'), File.read('a.rb')
      assert_equal 'prism_guards', rows.find { |row| row[:matched_by] }[:matched_by]
    end
  end

  def test_the_explanation_reads_the_source_after_branching_on_the_copy
    source = CopAudit::GuardCases.source(434, :condition)
    project({ 'copy.rb' => source, 'call.rb' => CopAudit::GuardCases.source(146, :condition) }) do
      rows = cli(*FLAGS, '--preview', '--explain', '-j2')
             .select { |row| row[:event] == 'decision' && row[:pass] == 1 }.to_h { |row| [row[:path], row] }
      assert_equal 'prism_guards', rows.fetch('copy.rb')[:matched_by]
      proof = rows['copy.rb'].dig(:explanation, 0, :proof)
      assert_equal 'internal', proof[:kind]
      refute proof.key?(:assume)
      fact = proof.fetch(:paths).fetch(0)
      assert_equal [16, 16, 'truthy'], fact.values_at(:pcBefore, :pcAfter, :value)
      route = fact.fetch(:path).last(5)
      assert_equal([7, 9, 10, 12, 14], route.map { |step| step[:pc] })
      assert_equal(%w[getlocal_WC_0 dup setlocal_WC_0 branchunless getlocal_WC_0], route.map { |step| step[:op] })
      assert_equal([1, nil, 0, nil, 1], route.map { |step| step[:slot] })
      assert_equal 'fall-through', route[3][:edge]
      assert_equal 'held', rows.fetch('call.rb')[:status]
      assert_equal source, File.read('copy.rb')
    end
  end

  def test_a_receiver_evaluated_before_the_argument_differs_from_a_later_read
    codes = %i[receiver reread].to_h do |kind|
      [kind, [0, 1].map { |side| GuardPaths.source(GuardPaths::FORMS.fetch(kind), side) }]
    end
    project({ 'first.rb' => codes[:receiver].first, 'later.rb' => codes[:reread].first }) do
      events = cli(*FLAGS, '--explain', '-j2')
      rows = events.select { |r| r[:event] == 'decision' && r[:pass] == 1 }.to_h { |r| [r[:path], r] }
      assert_equal true, rows.fetch('first.rb')[:unsafe]
      assert_equal true, rows.fetch('later.rb')[:unsafe]
      assert_equal 'prism_guards', rows['first.rb'][:matched_by]
      fact = rows['first.rb'].dig(:explanation, 0, :proof, :paths, 0)
      assert_equal [13, 'truthy'], fact.values_at(:pcBefore, :value)
      assert_equal 'held', rows['later.rb'][:status]
      assert_equal 'ISeq', rows['later.rb'][:reason]
      assert_equal codes[:receiver].last, File.read('first.rb')
      assert_equal codes[:reread].first, File.read('later.rb')
    end
  end
end

class LeanReceiverGuardsTest < RepoTest
  FLAGS = LeanGuardCommandsTest::FLAGS
  SYNC = '--assume=sync-yield:audit'
  OTHER = '--assume=sync-yield:other'
  MATCH = 'prism_block_guards'

  def test_only_the_synchronous_call_preserves_the_proof_for_the_already_read_receiver
    files = ReceiverFixtures::FORMS.keys.to_h { |form| ["#{form}.rb", ReceiverFixtures.source(form)] }
    project(files) do
      [[], [OTHER], ['--assume=preserved-stack']].each do |args|
        assert_equal 0, cli(*FLAGS, *args, '--preview', '-j2').last.fetch(:changed)
      end
      decisions = cli(*FLAGS, SYNC, OTHER, '--explain', '--preview', '-j2')
                  .select { |r| r[:event] == 'decision' && r[:pass] == 1 }.to_h { |r| [r[:path], r] }
      ReceiverFixtures::FORMS.each_key do |form|
        row = decisions.fetch("#{form}.rb")
        assert row[:unsafe], form
        if ReceiverFixtures::ACCEPT.include?(form)
          assert_equal MATCH, row[:matched_by]
          check_explanation(row, form)
        else
          assert_equal 'held', row[:status], form
        end
      end
      files.each { |file, source| assert_equal source, File.read(file) }
    end
  end

  def test_each_commit_mode_checks_the_parent_and_child_from_the_selected_revisions
    %w[cop all].each do |mode|
      files = %i[break simple reread].to_h { |form| ["#{form}.rb", ReceiverFixtures.source(form)] }
      project(files) do
        report = cli(*FLAGS, SYNC, '--explain', "--commit=#{mode}", '-j2')
        assert_equal 1, report.last.fetch(:commits)
        %i[break simple].each do |form|
          assert_equal ReceiverFixtures.source(form, after: true), File.read("#{form}.rb")
        end
        assert_equal files.fetch('reread.rb'), File.read('reread.rb')
        verify = [FLAGS.first, FLAGS[1], "--verify=#{mode}", '--explain', 'HEAD~1..HEAD']
        assert_includes cli(*verify, OTHER, exit_code: 2), 'verification failed'
        assert_includes cli(*verify, exit_code: 2), 'verification failed'
        assert_equal({ 'break.rb': MATCH, 'simple.rb': MATCH }, cli(*verify, SYNC).first[:matched_by])
      end
    end
  end

  def test_cannot_change_the_block_or_use_the_wrong_parent
    before = ReceiverFixtures.source(:simple)
    after = ReceiverFixtures.source(:simple, after: true)
    # Each of these tests changes one instruction, capture, or surrounding
    # definition while keeping the removal of the guard identical.
    changes = [after.sub('x = nil', 'x = true'), after.sub('x = nil', 'y = nil'),
               after.sub(':itself', ':foo'), after.sub('audit', 'other'), after.sub('42', '43'),
               "#{after}def other; end\n"]
    pairs = changes.map { |candidate| [before, candidate] }
    ['|arg| x = nil', 'yield', 'return :itself'].each do |body|
      pairs << [before, after].map { |source| source.sub('x = nil', body) }
    end
    Queneau::VerificationPool.open(1, lean: LeanGuardPathsTest::BINARY, assume: ['sync-yield:audit']) do |pool|
      results = pool.map(pairs) do |(left, right), worker|
        verifier = worker.verifier(left, 'example.rb', sources: %w[iseq flow guards], parsers: %w[prism],
                                                       compare_line_numbers: true, compare_local_variable_names: true,
                                                       compare_vcall: true)
        verifier.compare(right).matched_by
      end
      assert_equal Array.new(pairs.size), results
    end
  end

  def test_a_saved_block_is_outside_the_synchronous_contract
    source = "def audit(&block); @later = block; :itself; end\n#{ReceiverFixtures.source(:simple)}"
    project({ 'deferred.rb' => source }) do
      # This definition violates the promise. The checker cannot infer
      # a synchronous dispatch from the sender or catch a false premise.
      assert_equal 0, cli(*FLAGS, '--preview', '-j1').last[:changed]
      rows = cli(*FLAGS, SYNC, '--preview', '--explain', '-j1')
      row = rows.find { |event| event[:matched_by] == MATCH }
      proof = row.dig(:explanation, 0, :proof)
      assert_equal ['conditional', ['sync-yield:audit']], proof.values_at(:kind, :assume)
      assert_equal source, File.read('deferred.rb')
    end
  end

  private

  def check_explanation(row, form)
    proof = row.dig(:explanation, 0, :proof)
    assert_equal ['conditional', 'block-guards', ['sync-yield:audit']], proof.values_at(:kind, :source, :assume)
    site = proof.fetch(:sites).fetch(0)
    assert_equal [1, 'audit', 2, 0, 4], site.values_at(:record, :subject, :child, :argc, :flags)
    assert_equal [10, 7, 13, 10], site.values_at(:pcBefore, :pcAfter, :resumeBefore, :resumeAfter)
    assert_equal ['sync-yield:audit'], site[:requires]
    assert_equal ['x', 0], site[:captures].first.values_at(:name, :slot)
    assert_equal true, site[:catchesBreak] if form == :break
    assert_equal false, site[:catchesBreak] if form == :simple
    assert_equal 'truthy', site.dig(:facts, 0, :value)
  end
end
