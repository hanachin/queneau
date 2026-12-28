# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/conditions'
require_relative '../tool/cop_audit/guard_matrix'
require_relative '../tool/flow_check/mri/guard_paths'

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
      assert_nil row[:with_preserved_stack]
    end
    assert_equal 0, copy.fetch(:differences)
    assert_equal([0, 32, 32], call.fetch(:profiles).values.map { |part| part[:differences] })
    first = call.fetch(:first)
    assert_equal :first_nil, first[:profile]
    assert_equal [1, 2], first[:calls]
    assert_equal [[:returned, 0], [:returned, 42]], first.values_at(:before, :after).map(&:first)
    assert_equal [:raised, 'TypeError'], call.dig(:profiles, :always_nil, :first, :after, 0)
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

  def test_facts_of_a_value_survive_a_write_but_aliases_do_not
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
