# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/experiments/site_inventory'
require_relative '../tool/flow_check/mri/composed_calls'
require_relative '../tool/flow_check/mri/mixed_frames'
require_relative '../tool/flow_check/mri/order_fixture'
require_relative '../tool/flow_check/mri/return_interrupt'
require_relative '../tool/flow_check/mri/scoped_polls'

class LeanComposedTest < RepoTest
  BIN = SiteInventory::CHECKER
  RULE = 'numeric-predicates'
  PATH = 'example.rb'
  SOURCE = <<~RUBY
    def split(a, b)
      a, b = b.divmod(a)
      return a, b
    end

    def empty(xs)
      n = xs.length
      n == 0
    end
  RUBY
  TARGET = SOURCE.sub('return a, b', '[a, b]').sub('n == 0', 'n.zero?').freeze
  OPTIONS = ["--lean=#{BIN}", '--sources=iseq,flow,guards', '--explain'].freeze
  ONLY = '--only=Style/NumericPredicate,Style/RedundantReturn'

  def test_the_instrumented_pair_preserves_the_handler_for_every_return
    before = ComposedCalls::SOURCE
    after = ComposedCalls::FINAL
    ok, wrong, caught = check([[before, after], [before, after.sub('retry', 'lost')],
                               [before + ReturnInterrupt::BEFORE, after + ReturnInterrupt::AFTER]])
    assert_equal 'prism_composed', ok[:matched_by]
    assert_equal [RULE], ok.dig(:proof, :assume)
    assert_equal ['numeric-result'], ok.dig(:proof, :sites, 0, :assigned_number, :assumes)
    assert_equal 'held', wrong[:status]
    assert_equal 'held', caught[:status]
  end

  def test_rejects_changes_outside_the_checked_operations
    bad = [TARGET.sub('a, b]', 'b, a]'), TARGET.sub('divmod(a)', 'divmod(b)'),
           TARGET.sub('xs.length', 'xs.size'), TARGET.sub('n.zero?', 'n.positive?'),
           TARGET.sub('def empty(xs)', 'def empty(xs = [])'), TARGET.sub('def split', 'def other'),
           TARGET.sub('n.zero?', 'nil'), "#{TARGET}warn :new\n"]
    reads = ['def other(n) = n == 0', 'def other(xs) = xs.n == 0',
             'def other(xs); n = xs.count; n == 0; end',
             'def other(xs); n = xs.size; xs.each { n = nil }; n == 0; end']
    mixed = reads.map { |src| [SOURCE + src, TARGET + src.sub('n == 0', 'n.zero?')] }
    rejected = bad.map { |after| [SOURCE, after] } + mixed
    assert_equal ['held'], check(rejected).map { |row| row[:status] }.uniq
    assert_equal(['held'], check([[SOURCE, TARGET]], sources: %w[iseq flow]).map { |row| row[:status] })
    assert_equal(['held'], check([[SOURCE, TARGET]], sources: ['iseq']).map { |row| row[:status] })
  end

  def test_both_git_modes_recompute_the_same_final_proof
    trees = %w[all cop].map do |mode|
      project({ PATH => SOURCE }) do
        start = git('rev-parse', 'HEAD')
        flags = [*OPTIONS, "--assume=#{RULE}", '-j2']
        made = cli(*flags, ONLY, "--commit=#{mode}").last
        assert_equal(mode == 'all' ? 1 : 2, made[:commits])
        assert_equal TARGET, File.read(PATH)
        span = "#{start}..HEAD"
        verified = cli(*flags, '--verify=all', span).fetch(0)
        assert_equal 'verified', verified[:event]
        assert_equal made[:commits], cli(*flags, '--verify=cop', span).length
        proof = verified.fetch(:explanation)
        assert_equal made[:explanation], proof if mode == 'all'
        assert_equal 'prism_composed', proof.fetch(PATH.to_sym).first[:matched_by]
        assert_includes cli(*OPTIONS, '--verify=all', span, exit_code: 2), 'verification failed'
        File.write(PATH, TARGET.sub('divmod(a)', 'divmod(b)'))
        git('commit', '-qam', 'change the input of another method')
        assert_includes cli(*flags, '--verify=all', span, exit_code: 2), 'verification failed'
        File.write(PATH, TARGET)
        git('commit', '-qam', 'restore the original input')
        assert_equal proof, cli(*flags, '--verify=all', span).first.fetch(:explanation)
        assert_includes cli(*flags, '--verify=cop', span, exit_code: 2), 'verification failed'
        [made[:tree], proof]
      end
    end
    assert_equal trees.first, trees.last
  end

  def test_scope_is_rechecked_on_both_sides_of_the_combination
    grant = "block-number:#{PATH}:run:xs.each_with_index:2:i"
    a = 'def run(xs); xs.each_with_index { |item, i| i == 0 }; end'
    b = a.sub('i == 0', 'i.zero?')
    left = SOURCE + a
    right = TARGET + b
    proof = check([[left, right]], assume: [RULE, grant]).first.fetch(:proof)
    assert_equal 'conditional', proof[:kind]
    assert_equal [RULE, grant], proof[:assume]
    assert_equal(1, proof[:sites].count { |r| r[:block_number] })
    assert_equal(1, proof[:sites].count { |r| r[:assigned_number] })
    assert_equal 'held', check([[left, right]]).first[:status]
    wrong = grant.sub(':2:i', ':1:i')
    assert_equal 'held', check([[left, right]], assume: [RULE, wrong]).first[:status]
    pair = [left + "; #{a.sub('run', 'extra')}", right + "; #{b.sub('run', 'extra')}"]
    assert_equal 'held', check([pair], assume: [RULE, grant]).first[:status]
  end

  def test_separated_operations_in_a_body_are_checked_at_the_original_addresses
    left = <<~RUBY
      def one(xs)
        xs.size > 0
      end

      def two(xs)
        n = xs.length
        flag = n == 0
        audit(flag)
        return n, flag
      end
    RUBY
    right = left.sub('size > 0', 'size.positive?').sub('n == 0', 'n.zero?').sub('return n, flag', '[n, flag]')
    results = check([[left, right], [left, right.sub('audit(flag)', 'audit(n)')],
                     [left, right.sub('[n, flag]', '[flag, n]')], [left, right.sub('length', 'weight')]])
    assert_equal(%w[matched held held held], results.map { |row| row[:status] })
    proof = results.first.fetch(:proof)
    assert_equal [RULE], proof[:assume]
    assert_equal([[1, 128], [2, 128], [2, 8]], proof[:sites].map { |r| r.values_at(:record, :rule) })
    _, numeric, tail = proof[:sites]
    %i[before after].each { |side| assert_operator numeric[side].last, :<, tail[side].first }
    refute_equal tail[:pcBefore], tail[:pcAfter]
    # Keeping the first method unchanged must not disable the same proof.
    single = check([[left, right.sub('size.positive?', 'size > 0')]]).first
    assert_equal 'prism_composed', single[:matched_by]
    assert_equal [numeric, tail], single.dig(:proof, :sites)
  end

  # The subrange after RaiseArgs and through YodaCondition in time.rb
  # changes the order test and the return in just Time.apply_offset.
  def test_order_and_return_are_verified_in_a_single_method
    left = <<~RUBY
      def offset(mon, day)
        mon += 1
        mon = 1 if 12 < mon
        return mon, day
      end
    RUBY
    right = left.sub('12 < mon', 'mon > 12').sub('return mon, day', '[mon, day]')
    law = 'integer-order:mon'
    cases = [right, right.sub('> 12', '>= 12'), right.sub('[mon, day]', '[day, mon]'),
             right.sub('mon = 1', 'mon = 0'), right.sub('mon += 1', 'mon += 2')]
    ok, *invalid = check(cases.map { |target| [left, target] }, assume: [law])
    assert_equal 'prism_composed', ok[:matched_by]
    assert_equal [law], ok.dig(:proof, :assume)
    assert_equal ['held'], invalid.map { |row| row[:status] }.uniq
    assert_equal 'held', check([[left, right]], assume: ['integer-order:day']).first[:status]
    order, tail = ok.dig(:proof, :sites)
    assert_equal order[:record], tail[:record]
    assert_equal [law], order[:requires]
    assert_empty tail[:requires]
    %i[before after].each { |side| assert_operator order[side].last, :<, tail[side].first }
    project({ PATH => left }) do
      flags = [*OPTIONS, "--assume=#{law}", '-j1']
      made = cli(*flags, '--only=Style/RedundantReturn,Style/YodaCondition', '--commit=all').last
      assert_equal 1, made[:commits]
      assert_equal right, File.read(PATH)
      checked = cli(*flags, '--verify=all', 'HEAD^..HEAD').first
      assert_equal made[:explanation], checked[:explanation]
      assert_equal ok, checked.dig(:explanation, PATH.to_sym, 0)
      assert_includes cli(*OPTIONS, '--verify=all', 'HEAD^..HEAD', exit_code: 2), 'verification failed'
    end
  end

  def test_overlapping_rules_share_one_result_and_the_original_handler
    pair = [OrderedPredicate::SOURCE, OrderedPredicate::TARGET]
    terms = OrderedPredicate::LAWS
    row = check([pair], assume: [*terms, 'integer-order:current', 'number:length']).first
    assert_equal 'prism_combined', row[:matched_by]
    assert_equal terms, row.dig(:proof, :assume)
    sites = row.dig(:proof, :sites)
    assert_equal 1, sites.length
    site = sites.first
    assert_equal terms, site[:requires]
    assert_equal 'length', site[:subject]
    assert_equal [5], site[:active]
    assert_equal [[39, 38]], site[:resume]
    assert_equal({ comparison: '<', intermediate: '>', literal: 0, predicate: 'positive?', producer_pc: [10, 9] },
                 site[:order_test])
    SiteInventory.inspect_pairs(terms) { |batch| batch.add(PATH, row) { |i| pair[i] } }
    refute_nil row[:file_entry]
    claim = row.dig(:bodies, 0, :entry, :claims, 0)
    assert_equal 'Site.Exec.Stack.Integers.orderTest', claim[:theorem]
    assert_equal %w[< > positive?], claim.values_at(:comparison, :flipped, :predicate)
    assert_equal %w[putself getlocal_WC_0 send send], claim[:protected]
    assert_empty claim[:entry_slots]
    invalid = [pair.last.sub('current(xs)', 'current(self)'), pair.last.sub('record(:exit)', 'record(:other)'),
               pair.last.sub('one(self)', 'one'), pair.last.sub("retry\n", "work\n")]
    assert_equal ['held'], check(invalid.map { |text| [pair.first, text] }, assume: terms).map { |r| r[:status] }.uniq
  end

  def test_exchanged_predicates_use_the_same_proof_with_or_without_a_middle_commit
    before = "def given?(arguments)\n  0 < arguments.length\nend\n"
    after = before.sub('0 < arguments.length', 'arguments.length.positive?')
    terms = OrderedPredicate::LAWS
    flags = [*OPTIONS, "--assume=#{terms.join(',')}", '-j1']
    steps = %w[Style/YodaCondition Style/NumericPredicate]
    results = %w[all cop separate].map do |mode|
      project({ PATH => before }) do
        start = git('rev-parse', 'HEAD')
        if mode == 'separate'
          steps.each { |cop| cli(*flags, "--only=#{cop}", '--commit=cop') }
        else
          cli(*flags, "--only=#{steps.join(',')}", "--commit=#{mode}")
        end
        assert_equal after, File.read(PATH)
        span = "#{start}..HEAD"
        parents = cli(*flags, '--verify=cop', span)
        expected = mode == 'separate' ? %w[prism_numeric_predicates prism_integer_order] : %w[prism_combined]
        assert_equal(expected, parents.map { |row| row.dig(:matched_by, PATH.to_sym) })
        verification = cli(*flags, '--verify=all', span).first
        assert_equal 'prism_combined', verification.dig(:matched_by, PATH.to_sym)
        terms.each do |term|
          assert_includes cli(*OPTIONS, "--assume=#{term}", '--verify=all', span, exit_code: 2), 'verification failed'
        end
        tree = git('rev-parse', 'HEAD^{tree}')
        File.write(PATH, after.sub('positive?', 'negative?'))
        git('commit', '-qam', 'Fix Style/NumericPredicate')
        assert_includes cli(*flags, '--verify=all', span, exit_code: 2), 'verification failed'
        [tree, verification[:explanation]]
      end
    end
    assert_equal 1, results.uniq.size
  end

  def test_the_local_order_contract_can_verify_endpoints_but_cannot_be_borrowed_from_a_parent
    before = "def invalid?(sec)\n  0 > sec\nend\n"
    after = before.sub('0 > sec', 'sec.negative?')
    flags = [*OPTIONS, '--assume=numeric-predicates,integer-order:sec', '-j1']
    only = '--only=Style/NumericPredicate,Style/YodaCondition'
    rows = %w[cop all separate].map do |mode|
      project({ PATH => before }) do
        base = git('rev-parse', 'HEAD')
        if mode == 'separate'
          cli(*flags, '--only=Style/YodaCondition', '--commit=cop')
          middle = before.sub('0 > sec', 'sec < 0')
          assert_equal middle, File.read(PATH)
          cli(*flags, '--only=Style/NumericPredicate', '--commit=cop')
          assert_equal middle, File.read(PATH)
          cli(*OPTIONS, '--assume=numeric-predicates,number:sec', '--only=Style/NumericPredicate', '--commit=cop')
          range = "#{base}..HEAD"
          assert_includes cli(*flags, '--verify=cop', range, exit_code: 2), 'verification failed'
          both = [*OPTIONS, '--assume=numeric-predicates,integer-order:sec,number:sec']
          assert_equal 2, cli(*both, '--verify=cop', range).length
        else
          made = cli(*flags, only, "--commit=#{mode}").last
          assert_equal 1, made[:commits]
          range = "#{base}..HEAD"
          assert_equal 1, cli(*flags, '--verify=cop', range).length
        end
        assert_equal after, File.read(PATH)
        result = cli(*flags, '--verify=all', range).first
        proof = result.dig(:explanation, PATH.to_sym, 0, :proof)
        assert_equal %w[numeric-predicates integer-order:sec], proof[:assume]
        assert_equal proof[:assume], proof.dig(:sites, 0, :requires)
        assert_empty git('status', '--porcelain')
        [git('rev-parse', 'HEAD^{tree}'), proof]
      end
    end
    assert_equal 1, rows.uniq.size
  end

  def test_a_second_family_and_the_guard_are_verified_independently
    pair = ["#{SOURCE}def b(h) = h.has_key?(:a)", "#{TARGET}def b(h) = h.key?(:a)"]
    grants = [RULE, 'hash-key-alias']
    row = check([pair], assume: grants).first
    assert_equal 'prism_composed', row[:matched_by]
    assert_equal([[], [RULE], ['hash-key-alias']], row.dig(:proof, :sites).map { |s| s[:requires] })
    grants.each { |term| assert_equal 'held', check([pair], assume: [term]).first[:status] }
    SiteInventory.inspect_pairs(grants) { |batch| batch.add(PATH, row) { |i| pair[i] } }
    assert_equal 'Site.Exec.Stack.Composed.binary', row[:conditional]
    assert_equal 'Site.Exec.Stack.Composed.file', row.dig(:file_entry, :theorem)
    assert_equal ['Site.Exec.Stack.Composed.entry'], row[:bodies].map { |r| r.dig(:entry, :theorem) }.uniq
    assert_includes row[:observes], 'poll-inputs'
    assert_equal([%w[guards], %w[numeric-predicates], %w[hash-key-alias]], row[:bodies].map { |r| r[:rules] })
  end

  def test_a_flow_return_can_join_a_law_without_any_numeric_grant
    left = "def first(a, b); return a, b; end\n"
    right = left.sub('return a, b', '[a, b]')
    a = 'def has(h); h.has_key?(:k); end'
    b = a.sub('has_key?', 'key?')
    pair = [left + a, right + b]
    rows = check([[left, right], pair, [pair.first, pair.last.sub(':k', ':other')], pair],
                 assume: ['hash-key-alias'])
    assert_equal 'prism_flow', rows.first[:matched_by]
    assert_equal 'prism_composed', rows[1][:matched_by]
    assert_equal ['hash-key-alias'], rows[1].dig(:proof, :assume)
    assert_equal 'held', rows[2][:status]
    assert_equal rows[1], rows.last
    assert_equal 'held', check([pair]).first[:status]
  end

  def test_same_method_name_in_two_classes_does_not_identify_the_record
    before = "class A\n#{SOURCE}end\nclass B\n#{SOURCE}end\n"
    after = "class A\n#{TARGET}end\nclass B\n#{TARGET}end\n"
    corrupt = after.sub('b.divmod(a)', 'a.divmod(b)')
    good, bad = check([[before, after], [before, corrupt]])
    assert_equal 'prism_composed', good[:matched_by]
    sites = good.dig(:proof, :sites)
    assert_equal([8, 128, 8, 128], sites.map { |s| s[:rule] })
    assert_equal 4, sites.map { |s| s[:record] }.uniq.size
    assert_equal 'held', bad[:status]
  end

  def test_numeric_evidence_cannot_change_the_poll_policy_of_its_own_body
    left = 'def mixed(xs, x); x.run if x; n = xs.length; n == 0; end'
    right = left.sub('x.run if x', 'x&.run').sub('n == 0', 'n.zero?')
    # A separate, unchanged method must not make the overlap acceptable.
    bad = [left, right].map { |src| "def other; true; end\n#{src}" }
    # Even when another method also changes, both proofs must be disjoint.
    other = 'def extra(xs); a = xs.length; a == 0; end'
    mixed = ["#{left}\n#{other}", "#{right}\n#{other.sub('a == 0', 'a.zero?')}"]
    grants = ScopedPolls::RULES
    assert_equal(%w[held held], check([bad, mixed], assume: grants).map { |r| r[:status] })
    assert_equal 'prism_combined', check([bad], assume: [*grants, 'number:n']).first[:matched_by]
  end

  def test_projecting_a_branch_retains_the_other_methods_effects_and_polls
    left = ScopedPolls::SOURCE
    right = ScopedPolls::FINAL
    grants = ScopedPolls::RULES
    others = [right.sub('ready? || other', 'ready?'), right.sub('retry', 'raise'),
              right.sub('xs.length', 'xs.count'), right.sub('x&.run', 'x&.other'),
              right.sub('record(:ensure)', 'record(:lost)')]
    cases = [right, *others, right].map { |tip| [left, tip] }
    ok, *bad, again = check(cases, assume: grants)
    assert_equal 'prism_combined', ok[:matched_by]
    assert_equal grants, ok.dig(:proof, :assume)
    assert_equal ok, again
    assert_equal ['held'], bad.map { |r| r[:status] }.uniq
    SiteInventory.inspect_pairs(grants) { |batch| batch.add(PATH, ok) { |i| cases[0][i] } }
    assert_equal 'Site.Exec.Stack.ScopedPolls.binary', ok[:conditional]
    assert_equal 'Site.Exec.Stack.ScopedPolls.onlyPoll', ok[:poll_projection]
    assert_equal 'Site.Exec.Stack.ScopedPolls.file', ok.dig(:file_entry, :theorem)
    assert_includes ok[:observes], 'retained-poll-inputs'
    assert_equal [2], ok.dig(:file_entry, :quiet_at_entry).map { |row| row[:index] }.uniq
  end

  def test_git_recomputes_the_poll_locations_without_any_variable_name_grant
    left = "def safe(x)\n  x.run if x\nend\n\ndef size(xs)\n  n = xs.length\n  n == 0\nend\n"
    right = left.sub('x.run if x', 'x&.run').sub('n == 0', 'n.zero?')
    opts = [*OPTIONS, '-j1', "--assume=#{ScopedPolls::RULES.join(',')}"]
    only = '--only=Style/NumericPredicate,Style/SafeNavigation'
    histories = %w[cop all].map do |mode|
      project({ PATH => left }) do
        span = "#{git('rev-parse', 'HEAD')}..HEAD"
        made = cli(*opts, only, "--commit=#{mode}").last
        assert_equal right, File.read(PATH)
        assert_equal(mode == 'cop' ? 2 : 1, made[:commits])
        assert_equal made[:commits], cli(*opts, '--verify=cop', span).length
        result = cli(*opts, '--verify=all', span).first
        assert_equal made[:explanation], result[:explanation] if mode == 'all'
        assert_equal 'prism_combined', result.dig(:matched_by, PATH.to_sym)
        short = '--assume=numeric-predicates,non-false:local:x'
        assert_includes cli(*OPTIONS, short, '--verify=all', span, exit_code: 2), 'verification failed'
        [made[:tree], result[:explanation]]
      end
    end
    assert_equal histories.first, histories.last
  end

  # One move in a method, another in a block reading and writing
  # its parent. Both contracts belong to separate methods.
  def test_moves_share_a_stack_with_calls_aliases_and_assigned_number_evidence
    pair = [MixedFrames::SOURCE, MixedFrames::FINAL]
    grants = MixedFrames::LAWS
    row = check([pair], assume: grants).first
    assert_equal 'prism_composed', row[:matched_by]
    assert_equal grants, row.dig(:proof, :assume)
    number, output, local, outer = row.dig(:proof, :sites)
    assert_equal [RULE], number[:requires]
    assert_equal ['numeric-result'], number.dig(:assigned_number, :assumes)
    assert_equal 'length', number.dig(:assigned_number, :stores, 0, :subject)
    assert_equal [grants.last], output[:requires]
    assert_equal 4, row.dig(:proof, :sites).map { |s| s[:record] }.uniq.size
    assert_equal ['putnil', []], local.values_at(:producer, :requires)
    assert_equal ['getlocal_WC_1', []], outer.values_at(:producer, :requires)
    assert_equal local[:record], outer[:parent]
    assert_equal outer[:parent], outer.dig(:nextWrite, :record)
    assert_equal outer[:before].last, outer.dig(:nextWrite, :pcBefore)
    assert_equal outer[:after].last, outer.dig(:nextWrite, :pcAfter)
    assert_equal(%w[getlocal_WC_1 swap setlocal_WC_0], outer[:beforeOps].map { |op| op[:op] })
    assert_equal(%w[setlocal_WC_0 getlocal_WC_1], outer[:afterOps].map { |op| op[:op] })
    grants.each { |term| assert_equal 'held', check([pair], assume: [term]).first[:status] }
    assert_equal 'held', check([pair], assume: grants, sources: %w[iseq flow]).first[:status]

    SiteInventory.inspect_pairs(grants) { |batch| batch.add(PATH, row) { |i| pair.fetch(i) } }
    assert_equal 'Site.Exec.Frames.Mixed.Numbers.binary', row[:conditional]
    assert_equal 'Site.Exec.Frames.Mixed.Numbers.file', row.dig(:file_entry, :theorem)
    assert_equal ['Site.Exec.Frames.Mixed.entry'], row[:bodies].map { |b| b.dig(:entry, :theorem) }.uniq
    assert_equal(row.dig(:proof, :sites).map { |s| s[:record] }, row[:bodies].map { |b| b[:index] })
    assert_equal(%w[guards guards], row[:bodies].last(2).flat_map { |b| b[:rules] })
    assert_equal([[], []], row[:bodies].last(2).map { |b| b.dig(:on_each_visit, 0, :requires) })
    assert_includes row[:observes], 'retained-inputs'
    assert_includes row[:observes], 'poll-inputs'
    refute row.key?(:poll_projection)
  end

  def test_move_and_method_checks_do_not_share_permissions
    left = MixedFrames::SOURCE
    right = MixedFrames::FINAL
    wrong = [right.sub('val = rest', 'val = xs'), right.sub('has_arg = empty', 'xs = empty'),
             right.sub('val = rest', 'rest = val'), right.sub('record(:retry)', 'record(:again)'),
             right.sub("retry\n", "raise\n"), right.sub('xs = self', 'xs = nil'), right.sub('2.times', '3.times'),
             right.sub('visit(has_arg, val', 'visit(val, has_arg'), right.sub('old = $mixed_marker', 'old = $>'),
             right.sub('$mixed_marker = nil', '$mixed_marker = false'), right.sub('$DEFAULT_OUTPUT', '$stderr'),
             right.sub('n = xs.length', 'n = xs.size'), right.sub('n.zero?', 'n.negative?')]
    refute_includes wrong, right
    copies = ['def other(n) = n', 'def other(xs) = xs.n'].map do |other|
      [left + "#{other} == 0", right + "#{other}.zero?"]
    end
    # A hint about n in empty cannot apply to another method's n.
    copies << ["#{left}def other(xs); n = xs.count; n == 0; end",
               "#{right}def other(xs); n = xs.count; n.zero?; end"]
    copies << ["#{left}def reflect = binding", "#{right}def reflect = binding"]
    rows = check([*wrong.map { |dest| [left, dest] }, *copies, [left, right]], assume: MixedFrames::LAWS)
    assert_equal ['held'], rows[0...-1].map { |r| r[:status] }.uniq
    assert_equal 'prism_composed', rows.last[:matched_by]
  end

  def test_a_return_and_repeated_moves_in_one_method_use_no_contract
    f = 'def f(x, y); a,b=x,y; visit(a,b); c,d=a,b; return [c,d]; end'
    g = 'def f(x, y); a=x; b=y; visit(a,b); c=a; d=b; [c,d]; end'
    number = 'def negative(cb); cb.arity < 0; end'
    predicate = 'def negative(cb); cb.arity.negative?; end'
    pair = ["#{f}\n#{number}", "#{g}\n#{predicate}"]
    forward, reverse = check([pair, ["#{g}\n#{number}", "#{f}\n#{predicate}"]])
    [forward, reverse].each do |row|
      assert_equal 'prism_composed', row[:matched_by]
      sites = row.dig(:proof, :sites)
      assert_equal(%w[local-write local-write unreachable-tail], sites.first(3).map { |s| s[:change] })
      assert_equal([[], [], [], [RULE]], sites.map { |s| s[:requires] })
      assert_equal 1, sites.first(3).map { |s| s[:record] }.uniq.size
      refute_equal sites.first[:record], sites.last[:record]
      assert_equal 'arity', sites.last[:subject]
    end
    forward.dig(:proof, :sites).first(3).zip(reverse.dig(:proof, :sites)).each do |a, b|
      assert_equal a[:beforeOps], b[:afterOps]
      assert_equal a[:afterOps], b[:beforeOps]
    end
    SiteInventory.inspect_pairs([RULE]) { |batch| batch.add(PATH, forward) { |i| pair.fetch(i) } }
    assert_equal 'Site.Exec.Frames.Mixed.binary', forward[:conditional]
    assert_equal 'Site.Exec.Frames.Mixed.file', forward.dig(:file_entry, :theorem)
    assert_equal %w[guards guards guards], forward.dig(:bodies, 0, :rules)
    assert_equal 1, forward.dig(:bodies, 0, :terminal_pairs).length
  end

  def test_a_moved_write_keeps_the_slice_and_return_separate_in_another_method
    source = <<~RUBY
      def parse_arg(arg, s, m)
        return arg[s.length..-1], m
      end

      def copy(eq, rest)
        val = nil
        2.times do
          has_arg, val = eq, rest
          observe(has_arg, val)
        end
        val
      end
    RUBY
    edited = source.sub('return arg[s.length..-1], m', '[arg[s.length..], m]')
                   .sub('has_arg, val = eq, rest', 'has_arg = eq; val = rest')
    laws = ['endless-slice']
    good, *other = check([[source, edited], [source, edited.sub('length..', 'length..-2')],
                          [source, edited.sub('], m]', '], s]')], [source, edited.sub('val = rest', 'val = eq')]],
                         assume: laws)
    assert_equal 'prism_composed', good[:matched_by]
    assert_equal ['held'], other.map { |row| row[:status] }.uniq
    slice, exit_site, copy = good.dig(:proof, :sites)
    assert_equal([laws, [], []], good.dig(:proof, :sites).map { |site| site[:requires] })
    assert_equal %w[unreachable-tail local-write], [exit_site[:change], copy[:change]]
    assert_equal slice[:record], exit_site[:record]
    refute_equal copy[:record], exit_site[:record]
    assert_equal copy[:parent], copy.dig(:nextWrite, :record)
    %i[before after].each { |side| assert_operator slice[side].last, :<=, exit_site[side].first }
    assert_equal [exit_site[:pcBefore] + 1, exit_site[:pcAfter] + 1], exit_site[:saved]
    refute_equal(*exit_site[:saved])
    assert_equal 'held', check([[source, edited]], assume: []).first[:status]
  end

  def test_move_and_law_in_the_same_body_stay_outside_the_two_validators
    pair = ['def f(x, y); a,b=x,y; visit(a,b); x.arity < 0; end',
            'def f(x, y); a=x; b=y; visit(a,b); x.arity.negative?; end']
    assert_equal 'held', check([pair]).first[:status]
    other = 'def g(x); a,b=x,nil; [a,b]; end'
    assert_equal 'held', check([["#{other}\n#{pair.first}", "#{other}\n#{pair.last}"]]).first[:status]
  end

  def test_git_replays_both_moved_writes_using_only_the_terms_of_each_file
    pp = <<~RUBY
      require "English"
      verbose, $VERBOSE = $VERBOSE, nil
      $VERBOSE = verbose
      def output(out = $>)
        out
      end
    RUBY
    opt = <<~RUBY
      def copy(eq, rest)
        val = nil
        2.times do
          has_arg, val = eq, rest
          observe(has_arg, val)
        end
        val
      end

      def empty(xs)
        n = xs.length
        n == 0
      end
    RUBY
    files = { 'pp.rb' => pp, 'opt.rb' => opt }
    flags = [*OPTIONS, "--assume=#{MixedFrames::LAWS.join(',')}", '-j2']
    cops = '--only=Style/NumericPredicate,Style/ParallelAssignment,Style/SpecialGlobalVars'
    trees = %w[all cop].map do |mode|
      project(files) do
        start = git('rev-parse', 'HEAD')
        made = cli(*flags, cops, "--commit=#{mode}").last
        assert_equal(mode == 'all' ? 1 : 3, made[:commits])
        span = "#{start}..HEAD"
        assert_equal made[:commits], cli(*flags, '--verify=cop', span).length
        proof = cli(*flags, '--verify=all', span).first.fetch(:explanation)
        assert_equal made[:explanation], proof if mode == 'all'
        assert_equal [RULE], proof.dig(:'opt.rb', 0, :proof, :assume)
        assert_equal [MixedFrames::LAWS.last], proof.dig(:'pp.rb', 0, :proof, :assume)
        assert_equal ['prism_composed'], proof.values.flatten.map { |row| row[:matched_by] }.uniq
        assert_includes File.read('opt.rb'), 'n.zero?'
        assert_includes File.read('pp.rb'), 'out = $DEFAULT_OUTPUT'
        assert_empty git('status', '--porcelain')
        if mode == 'all'
          report = SiteInventory.new(Dir.pwd, MixedFrames::LAWS.join(','), sources: 'iseq,flow,guards')
          inventory = report.run(require_entries: true).fetch(:files)
          assert_equal 'Site.Exec.Frames.Mixed.Numbers.file', inventory.dig('opt.rb', :file_entry, :theorem)
          assert_equal 'Site.Exec.Frames.Mixed.file', inventory.dig('pp.rb', :file_entry, :theorem)
          MixedFrames::LAWS.each do |term|
            assert_includes cli(*OPTIONS, "--assume=#{term}", '--verify=all', span, exit_code: 2),
                            'verification failed'
          end
        end
        [made[:tree], proof]
      end
    end
    assert_equal trees.first, trees.last
  end

  private

  def check(pairs, assume: [RULE], sources: %w[iseq flow guards])
    policy = { sources: sources, compare_local_variable_names: true, compare_line_numbers: true }
    Queneau::VerificationPool.open(1, lean: BIN, assume: assume, explain: true) do |pool|
      pool.map(pairs) do |(left, right), worker|
        match = worker.verifier(left, PATH, **policy).compare(right)
        JSON.parse(JSON.generate(pool.explainer.step(PATH, left, right, match)), symbolize_names: true)
      end
    end
  end
end
