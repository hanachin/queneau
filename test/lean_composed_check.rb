# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/experiments/site_inventory'
require_relative '../tool/flow_check/mri/composed_calls'
require_relative '../tool/flow_check/mri/return_interrupt'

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
