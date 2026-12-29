# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/experiments/site_inventory'

class LeanNumbersTest < RepoTest
  BIN = File.expand_path('../tool/flow_check/.lake/build/bin/flow-check', __dir__).freeze
  PATH = 'lib/sample.rb'
  RULE = 'numeric-predicates'
  KEY = 'block-number:lib/sample.rb:run:xs.visit:2:i'
  POLICY = [RULE, KEY].freeze
  STRICT = { sources: %w[iseq flow guards], compare_local_variable_names: true, compare_line_numbers: true }.freeze
  BEFORE = 'def run(xs); xs.visit { |x, i| i == 0 }; end'
  AFTER = BEFORE.sub('i == 0', 'i.zero?').freeze

  def test_applies_only_to_the_named_parameter_and_replays_the_displayed_terms
    extra = %w[hash-key-alias program-name-alias boolean-negation nil-comparison number:other number:@i]
    result = compare([[BEFORE, AFTER]], [*POLICY, *extra]).first
    assert_equal 'prism_numeric_predicates', result[:matched_by]
    proof = result.fetch(:proof)
    assert_equal POLICY, proof[:assume]
    assert_equal(%w[builtin user], proof[:contracts].map { |term| term[:origin] })
    assert_equal([POLICY], proof[:sites].map { |site| site[:requires] })
    row = proof.dig(:sites, 0, :block_number)
    assert_equal ['xs', 'visit', 1, 'i', 0], row.values_at(:receiver, :selector, :argument, :name, :slot)
    assert_equal %w[numeric-on-every-entry private-slot], row.fetch(:assumes)
    assert_equal result, compare([[BEFORE, AFTER]], proof[:assume], jobs: 1).first
    assert_held [[BEFORE, AFTER]], [RULE]
  end

  def test_both_images_have_to_resolve_one_owner_call_and_slot
    changes = [['run(', 'other('], ['xs.visit', 'xs.other'], ['|x, i|', '|i, x|'],
               ['|x, i|', '|x, i = 0|'], ['|x, i|', '|x, *i|'],
               ['xs.visit', 'xs.visit(1)'], ['xs.visit', 'cast(xs).visit'],
               ['xs.visit', 'xs.visit {} ; xs.visit'], ['xs.visit', 'ys = xs; ys.visit'],
               ['xs.visit', 'xs.visit; xs.visit { |k| k }; xs.visit']]
    controls = changes.flat_map do |original, replacement|
      left, right = [BEFORE, AFTER].map { |s| s.sub(original, replacement) }
      [[left, right], [BEFORE, right], [left, AFTER]]
    end
    controls << [BEFORE, AFTER, 'other/sample.rb']
    controls << ["#{BEFORE}; #{BEFORE}", "#{BEFORE}; #{AFTER}"]
    controls << ["class A; #{BEFORE}; end; class B; #{BEFORE}; end",
                 "class A; #{BEFORE}; end; class B; #{AFTER}; end"]
    assert_held controls
  end

  def test_a_second_block_or_send_with_the_same_name_does_not_inherit_permission
    other = BEFORE.sub('run', 'elsewhere')
    replacement = AFTER.sub('run', 'elsewhere')
    first = "#{BEFORE}; #{other}"
    second = "#{AFTER}; #{other}"
    third = "#{AFTER}; #{replacement}"
    pairs = [[first, second], [second, third], [first, third]]
    assert_equal(%w[matched held held], compare(pairs).map { |row| row[:status] })
    assert_equal(%w[matched matched matched], compare(pairs, [RULE, 'number:i']).map { |row| row[:status] })
    [other, 'def g(i); i == 0; end', 'def g(x); x.i == 0; end', 'def g; i == 0; end'].each do |snippet|
      joined = "#{BEFORE}; #{snippet}"
      assert_held [[joined, joined.gsub('i == 0', 'i.zero?')]]
    end
  end

  def test_assignments_and_scope_escape_are_not_parameter_evidence
    snippets = ['i = 1;', 'i = x if x;', 'other { i = nil };', 'other { more { i = 0 } };',
                'binding.local_variable_set(:i, nil);', 'eval("i = nil");', 'i, x = x, i;',
                'begin; visit; ensure; i = 0; end;', 'begin; visit; rescue; i = x; retry; end;']
    pairs = snippets.map do |code|
      [BEFORE, AFTER].map { |s| s.sub('|x, i| ', "|x, i| #{code} ") }
    end
    pairs << [BEFORE, AFTER].map { |s| s.sub('|x, i| ', '|x, i| nested { ').sub(' };', ' } };') }
    assert_held pairs
  end

  def test_raw_ibf_cache_is_not_an_authority_for_later_comparisons
    client = Queneau::Lean::Checker.new(BIN, assume: POLICY)
    mode = Queneau::Lean::Assumptions::MODES.fetch(RULE)
    compile = ->(s, path) { Queneau::Lean::Binary.compile(s, path, specialized_instruction: false) }
    left, right = [BEFORE, AFTER].map { |src| compile.call(src, PATH) }
    other = [BEFORE, AFTER].map { |src| compile.call(src, 'lib/second.rb') }
    assert_equal 1, client.send(:query, left, right, mode, POLICY)
    assert_nil client.send(:query, left, right, mode, [RULE])
    assert_nil client.send(:query, *other, mode, POLICY)
    assert_nil client.send(:query, left, other.last, mode, POLICY)
    [KEY.sub('run', 'f'), KEY.sub(':2:', ':1:'), KEY.sub('visit', 'other'), KEY.sub('xs.', 'ys.')].each do |key|
      assert_nil client.send(:query, left, right, mode, [RULE, key])
    end
    assert_equal 1, client.send(:query, left, right, mode, POLICY)
    client.finish!
  ensure
    client&.close
  end

  def test_composes_with_an_unrelated_change_without_granting_a_second_argument
    input = 'def run(xs); xs.visit { |x, i| [i == 0, x.has_key?(:a), x == 0] }; end'
    middle = input.sub('i == 0', 'i.zero?').sub('has_key?', 'key?')
    final = middle.sub('x == 0', 'x.zero?')
    result, rejected = compare([[input, middle], [input, final]], [*POLICY, 'hash-key-alias'])
    assert_equal 'prism_combined', result[:matched_by]
    assert_equal([POLICY, ['hash-key-alias']], result[:proof][:sites].map { |site| site[:requires] })
    assert_equal 'held', rejected[:status]
  end

  def test_numeric_value_is_required_on_every_yield
    body = <<~RUBY
      def run(xs)
        xs.visit do |x, i|
          begin
            yield [:start, x]
            yield [:test, i == 0]
          ensure
            yield [:finish, x]
          end
        end
      end
    RUBY
    pair = [body, body.sub('i == 0', 'i.zero?')]
    assert_equal 'matched', compare([pair]).first[:status]
    [nil, ArgumentError, Interrupt].each do |stop|
      first, last = pair.map { |src| run_twice(src, 1, stop) }
      assert_equal first, last
      assert_equal [:finish, 2], first.last
      stop ? assert_equal(stop, first.first) : assert_nil(first.first)
    end
    before, after = pair.map { |src| run_twice(src, nil, nil) }
    assert_nil before.first
    assert_equal NoMethodError, after.first
    assert_equal before[1..4], after[1..4]
  end

  def test_rebuilds_the_scope_from_each_history_and_rejects_a_new_sibling
    flags = ["--lean=#{BIN}", '--sources=iseq,flow,guards', '--explain', '-j2']
    permit = "--assume=#{POLICY.join(',')}"
    other = BEFORE.sub('run', 'second')
    trees = %w[cop all].map do |mode|
      project({ PATH => "#{BEFORE}\n#{other}\n", 'lib/b.rb' => BEFORE }) do
        log = cli(*flags, permit, "--commit=#{mode}", '--only', 'Style/NumericPredicate')
        assert_equal 1, log.last.fetch(:commits)
        assert_equal "#{AFTER}\n#{other}\n", File.read(PATH)
        assert_equal BEFORE, File.read('lib/b.rb')
        verify = [*flags, "--verify=#{mode}", 'HEAD^..HEAD']
        row = cli(*verify, permit).fetch(0)
        assert_equal 'verified', row.fetch(:event)
        assert_equal POLICY, row.fetch(:explanation).fetch(PATH.to_sym).first.dig(:proof, :assume)
        ["--assume=#{RULE}", permit.sub('run', 'second'), permit.sub('sample.rb', 'b.rb')].each do |changed|
          assert_includes cli(*verify, changed, exit_code: 2), 'verification failed'
        end
        tree = git('rev-parse', 'HEAD^{tree}')
        File.write(PATH, "#{AFTER}\n#{other.sub('i == 0', 'i.zero?')}\n")
        git('commit', '-qam', 'also change the other block')
        assert_includes cli(*verify, permit, exit_code: 2), 'verification failed'
        assert_includes cli(*flags, '--verify=all', 'HEAD~2..HEAD', permit, exit_code: 2), 'verification failed'
        tree
      end
    end
    assert_equal trees.first, trees.last
  end

  def test_discharges_the_name_on_both_images_using_only_existing_numeric_sources
    inputs = %w[size length bytesize arity to_i].product(%w[== > <])
    pairs = inputs.map do |call, op|
      before = "def run(xs); n = xs.#{call}; n #{op} 0; end"
      [before, before.sub(" #{op} 0", { '==' => '.zero?', '>' => '.positive?', '<' => '.negative?' }.fetch(op))]
    end
    rows = compare(pairs, [RULE])
    assert_equal rows, compare(pairs, [RULE, 'number:n', 'number:other'], jobs: 1)
    inputs.zip(rows) do |(call, _op), row|
      assert_equal 'prism_numeric_predicates', row[:matched_by]
      assert_equal [RULE], row.dig(:proof, :assume)
      site = row.dig(:proof, :sites, 0)
      assert_equal [RULE], site[:requires]
      proof = site.fetch(:assigned_number)
      assert_equal [true, ['numeric-result'], [7, 7]], proof.values_at(:immediate, :assumes, :read_pc)
      assert_equal([[call, [2, 2], [5, 5]]],
                   proof[:stores].map { |r| r.values_at(:subject, :producer_pc, :write_pc) })
    end
    assert_held pairs, []
  end

  def test_tracks_all_reaching_stores_including_optional_entries_and_loops
    inputs = {
      'if c; n = xs.size; else; n = xs.length; end' => %w[size length],
      'n = xs.size; n = xs.length if c' => %w[size length],
      'n = xs.size; while c; n = xs.bytesize; c = false; end' => %w[size bytesize],
      'n = xs.to_i; callback' => ['to_i'],
      'begin; callback; rescue; fallback; end; n = xs.size' => ['size'],
      'n = nil; n = xs.arity' => ['arity'],
      'n = 1' => [nil]
    }
    pairs = inputs.keys.map { |code| assigned(code) }
    pairs << assigned('n = n.to_i; callback', 'n = 0')
    expected = [*inputs.values, ['to_i']]
    results = compare(pairs, [RULE])
    pairs.zip(results, expected) do |pair, row, calls|
      assert_equal 'matched', row.fetch(:status), pair.inspect
      details = row.dig(:proof, :sites, 0, :assigned_number)
      assert_equal(calls, details[:stores].map { |store| store[:subject] })
      assert_equal calls.compact.any?, details[:assumes].include?('numeric-result')
      assert_equal !details[:immediate], details[:assumes].include?('private-slot')
    end
    assert_equal [], results[-2].dig(:proof, :sites, 0, :assigned_number, :assumes)
    assert_equal %w[numeric-result private-slot], results.last.dig(:proof, :sites, 0, :assigned_number, :assumes)
  end

  def test_a_missing_store_or_an_unchecked_path_cannot_supply_the_value
    inputs = ['n = xs.size if c', 'n = xs.size; n = c if c', 'n = xs.size; n = nil',
              'n = xs.size; while c; n = nil; c = false; end',
              'n = xs.size; outer { n = nil }', 'n = xs.size; outer { inner { n = nil } }',
              'n = xs.size; binding', 'n = xs.size; eval("n=nil")',
              'n = xs.size; begin; action; rescue; fallback; end',
              'begin; n = xs.size; rescue; n = nil; end', 'n = xs.size; begin; action; ensure; n = nil; end',
              'n = xs.score', 'n = xs.size(1)', 'n = xs.size { 0 }', 'n = xs.to_s',
              'n = xs.size; other = n; n = other', 'n = xs.size; n = @other', 'n = xs&.size',
              'n = xs.size; raise if c; n = c']
    pairs = inputs.map { |s| assigned(s) }
    pairs << assigned('n = xs.size if c', 'n = nil, xs = nil, c = false')
    assert_held pairs, [RULE]
    assert_held pairs, [RULE, 'number:c', 'number:score', 'number:other']
  end

  def test_keeps_each_numeric_proof_at_its_own_read_and_refuses_partial_evidence
    source = 'def f(xs, n); n == 0; n = xs.size; n == 0; end'
    target = source.gsub('n == 0', 'n.zero?')
    middle = source.sub('xs.size; n == 0', 'xs.size; n.zero?')
    assert_equal(%w[held matched held], compare([[source, target], [source, middle], [middle, target]], [RULE])
      .map { |row| row[:status] })
    a, b = assigned('n = xs.size')
    c, d = assigned('n = xs.score')
    assert_held [[a, d], [c, b], [c, d]], [RULE]
    row = compare([["#{a}; #{BEFORE}", "#{b}; #{AFTER}"]], POLICY).first
    assert_equal([[RULE], POLICY], row.dig(:proof, :sites).map { |site| site[:requires] })
    assert_equal 'matched', compare([[source, target]], [RULE, 'number:n']).first[:status]
  end

  def test_relocates_both_store_and_read_in_a_combined_comparison
    input = 'def run(xs); xs.has_key?(:x); n = xs.size; n == 0; n = xs.length; n == 0; end'
    result = input.gsub('n == 0', 'n.zero?').sub('has_key?', 'key?')
    row = compare([[input, result]], [RULE, 'hash-key-alias']).first
    assert_equal 'prism_combined', row[:matched_by]
    first, last = row.dig(:proof, :sites).filter_map { |site| site[:assigned_number] }
    assert_equal(%w[size length], [first, last].map { |d| d[:stores].first[:subject] })
    assert_equal 1, last[:read_pc].reduce(:-)
    assert_equal 1, last[:stores].first[:write_pc].reduce(:-)
    assert_equal 1, last[:stores].first[:producer_pc].reduce(:-)
    assert_held [[input, result]], [RULE]
    assert_held [[input, result]], ['hash-key-alias']
  end

  def test_inventory_reports_the_checker_that_verified_the_scoped_or_assigned_number
    pairs = [[BEFORE, AFTER], assigned('n = xs.size'), assigned('n = n.to_i; callback', 'n = 0')]
    rows = compare(pairs, POLICY)
    SiteInventory.inspect_pairs(POLICY) do |batch|
      pairs.zip(rows) do |pair, row|
        batch.add(PATH, row) { |side| pair.fetch(side) }
      end
    end
    rows.each do |row|
      assert_equal 'Site.Exec.Stack.NumberAdmission.binary', row[:conditional]
      assert_equal 'Site.Exec.Stack.NumberAdmission.file', row.dig(:file_entry, :theorem)
      assert_equal 'Site.Exec.Stack.NumberAdmission.entry', row.dig(:bodies, 0, :entry, :theorem)
      sites = row.dig(:proof, :sites).map { |site| site.merge(rule: SiteInventory::KINDS.fetch(site.fetch(:rule))) }
      body = row.fetch(:bodies).fetch(0)
      assert_equal(sites, body.fetch(:on_each_visit).map { |site| site.merge(record: body.fetch(:index)) })
      assert_includes row.fetch(:observes), 'poll-inputs'
    end
  end

  private

  def assigned(code, params = 'xs, c')
    src = "def f(#{params}); #{code}; n == 0; end"
    [src, src.sub('n == 0', 'n.zero?')]
  end

  # Only run the fixed test bodies above. The oracle is deliberately
  # separate from the IBF comparison.
  def run_twice(source, second, stop)
    driver = Object.new
    driver.define_singleton_method(:visit) do |&block|
      block.call(1, 0)
      block.call(2, second)
    end
    subject = Class.new
    subject.class_eval(source)
    trace = []
    subject.new.run(driver) do |event|
      trace << event
      raise stop if stop && event == [:start, 2]
    end
    [nil, *trace]
  rescue ArgumentError, Interrupt, NoMethodError => e
    [e.class, *trace]
  end

  def assert_held(pairs, args = POLICY)
    pairs.zip(compare(pairs, args)).each { |pair, row| assert_equal 'held', row[:status], pair.inspect }
  end

  def compare(pairs, args = POLICY, jobs: 2)
    Queneau::VerificationPool.open(jobs, lean: BIN, assume: args, explain: true) do |pool|
      pool.map(pairs) do |(left, right, path), worker|
        path ||= PATH
        result = worker.verifier(left, path, **STRICT).compare(right)
        row = pool.explainer.step(path, left, right, result)
        JSON.parse(JSON.generate(row), symbolize_names: true)
      end
    end
  end
end
