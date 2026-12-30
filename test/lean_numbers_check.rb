# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/experiments/site_inventory'
require_relative '../tool/cop_audit/history_bodies'
require_relative '../tool/cop_audit/number_boundaries'
require_relative '../tool/cop_audit/pristine_intervals'
require_relative '../tool/cop_audit/verify_groups'

class LeanNumbersTest < RepoTest
  BIN = File.expand_path('../tool/flow_check/.lake/build/bin/flow-check', __dir__).freeze
  PATH = 'lib/sample.rb'
  RULE = 'numeric-predicates'
  KEY = 'block-number:lib/sample.rb:run:xs.visit:2:i'
  POLICY = [RULE, KEY].freeze
  STRICT = { sources: %w[iseq flow guards], compare_local_variable_names: true, compare_line_numbers: true }.freeze
  BEFORE = 'def run(xs); xs.visit { |x, i| i == 0 }; end'
  AFTER = BEFORE.sub('i == 0', 'i.zero?').freeze

  def test_file_numbers_follow_the_input_path_across_workers_and_cached_comparisons
    term = "file-number:#{PATH}:%"
    pair = ['def div(n); n % 2 == 0; end', 'def div(n); (n % 2).zero?; end']
    paths = [PATH, 'bin/sample.rb', 'sample.rb', PATH, "sub/#{PATH}", 'lib/Sample.rb', PATH]
    pairs = paths.map { |path| [*pair, path] }
    rows = compare(pairs, [RULE, term, 'file-number:other.rb:%', 'file-number:lib/sample.rb:n'])
    assert_equal rows, compare(pairs, [RULE, term], jobs: 1)
    assert_equal rows, compare(pairs, [term], jobs: 1)
    paths.zip(rows).each do |path, row|
      if path == PATH
        assert_equal [term], row.dig(:proof, :assume)
        site = row.dig(:proof, :sites, 0)
        assert_equal [term], site[:requires]
        assert_equal '%', site[:subject]
      else
        assert_equal 'held', row[:status], path
      end
    end
    assert_held [pair], [RULE, 'file-number:other.rb:%', "file-number:#{PATH}:n"]
    compare(pairs, [RULE, 'number:%']).each { |row| assert_equal 'matched', row[:status] }
  end

  def test_a_file_number_only_restricts_the_ordinary_named_permission
    regular = ['def f(n); n < 0; end', 'def f(n); n.negative?; end']
    reversed = ['def f(n); 0 < n; end', 'def f(n); n.positive?; end']
    pairs = [regular, reversed, ['def f; obj.n > 0; end', 'def f; obj.n.positive?; end'],
             ['def f(n); work { n == 0 }; end', 'def f(n); work { n.zero? }; end']]
    term = "file-number:#{PATH}:n"
    policy = [RULE, term]
    rows = compare(pairs, policy)
    assert_equal rows, compare(pairs, [term])
    rows.each do |row|
      assert_equal 'matched', row[:status]
      assert_equal [term], row.dig(:proof, :assume)
      assert_equal [term], row.dig(:proof, :sites, 0, :requires)
    end
    assert_held pairs, [RULE]
    assert_held pairs, [RULE, "file-number:#{PATH}:m"]
    assert_held pairs, [RULE, 'file-number:sample.rb:n']
    assert_held [['def f(n); n < 0; end', 'def f(n); n.positive?; end']], policy
    ivar = ['def f; @n < 0; end', 'def f; @n.negative?; end']
    assert_held [ivar], policy
    ivar_terms = [RULE, "file-number:#{PATH}:@n"]
    assert_equal ivar_terms.drop(1), compare([ivar], ivar_terms).first.dig(:proof, :assume)
  end

  def test_a_file_number_and_an_integer_order_share_one_call
    pair = ['def f(s); 0 < s.x; end', 'def f(s); s.x.positive?; end']
    terms = [RULE, "file-number:#{PATH}:x", 'integer-order:x']
    step = compare([pair], terms).first
    assert_equal 'prism_combined', step[:matched_by]
    assert_equal step, compare([pair], terms.drop(1)).first
    assert_equal terms.drop(1), step.dig(:proof, :assume)
    assert_equal terms.drop(1), step.dig(:proof, :sites, 0, :requires)
    assert_equal 'positive?', step.dig(:proof, :sites, 0, :order_test, :predicate)
    assert_held [pair], terms.take(2)
    assert_held [pair], [RULE, 'integer-order:x']
    assert_held [[*pair, 'sample.rb']], terms
  end

  def test_standalone_file_grant_cannot_provide_a_protocol_for_other_operands
    mod = ['def div(n); n % 2 == 0; end', 'def div(n); (n % 2).zero?; end']
    term = "file-number:#{PATH}:%"
    size = ['def f(xs); xs.size == 0; end', 'def f(xs); xs.size.zero?; end']
    other = %w[size length bytesize arity to_i].flat_map do |name|
      [size.map { |source| source.sub('size', name) }, assigned("n = xs.#{name}")]
    end
    other << assigned('n = 1')
    other << ['def f(n); 0 > n; end', 'def f(n); n.negative?; end']
    assert_held other, [term, 'integer-order:n']
    assert_held other.map { |pair| [*pair, 'other.rb'] }, [term]
    combined = other.map { |pair| mod.zip(pair).map { |parts| parts.join("\n") } }
    assert_held combined, [term]
    assert_held [mod], ["file-number:#{PATH}:size"]
    assert_held [assigned('n = xs.size')], ["file-number:#{PATH}:size"]
    [mod, size].zip(['%', 'size']).each do |pair, name|
      grant = ["file-number:#{PATH}:#{name}"]
      row = compare([pair], grant).first
      assert_equal grant, row.dig(:proof, :assume)
      assert_equal grant, row.dig(:proof, :sites, 0, :requires)
    end
    keep = [term, "file-number:#{PATH}:size"]
    both = compare([combined.first], keep).first
    assert_equal keep, both.dig(:proof, :assume)
    assert_equal(keep.map { |key| [key] }, both.dig(:proof, :sites).map { |site| site[:requires] })
  end

  def test_same_file_grant_includes_a_call_and_a_local_with_the_same_name
    source = 'def check(xs, size); [xs.size == 0, size == 0]; end'
    call_only = source.sub('xs.size == 0', 'xs.size.zero?')
    both = call_only.sub('size == 0', 'size.zero?')
    assert_held [[source, both]], [RULE]
    assert_equal 'matched', compare([[source, call_only]], [RULE]).first[:status]

    term = "file-number:#{PATH}:size"
    row = compare([[source, both]], [term]).first
    assert_equal [term], row.dig(:proof, :assume)
    sites = row.dig(:proof, :sites)
    assert_equal(%w[result local], sites.map { |site| site.dig(:numeric_source, :kind) })
    assert_equal([[term], [term]], sites.map { |site| site[:requires] })
    versions = [source, call_only, both].map { |text| Class.new { class_eval(text) }.new }
    versions.each { |program| assert_equal [true, false], program.check([], 1) }
    versions.take(2).each { |program| assert_equal [true, false], program.check([], nil) }
    error = assert_raises(NoMethodError) { versions.last.check([], nil) }
    assert_equal :zero?, error.name
    assert_nil error.receiver
  end

  def test_file_number_must_hold_on_every_visit_to_a_comparison
    before = <<~RUBY
      def check(items, events)
        items.map do |xs|
          events << :read
          xs.size == 0
        rescue NoMethodError
          events << :caught
          :absent
        ensure
          events << :after
        end
      end
    RUBY
    pair = [before, before.sub('xs.size == 0', 'xs.size.zero?')]
    terms = ["file-number:#{PATH}:size"]
    step = compare([pair], terms).first
    assert_equal 'prism_numeric_predicates', step[:matched_by]
    assert_equal terms, step.dig(:proof, :sites, 0, :requires)
    assert_held [pair], ["file-number:#{PATH}:%"]
    assert_held [[*pair, 'other.rb']], terms

    pair.each_with_index do |text, version|
      program = Class.new { class_eval(text) }.new
      events = []
      assert_equal [true, false], program.check([[], [1]], events)
      assert_equal %i[read after read after], events

      events = []
      value = program.check([[], 'abc'.each_line], events)
      assert_equal [[true, false], [true, :absent]][version], value
      assert_equal [%i[read after read after], %i[read after read caught after]][version], events

      events = []
      query = lambda do
        events << :size
        raise Interrupt
      end
      interrupted = Enumerator.new(query) { |y| y << 1 }
      assert_raises(Interrupt) { program.check([[], interrupted], events) }
      assert_equal %i[read after read size after], events
    end
  end

  def test_file_grants_can_be_replayed_across_a_handler_or_another_method
    term = "file-number:#{PATH}:n"
    pair = ['def pos(n); n > 0; rescue; nil; end', 'def pos(n); n.positive?; rescue; nil; end']
    moves = ['def move(p, q); a, b = p, q; [a, b]; end', 'def move(p, q); a = p; b = q; [a, b]; end']
    joined = moves.zip(pair).map { |parts| parts.join("\n") }
    rows = compare([pair, joined], [term])
    rows.each do |row|
      assert_equal [term], row.dig(:proof, :assume)
      assert_equal([[term]], row.dig(:proof, :sites).filter_map { |s| s[:requires] if s[:rule] == 128 })
    end
    assert_equal 'prism_composed', rows.last[:matched_by]
    assert_held [[*pair, 'other.rb'], [*joined, 'other.rb']], [term]
    assert_held [[joined.first, joined.last.sub('nil', '1')]], [term]
  end

  def test_file_scope_and_an_inferred_number_coexist_in_different_methods
    named = 'def pos(x); x > 0; end'
    left, right = assigned('n = xs.length')
    start = "#{named}\n#{left}"
    tip = "#{named.sub('x > 0', 'x.positive?')}\n#{right}"
    moves = ["def move(p, q)\n  a, b = p, q\n  [a, b]\nend", "def move(p, q)\n  a = p\n  b = q\n  [a, b]\nend"]
    branch = ['def safe(k); k.run if k; end', 'def safe(k); k&.run; end']
    assert_file_and_store([start, tip], 'prism_numeric_predicates')
    assert_file_and_store(["#{moves.first}\n#{start}", "#{moves.last}\n#{tip}"], 'prism_composed')
    assert_file_and_store(["#{branch.first}\n#{start}", "#{branch.last}\n#{tip}"], 'prism_combined',
                          %w[unobserved-branch-polls non-false:local:k])
  end

  def test_each_numeric_site_explains_only_its_own_contract_when_an_order_witness_overlaps
    before = <<~RUBY
      def f(n); 0 > n; end
      def g(n); n < 0; end
      def h(xs); xs.size == 0; end
      def ord(n); 0 > n; end
    RUBY
    after = <<~RUBY
      def f(n); n.negative?; end
      def g(n); n.negative?; end
      def h(xs); xs.size.zero?; end
      def ord(n); n < 0; end
    RUBY
    scoped = "file-number:#{PATH}:n"
    terms = [RULE, 'integer-order:n', scoped]
    unused = %w[other a b c d].map { |name| "file-number:#{name}.rb:n" }
    [terms, terms.reverse, unused + terms].each do |args|
      step = compare([[before, after]], args).first
      assert_equal terms.sort, step.dig(:proof, :assume).sort
      sites = step.dig(:proof, :sites)
      declarations = sites.map { |site| site.fetch(:requires) }
      assert_equal [[scoped], [scoped], [RULE], ['integer-order:n']], declarations
      refute sites.first.key?(:order_test)
      before.lines.zip(after.lines, sites).each do |left, right, site|
        pair = [[left, right]]
        assert_equal 'matched', compare(pair, site.fetch(:requires)).first.fetch(:status)
        assert_held pair, []
      end
    end
  end

  def test_a_superfluous_file_number_does_not_hide_a_store_or_an_order_witness
    stored = assigned('n = xs.length')
    reversed = ['def f(n); 0 > n; end', 'def f(n); n.negative?; end']
    extra = ["file-number:#{PATH}:n", 'file-number:other.rb:n']
    assert_equal compare([stored], [RULE]), compare([stored], [RULE, *extra])
    terms = [RULE, 'integer-order:n']
    assert_equal compare([reversed], terms), compare([reversed], [*terms, *extra])
    builtin = ['def f(xs); xs.length > 0; end', 'def f(xs); xs.length.positive?; end']
    assert_equal compare([builtin], [RULE]), compare([builtin], [RULE, "file-number:#{PATH}:length"])
  end

  def test_numeric_predicates_still_assumes_a_numeric_size_in_other_files
    pair = ['def empty_count?(items); items.size == 0; end', 'def empty_count?(items); items.size.zero?; end']
    assert_held [pair], []
    baseline = compare([pair], [RULE]).first
    assert_equal [RULE], baseline.dig(:proof, :sites, 0, :requires)
    %w[% size].each do |name|
      assert_equal baseline, compare([pair], [RULE, "file-number:other.rb:#{name}"]).first
    end

    original, edited = pair.map { |source| Class.new { class_eval(source) }.new }
    [[], [1]].each { |xs| assert_equal original.empty_count?(xs), edited.empty_count?(xs) }
    lines = 'hello'.each_line
    assert_nil lines.size
    refute original.empty_count?(lines)
    error = assert_raises(NoMethodError) { edited.empty_count?(lines) }
    assert_equal :zero?, error.name
    assert_nil error.receiver
  end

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

  # In the distributed time.rb, apply_offset and xmlschema change
  # different bodies. Check the endpoints before either intermediate.
  def test_independent_guard_and_numeric_steps_have_a_joint_proof
    start = <<~RUBY
      def pair(a, b)
        a, b = b.divmod(a)
        return a, b
      end

      def empty(xs)
        n = xs.length
        n == 0
      end
    RUBY
    guarded = start.sub('return a, b', '[a, b]')
    numeric = start.sub('n == 0', 'n.zero?')
    tip = guarded.sub('n == 0', 'n.zero?')
    joint, *rows = compare([[start, tip], [start, guarded], [guarded, tip], [start, numeric], [numeric, tip]], [RULE])
    assert_equal(%w[prism_guards prism_numeric_predicates prism_numeric_predicates prism_guards],
                 rows.take(4).map { |row| row[:matched_by] })
    assert_equal 'prism_composed', joint[:matched_by]
    assert_equal [RULE], joint.dig(:proof, :assume)
    first, second = joint.dig(:proof, :sites)
    assert_equal [1, 8, [], 'unreachable-tail'], first.values_at(:record, :rule, :requires, :change)
    # The joint proof uses generic sends, so the word addresses may
    # differ from those of the stand-alone guards comparison.
    separate = rows.last.dig(:proof, :paths, 0)
    %i[beforeOps afterOps].each do |side|
      assert_equal(separate[side].map { |op| op.except(:pc) }, first[side].map { |op| op.except(:pc) })
    end
    assert_equal [first[:pcBefore] + 1, first[:pcAfter] + 1], first[:saved]
    assert_equal rows[1].dig(:proof, :sites, 0), second
    assert_equal joint, compare([[start, tip]], [RULE, 'number:n', 'hash-key-alias'], jobs: 1).first
    assert_held [[start, tip]], []
    assert_held [[start, tip]], ['hash-key-alias']
  end

  # Like time.rb after -a, only one method may project branch polls.
  # The new numeric proof has to preserve the other method's masks.
  def test_uses_numeric_evidence_outside_the_method_that_projects_branch_polls
    extras = %w[unobserved-branch-polls non-false:local:x]
    first = 'def safe(x); x.run if x; end'
    second = 'def safe(x); x&.run; end'
    [[BEFORE, AFTER, 'number:i'], [*assigned('n = xs.length'), 'number:n']].each do |a, b, grant|
      start = "#{first}\n#{a}"
      mid = "#{first}\n#{b}"
      tip = "#{second}\n#{b}"
      direct, numeric, branch = compare([[start, tip], [start, mid], [mid, tip]], POLICY + extras)
      assert_equal 'prism_combined', direct[:matched_by]
      assert_equal 'prism_numeric_predicates', numeric[:matched_by]
      assert_equal 'prism_combined', branch[:matched_by]
      assert_includes branch.dig(:proof, :assume), 'unobserved-branch-polls'
      assert_equal (numeric.dig(:proof, :assume) | extras).sort, direct.dig(:proof, :assume).sort
      sites = direct.dig(:proof, :sites)
      records = sites.group_by { |site| site[:record] }
      assert_equal 2, records.size
      assert_equal numeric.dig(:proof, :sites), records.values.last
      assert_equal(branch.dig(:proof, :sites), records.fetch(1).map { |row| row.except(:branch_polls) })
      assert_equal({ before: [2], after: [3], quiet_before: [2], quiet_after: [3] }, sites.first[:branch_polls])
      extras.each { |term| assert_held [[start, tip]], POLICY + (extras - [term]) }
      assert_held [[start, tip]], extras
      # The original, broad grant is still usable. The replay discards
      # it if a checked store suffices for this particular read.
      broad = compare([[start, tip]], [RULE, grant, *extras]).first
      assert_equal 'prism_combined', broad[:matched_by]
      assert_equal grant == 'number:i', broad.dig(:proof, :assume).include?(grant)
    end
  end

  def test_rejects_observed_differences_across_assignment_and_control_flow_variants
    samples = []
    CopAudit::NumberBoundaries.new(BIN).run { |row| samples << row }
    assert_equal 717, samples.uniq { |row| row.values_at(:before, :after) }.size
    changed = samples.select { |row| row[:differences].positive? }
    assert_equal 345, changed.size
    assert_equal ['held'], changed.map { |row| row[:status] }.uniq
    accepted = samples.select { |row| row[:status] == 'matched' }
    refute_empty accepted
    assert_equal [[RULE]], accepted.map { |row| row.dig(:proof, :assume) }.uniq
    assert_same_numeric_evidence samples, 'adjacent', 'prism_composed', [RULE]
    assert_same_numeric_evidence samples, 'returns', 'prism_composed', [RULE]
    assert_same_numeric_evidence samples, 'moves', 'prism_composed', [RULE]
    assert_same_numeric_evidence samples, 'branches', 'prism_combined',
                                 [RULE, 'non-false:local:x', 'unobserved-branch-polls']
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

  def assert_same_numeric_evidence(samples, variant, route, laws)
    remaining = samples.to_h { |row| [row.fetch(:id), row] }
    CopAudit::NumberBoundaries.new(BIN).run(with: variant) do |row|
      id = row.fetch(:id)
      original = remaining.fetch(id)
      remaining.delete(id)
      assert_equal original.values_at(:status, :differences), row.values_at(:status, :differences), id.inspect
      next if row[:status] == 'held'

      assert_equal route, row.fetch(:matched_by)
      assert_equal laws, row.dig(:proof, :assume)
      sites = row.dig(:proof, :sites)
      assert_separate_moves(sites, id) if variant == 'moves'
      if variant == 'adjacent'
        assert_adjacent_return(original.dig(:proof, :sites), sites, id)
      else
        expected = original.dig(:proof, :sites).map { |site| site.merge('record' => 2) }
        assert_equal expected, sites.select { |site| site.fetch('record') == 2 }, id.inspect
      end
    end
    assert_empty remaining
  end

  def assert_separate_moves(sites, id)
    local, number, outer = sites
    assert_equal %w[putnil getlocal_WC_1], [local, outer].map { |site| site.fetch('producer') }, id.inspect
    assert_equal([[], []], [local, outer].map { |site| site.fetch('requires') })
    assert_equal([1, 2, 3], [local, number, outer].map { |site| site.fetch('record') })
    assert_equal local.fetch('record'), outer.fetch('parent')
    assert_equal local.fetch('slot'), outer.fetch('readSlot')
    assert_equal local.fetch('record'), outer.dig('nextWrite', 'record')
    refute_equal local.fetch('slot'), outer.dig('nextWrite', 'slot')
  end

  def assert_adjacent_return(expected, sites, id)
    assert_equal expected, sites.take(1), id.inspect
    assert_equal([128, 8], sites.map { |site| site.fetch('rule') })
    call, tail = sites
    assert_equal call.fetch('record'), tail.fetch('record')
    %w[before after].each { |side| assert_equal call.fetch(side).last, tail.fetch(side).first }
  end

  def assert_file_and_store(pair, engine, other = [])
    number = [RULE, "file-number:#{PATH}:x"]
    terms = number + other
    direct, elsewhere = compare([pair, [*pair, 'other.rb']], terms)
    assert_equal engine, direct[:matched_by]
    assert_equal terms, direct.dig(:proof, :assume)
    from_path, inferred = direct.dig(:proof, :sites).select { |s| s[:rule] == 128 }
    assert_equal number.drop(1), from_path[:requires]
    assert_held [pair], terms.drop(1)
    refute from_path.key?(:assigned_number)
    assert_equal [RULE], inferred[:requires]
    assert inferred.key?(:assigned_number)
    refute_equal from_path[:record], inferred[:record]
    assert_equal 'held', elsewhere[:status]
    assert_held [pair], [RULE, *other]
    broken = pair.map { |side| side.sub('n = xs.length', 'n = xs.score') }
    assert_held [broken], terms
  end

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

class LeanNumberHistoryTest < RepoTest
  BIN = LeanNumbersTest::BIN
  FLAGS = ["--lean=#{BIN}", '--sources=iseq,flow,guards', '--explain', '-j1'].freeze
  ONLY = '--only=Style/NumericPredicate,Style/RedundantReturn,Style/ParallelAssignment'
  COUNT = "def empty(xs)\n  n = xs.length\n  n == 0\nend\n"

  def test_stdin_uses_the_exact_supplied_file_name
    text = "def even(n)\n  n % 2 == 0\nend\n"
    fixed = "def even(n)\n  (n % 2).zero?\nend\n"
    flags = [*FLAGS, '--assume=file-number:lib/a.rb:%', '--only=Style/NumericPredicate']
    project({ 'lib/a.rb' => text }) do
      %w[lib/a.rb ./lib/a.rb a.rb test/a.rb].each do |path|
        output = StringIO.new
        errors = StringIO.new
        status = Queneau::CLI.run([*flags, '--stdin', path], input: StringIO.new(text), out: output, err: errors)
        assert_equal 0, status, errors.string
        assert_equal path == 'lib/a.rb' ? fixed : text, output.string
      end
      assert_equal text, File.read('lib/a.rb')
    end
  end

  def test_only_the_arity_comparison_needs_a_grant_when_combined_with_a_move
    path = 'lib/options.rb'
    term = "file-number:#{path}:arity"
    original = <<~RUBY
      def parse(eq, rest)
        has_arg, val = eq, rest
        [has_arg, val]
      end

      def callback(cb)
        (arity = cb.arity) < 0 and arity = (1-arity)
        arity
      end

      def empty?(xs)
        xs.size == 0
      end
    RUBY
    project({ path => original }) do
      flags = [*FLAGS, "--assume=#{term}"]
      range = "#{git('rev-parse', 'HEAD')}..HEAD"
      report = cli(*flags, ONLY, '--commit=all').last
      assert_equal 1, report[:commits]
      assert_equal original.sub('has_arg, val = eq, rest', "has_arg = eq\n  val = rest")
                           .sub('cb.arity) < 0', 'cb.arity).negative?'), File.read(path)
      proof = cli(*flags, '--verify=all', range).first.fetch(:explanation)
      assert_equal report[:explanation], proof
      step = proof.fetch(path.to_sym).first
      assert_equal 'prism_composed', step[:matched_by]
      assert_equal [term], step.dig(:proof, :assume)
      assert_equal 2, step.dig(:proof, :sites).size
      move, comparison = step.dig(:proof, :sites)
      assert_equal 'local-write', move[:change]
      assert_empty move[:requires]
      refute_equal move[:record], comparison[:record]
      assert_equal [term], comparison[:requires]
      assert_equal 'result', comparison.dig(:numeric_source, :kind)
      assert_includes cli(*FLAGS, '--assume=file-number:lib/other.rb:arity', '--verify=all', range, exit_code: 2), path
    end
  end

  def test_scoping_the_same_operator_to_one_file_survives_both_histories
    accepted = 'lib/math.rb'
    excluded = 'other/math.rb'
    text = "def even(n)\n  n % 2 == 0\nend\n"
    flags = [*FLAGS, "--assume=numeric-predicates,file-number:#{accepted}:%"]
    expected = %w[cop all].map do |mode|
      project({ accepted => text, excluded => text, 'plain.rb' => "print \"done\"\n" }) do
        start = git('rev-parse', 'HEAD')
        report = cli(*flags, '--only=Style/NumericPredicate,Style/StringLiterals', "--commit=#{mode}").last
        assert_equal mode == 'cop' ? 2 : 1, report[:commits]
        assert_equal text, File.read(excluded)
        assert_equal "def even(n)\n  (n % 2).zero?\nend\n", File.read(accepted)
        range = "#{start}..HEAD"
        assert_equal report[:commits], cli(*flags, '--verify=cop', range).length
        proof = cli(*flags, '--verify=all', range).first.fetch(:explanation)
        assert_equal [accepted, 'plain.rb'], proof.keys.map(&:to_s).sort
        assert_equal ["file-number:#{accepted}:%"],
                     proof.fetch(accepted.to_sym).first.dig(:proof, :assume)
        wrong = "--assume=numeric-predicates,file-number:#{excluded}:%"
        assert_includes cli(*FLAGS, wrong, '--verify=all', range, exit_code: 2), accepted
        [git('rev-parse', 'HEAD^{tree}'), proof]
      end
    end
    assert_equal(*expected)
  end

  def test_checks_actual_endpoints_and_rejects_a_replaced_parent
    histories(COUNT) do |dir, audit|
      report = audit.run
      assert_equal 'verified', report[:all]
      assert_empty report[:prefixes]
      assert_equal report[:explanation], audit.recheck(report)[:explanation]
      wrong = report.merge(tip: report[:base])
      assert_equal 'wrong history', assert_raises(RuntimeError) { audit.recheck(wrong) }.message
      assert_equal({ steps: 1, files: 2, versions: 2 }, report.fetch(:counts).fetch(1))
      log = File.join(dir, 'cop', 'verify.jsonl')
      row = JSON.parse(File.read(log))
      File.write(log, JSON.generate(row.merge('base' => row.fetch('commit'))))
      assert_equal 'wrong verification', assert_raises(RuntimeError) { audit.run }.message
    end
  end

  def test_withholds_the_displayed_terms_on_each_original_file
    terms = %w[numeric-predicates number:s]
    histories("def empty(s) = s == 0\n", terms: terms) do |dir, audit|
      report = audit.run
      file = File.join(dir, 'endpoints.json')
      File.write(file, JSON.generate(report))
      trials = CopAudit::VerifyGroups.new(dir, BIN).withhold.to_a
      assert_equal([['a.rb', 'numeric-predicates', terms], ['a.rb', 'number:s', ['number:s']],
                    ['z.rb', 'numeric-predicates', ['numeric-predicates']]],
                   trials.map { |row| row.values_at(:path, :drop, :removed) })
      trials.each { |row| assert_equal %w[held held], row.values_at(:reduced, :alternate) }

      report[:explanation][:'a.rb'].first[:before] = 'wrong'
      File.write(file, JSON.generate(report))
      error = assert_raises(RuntimeError) { CopAudit::VerifyGroups.new(dir, BIN).withhold.to_a }
      assert_equal 'different replay', error.message
    end
  end

  def test_compares_each_distinct_pair_once_under_the_recorded_policy
    histories(COUNT.sub('n == 0', 'return n == 0')) do |dir, audit|
      history = File.join(dir, 'cop')
      first = audit.run.fetch(:base)
      tree = Queneau::Repository.new(File.join(history, 'work')).tree(first)
      laws = File.join(dir, 'laws')
      tool = CopAudit::PristineIntervals
      assert_equal 'different distribution', assert_raises(RuntimeError) { tool.new(history, BIN, laws) }.message
      missing = assert_raises(RuntimeError) { tool.new(history, BIN, initial_trees: [tree]) }
      assert_equal 'unexpected policy', missing.message

      checks = tool.new(history, BIN, laws, initial_trees: [tree])
      rows = []
      summary = checks.run { |row| rows << row }
      assert_equal [3, 0, 5, 4], summary.values_at(:ranges, :held, :files, :pairs)
      assert_equal 4, rows.uniq { |row| row.values_at(:path, :before, :after) }.size
      assert_equal(1, rows.count { |row| row[:path] == 'z.rb' })
      assert_includes(rows.map { |row| row[:matched_by] }, 'prism_composed')
    end
  end

  def test_interval_check_refuses_inconsistent_reports_and_mode_changes
    histories(COUNT) do |dir, audit|
      history = File.join(dir, 'cop')
      repo = Queneau::Repository.new(File.join(history, 'work'))
      tree = repo.tree(audit.run.fetch(:base))
      load_history = lambda do
        CopAudit::PristineIntervals.new(history, BIN, File.join(dir, 'laws'), initial_trees: [tree])
      end
      file = File.join(history, 'verify.jsonl')
      row = JSON.parse(File.read(file))
      row['matched_by']['a.rb'] = 'prism_iseq'
      File.write(file, JSON.generate(row))
      assert_equal 'different verification', assert_raises(RuntimeError, &load_history).message

      repo.git('update-index', '--chmod=+x', 'z.rb')
      repo.git('commit', '-qm', 'Change mode')
      assert_equal 'changed path or mode', assert_raises(RuntimeError, &load_history).message
    end
  end

  def test_a_call_and_its_return_have_adjacent_instruction_ranges
    histories(COUNT.sub('n == 0', 'return n == 0')) do |_dir, audit|
      report = audit.run
      assert_equal 'verified', report[:all]
      assert_empty report[:prefixes]
      assert_equal report[:explanation], audit.recheck(report)[:explanation]
      result = report.dig(:explanation, :'a.rb', 0)
      assert_equal 'prism_composed', result[:matched_by]
      assert_equal ['numeric-predicates'], result.dig(:proof, :assume)
      call, tail = result.dig(:proof, :sites)
      assert_equal [128, 8], [call[:rule], tail[:rule]]
      assert_equal call[:record], tail[:record]
      assert_equal call[:before].last, tail[:before].first
      assert_equal call[:after].last, tail[:after].first
      assert_equal 'prism_numeric_predicates', report.dig(:explanation, :'z.rb', 0, :matched_by)
    end
  end

  # A moved local write cannot be checked as a return. Keep the
  # independent file after the first failure in Git path order.
  def test_reports_the_later_file_even_when_the_first_combination_is_held
    source = COUNT.sub('n == 0', "a, b = xs, nil\n  inspect_pair(a, b)\n  n == 0")
    histories(source, held: true) do |dir, audit|
      report = audit.run
      assert_equal 'held', report[:all]
      assert_equal({ steps: 2, files: 3, versions: 3 }, report.fetch(:counts).fetch(1))
      assert_equal 'held', report.dig(:explanation, :'a.rb', 0, :status)
      assert_equal 'prism_numeric_predicates', report.dig(:explanation, :'z.rb', 0, :matched_by)
      assert_equal ['a.rb'], report[:prefixes].keys
      assert_equal report[:prefixes], audit.recheck(report)[:prefixes]
      stale = JSON.parse(JSON.generate(report), symbolize_names: true)
      stale[:explanation][:'z.rb'].first[:before] = 'wrong'
      assert_equal 'different inputs', assert_raises(RuntimeError) { audit.recheck(stale) }.message
      steps = report[:prefixes].fetch('a.rb')
      assert_equal(%w[matched held], steps.map { |item| item[:status] })
      assert_equal(%w[prism_numeric_predicates prism_guards], steps.map { |item| item[:parent] })
      File.write(File.join(dir, 'endpoints.json'), JSON.generate(report))
      checks = CopAudit::VerifyGroups.new(dir, BIN)
      groups = checks.run
      assert_equal([[['z.rb'], true], [['a.rb'], false]], groups.map { |row| row.values_at(:paths, :verified) })
      assert_equal(['z.rb'], checks.withhold.map { |row| row[:path] })
      bodies = CopAudit::HistoryBodies.new(dir).run.fetch(0)
      assert_equal ['empty'], bodies[:earlier].values
      assert_equal ['empty'], bodies[:added].values
      assert_equal bodies[:earlier].keys, bodies[:shared_over_history]
      assert bodies[:same_final_union]
    end
  end

  private

  def histories(source, held: false, terms: ['numeric-predicates'])
    Dir.mktmpdir('number-history-') do |dir|
      laws = File.join(dir, 'laws')
      File.write(laws, "#{terms.join("\n")}\n")
      @flags = [*FLAGS, "--assume=#{terms.join(',')}"]
      project({ 'a.rb' => source, 'z.rb' => "def none(xs) = xs.length == 0\n" }) do
        %w[cop all].each do |mode|
          dest = File.join(dir, mode)
          Dir.mkdir(dest)
          work = File.join(dest, 'work')
          # Copy committed objects only. Git can remove maintenance.lock
          # while a recursive filesystem copy is walking the object store.
          git('clone', '-q', '--no-local', '-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid',
              '-c', 'core.hooksPath=.git/local-hooks', '-c', 'commit.gpgsign=false', Dir.pwd, work)
          Dir.chdir(work) { run_mode(dest, mode, held) }
        end
      end
      yield dir, CopAudit::DeclaredHistory.new(dir, BIN, laws)
    end
  end

  def run_mode(dest, mode, held)
    start = git('rev-parse', 'HEAD')
    reject = held && mode == 'all'
    capture(dest, 'create', reject, ONLY, "--commit=#{mode}")
    return assert_equal(start, git('rev-parse', 'HEAD')) if reject

    capture(dest, 'verify', false, "--verify=#{mode}", "#{start}..HEAD")
    if mode == 'cop'
      capture(dest, 'direct', held, '--verify=all', "#{start}..HEAD")
    else
      capture(dest, 'parents', false, '--verify=cop', "#{start}..HEAD")
    end
  end

  def capture(dest, name, reject, *args)
    out = StringIO.new
    err = StringIO.new
    code = Queneau::CLI.run([*@flags, *args], out: out, err: err)
    assert_equal(reject ? 2 : 0, code, err.string)
    File.write(File.join(dest, "#{name}.jsonl"), out.string)
    File.write(File.join(dest, "#{name}.err"), err.string)
  end
end
