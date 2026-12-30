# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/flow_check/mri/local_states'

# Real MRI binaries and the packaged checker. No RuboCop names participate
# in the verifier-level tests.
class LeanLawsTest < RepoTest
  BASE = %w[exception-construction non-false:lstat! numeric-predicates string-concatenation].freeze
  ALIASES_AND_SLICES = %w[program-name-alias hash-key-alias endless-slice].freeze
  DECLARED = (BASE + ALIASES_AND_SLICES + %w[exception:App::Error non-nil:value truthy:ready? number:n number:@offset
                                             string:user utf8:path]).freeze

  def test_repeated_literal_objects_keep_distinct_references_with_an_unrelated_catalog
    values = ['(1..2)', '(1...2)', '(1..-1)', '[1, 2]', '[:a, :a]']
    inputs = values.map do |literal|
      prefix = "[#{literal}, #{literal}, #{literal}, "
      ["#{prefix}x > 0]", "#{prefix}x.positive?]"]
    end
    base = %w[numeric-predicates number:x]
    check_pairs('numeric_predicates', inputs, base)
    %w[unobserved-forward-jumps unobserved-branch-polls literal-interpolation].each do |law|
      check_pairs('numeric_predicates', inputs, [*base, law])
      changed = inputs.map { |before, after| [before, after.sub(/1|:a/, '3')] }
      held(changed, [*base, law])
    end
  end

  def test_stable_reads_are_checked_on_every_arm_and_in_both_directions
    choices = ['if flag; %s1; else; %s3; end', 'if flag; %s1; elsif other; %s2; else; %s3; end',
               'case choose; when 1; %s1; else; %s3; end']
    %w[amount @amount @@amount $amount n].each do |name|
      pairs = choices.map { |code| [code.gsub('%s', "#{name} + "), "#{name} + (#{code.gsub('%s', '')})"] }
      polls = %w[unobserved-branch-polls unobserved-forward-jumps]
      key = name == 'n' ? 'local:n' : name
      laws = [*polls, "stable-read:#{key}"]
      check_pairs('combined', pairs + pairs.map(&:reverse), laws)
      held pairs, [*polls, 'stable-read:other']
      held pairs, polls + ["pure:#{name}"] unless name == 'n'
      held pairs, laws - ['unobserved-forward-jumps']
      held pairs.map { |a, b| [a, b.sub('3', '4')] }, laws
      held pairs.map { |a, b| [a, b.sub('flag', 'other').sub('choose', 'other')] }, laws
    end
  end

  def test_suspended_operand_does_not_authorize_a_changed_assignment_or_a_skipped_test
    both = %w[unobserved-branch-polls unobserved-forward-jumps closed-captures]
    pairs = [['if ready; n += 1; else; n += 2; end', 'n += if ready; 1; else; 2; end']]
    laws = [*both, 'stable-read:local:n']
    check_pairs('combined', pairs, laws)
    held pairs, [*both, 'stable-read:n']
    check_pairs('combined', pairs, laws - ['closed-captures'])
    local = pairs.map { |pair| pair.map { |code| code.gsub(/\bn\b/, 'bar') } }
    check_pairs('combined', local, [*both, 'stable-read:local:bar'])
    held local, [*(both - ['closed-captures']), 'stable-read:local:bar']
    held pairs.map { |a, b| [a.sub('else; n', 'else; x'), b] }, [*laws, 'stable-read:local:x']
    held pairs.map { |a, b| [a.sub('ready', '(n = change)'), b.sub('ready', '(n = change)')] }, laws
    %w[||= &&=].each { |op| held pairs.map { |pair| pair.map { |s| s.gsub('+=', op) } }, laws }
  end

  def test_closed_captures_require_exact_stores_and_no_reader_of_the_changed_slot
    laws = LocalStates::FORWARD
    pairs = lambda do |kind|
      LocalStates::OFFSETS.map { |n| [0, 1].map { |side| LocalStates.expression(kind, side, n) } }
    end
    simple = pairs.call(:direct)
    held(simple, laws.take(1))
    check_pairs('unobserved_forward_jumps', simple, laws)
    check_pairs('unobserved_forward_jumps', simple.map(&:reverse), laws)
    check_pairs('unobserved_forward_jumps', pairs.call(:other), laws)
    held(pairs.call(:capture) + pairs.call(:nested), laws)
    held(simple.map { |x, y| [x, y.sub(/\b2\b$/, '3')] }, laws)
    extra = ['binding', 'eval(src)', 'def another; value = 1; -> { value }; end']
    held(extra.map { |tail| simple.first.map { |src| "#{src}; #{tail}" } }, laws)
  end

  def test_closed_captures_compose_with_repeated_reads_on_a_conditional_edge
    laws = %w[unobserved-branch-polls closed-captures pure:source]
    pair = ['if source; value = source; else; value = 0; end', 'value = source || 0']
    check_pairs('combined', [pair], laws)
    held([pair], laws - ['closed-captures'])
    held([pair], laws - ['pure:source'])
    all = [*laws, 'unobserved-forward-jumps']
    check_pairs('combined', [pair.map { |src| "#{src}; value" }], all)
    held([pair.map { |src| "#{src}; Ractor.make_shareable(-> { value }).call" }], all)
  end

  def test_an_external_observer_can_break_the_closed_capture_assumption
    targets = [0, 1].map { |side| Class.new.tap { |t| t.class_eval(LocalStates.definition(:late, side)) } }
    assert_equal([1, 1], targets.map { |target| target.probe(true) })
    assert_equal([:isolated, 1], targets.map { |target| LocalStates.outcome(:late, target, true) })
  end

  def test_replay_preserves_reassignment_information_even_with_an_unobserved_poll
    laws = %w[unobserved-branch-polls unobserved-forward-jumps pure:source]
    tail = 'Ractor.make_shareable(-> { value }).call'
    held([["if source; value = source; else; value = 0; end; #{tail}", "value = source || 0; #{tail}"]], laws)
  end

  def test_nested_negation_does_not_require_a_return_contract_even_when_supplied
    pairs = [['unless foo && bar; work; end if baz', 'if baz && !(foo && bar); work; end'],
             ['if foo; work unless bar && baz; end', 'if foo && !(bar && baz); work; end']]
    base = %w[boolean-negation unobserved-branch-polls]
    extra = %w[truthy:foo truthy:bar non-nil:bar pure:bar]
    check_pairs('combined', pairs, base)
    check_pairs('combined', pairs, base + extra)
    check_pairs('combined', pairs, extra.reverse + base)
    held(pairs, extra + ['unobserved-branch-polls'])
  end

  def test_information_from_an_earlier_taken_branch_survives_the_next_test
    forms = ['x && ((y && maybe?) || result?)', '((x || y) && maybe?) && result?']
    laws = %w[unobserved-branch-polls unobserved-forward-jumps boolean:maybe? boolean:result? non-nil:y]
    expr = forms.last
    check_pairs('combined', [["#{expr} ? true : false", expr]], laws)
    held([["#{expr} ? true : false", expr]], laws - ['non-nil:y'])
    first = forms.first.sub('x', 'first')
    check_pairs('combined', [["save(#{first} ? true : false)", "save(#{first})"]], laws + ['non-nil:first'])
    held([["#{first} ? true : false", first]], laws)
  end

  def test_short_circuits_need_contracts_only_for_values_that_escape
    poll = 'unobserved-branch-polls'
    inverse = [['x && ready? ? false : true', '!(x && ready?)'],
               ['x || ready? ? false : true', '!(x || ready?)']]
    check_pairs('combined', inverse, [poll, 'boolean-negation'])
    held(inverse, [poll, 'boolean:ready?'])
    first = [['x && ready? || done? ? true : false', 'x && ready? || done?']]
    check_pairs('combined', first, [poll, 'boolean:ready?', 'boolean:done?'])
    held(first, [poll, 'boolean:done?'])
    pairs = [['(x || value) && done? ? true : false', '(x || value) && done?'],
             ['value && done? ? true : false', 'value && done?']]
    check_pairs('combined', pairs, [poll, 'non-nil:value', 'boolean:done?'])
    held(pairs, [poll, 'non-false:value', 'boolean:done?'])
    held(pairs, [poll, 'non-nil:value', 'non-nil:done?'])
  end

  def test_short_circuits_with_shared_joins_and_multiple_results
    laws = %w[unobserved-branch-polls boolean-negation boolean:ready? boolean:done? non-nil:value]
    check_pairs('combined', [['ready? && value && done? ? true : false', 'ready? && value && done?'],
                             ['ready? || (value && done?) ? true : false', 'ready? || (value && done?)']], laws)
    pairs = [['value = ready? || done? ? true : false', 'value = ready? || done?'],
             ['[x && ready? ? false : true, n || path ? false : true]', '[!(x && ready?), !(n || path)]']]
    check_pairs('combined', pairs, [*laws, 'unobserved-forward-jumps'])
    held(pairs, laws)
    held([['ready? && done? ? true : false', 'done? && ready?'],
          ['ready? || done? ? true : false', 'ready? && done?'],
          ['x || ready? ? true : false', 'x || ready?'],
          ['ready? || value ? true : false', 'ready? || value'],
          ['ready? || (value && done?) ? true : false', '(ready? || value) && done?'],
          ['x && ready? ? false : true', '!x && ready?'],
          ['x && ready? ? false : true', '!(x && done?)'],
          ['value = ready? || done? ? true : false', 'value = ready? || other?']], [*laws, 'unobserved-forward-jumps'])
  end

  def test_boolean_return_and_negation_are_different_contracts
    poll = 'unobserved-branch-polls'
    inverse = [['x ? false : true', '!x'], ['result ? false : true', '!result']]
    check_pairs('combined', inverse, [poll, 'boolean-negation'])
    held(inverse, [poll, 'boolean:result'])
    positive = [['result ? true : false', 'result'], ['result ? true : value', 'result || value']]
    check_pairs('combined', positive, [poll, 'boolean:result'])
    held(positive, ['boolean:result'])
    %w[boolean-negation non-false:result non-nil:result truthy:result pure:result boolean:result/1].each do |arg|
      held(positive, [poll, arg])
    end
    primitive = [['x.nil? ? true : false', 'x.nil?'], ['x.nil? ? true : value', 'x.nil? || value'],
                 ['x == nil ? true : false', 'x == nil'], ['x != nil ? true : value', 'x != nil || value']]
    check_pairs('combined', primitive, [poll, 'nil-comparison'])
    held(primitive, [poll, 'boolean-negation'])
  end

  def test_boolean_calls_preserve_arguments_and_blocks
    laws = %w[unobserved-branch-polls boolean:ready?/1 boolean:match?/0/block boolean:ok?/0/blockarg boolean:</1]
    examples = ['ready?(x)', 'user.match? { x }', 'ok?(&x)', 'x < 42']
    check_pairs('combined', examples.map { |x| ["#{x} ? true : false", x] }, laws)
    held([['ready?(x) ? true : false', 'ready?(user)'],
          ['ready? ? true : false', 'ready?'],
          ['user.match? { x } ? true : false', 'user.match? { n }'],
          ['user.match?(&x) ? true : false', 'user.match?(&x)'],
          ['ok? { x } ? true : false', 'ok? { x }'],
          ['x < 42 ? true : false', 'x < 41']], laws)
  end

  def test_boolean_arms_compose_with_handlers_and_distinct_jump_polls
    laws = %w[unobserved-branch-polls boolean:ready? unobserved-forward-jumps boolean-negation]
    pairs = [['value = ready? ? true : false', 'value = ready?'],
             ['[ready? ? true : false, x ? false : true]', '[ready?, !x]'],
             ['begin; ready? ? true : false; ensure; cleanup; end', 'begin; ready?; ensure; cleanup; end']]
    check_pairs('combined', pairs, laws)
    held(pairs, laws - ['unobserved-forward-jumps'])
    held([['ready? ? true : true', 'ready?'],
          ['ready? ? false : false', 'ready?'],
          ['ready? ? false : true', 'ready?'],
          ['ready? ? true : false', '!ready?'],
          ['ready? ? true : other', 'ready? || x'],
          ['begin; ready? ? true : false; ensure; cleanup; end', 'begin; ready?; ensure; other; end']], laws)
  end

  def test_private_cache_counts_follow_the_checked_reads_and_writes
    read = %w[unobserved-branch-polls pure:@job]
    pairs = [['@job ? @job : other', '@job || other'],
             ['@dest = @job ? @job : other; @dest', '@dest = @job || other; @dest'],
             ['[@job ? @job : other, defined?(@dest)]', '[@job || other, defined?(@dest)]'],
             ['begin; @job ? @job : other; ensure; @seen = @job; end',
              'begin; @job || other; ensure; @seen = @job; end']]
    check_pairs('combined', pairs, read)
    held(pairs, %w[unobserved-branch-polls pure:@other])
    held([['@job ? @job : other', '@other || other'],
          ['@job ? @other : other', '@job || other'],
          ['@dest = @job ? @job : other; @dest', '@other = @job || other; @dest'],
          ['[@job ? @job : other, defined?(@dest)]', '[@job || other, defined?(@job)]'],
          ['begin; @job ? @job : other; ensure; @seen = @job; end',
           'begin; @job || other; ensure; @seen = @other; end']], read)
  end

  def test_joined_stores_preserve_each_assignment_and_its_receiver
    law = ['unobserved-forward-jumps']
    before = 'if n; @dest = a; else; @dest = b; end'
    after = '@dest = if n; a; else; b; end'
    check_pairs('unobserved_forward_jumps', [[before, after]], law)
    held([[before, after]], %w[unobserved-branch-polls pure:@dest])
    held([[before, '@elsewhere = if n; a; else; b; end'],
          ['if n; @dest = a; else; @elsewhere = b; end', after],
          [before, '@dest = if n; b; else; a; end'],
          ['if n; @dest = a; else; @dest = b; end; @seen = @dest',
           '@dest = if n; a; else; b; end; @seen = @other']], law)
  end

  def test_case_dispatch_can_number_the_later_write_first
    law = ['unobserved-forward-jumps']
    before = 'case n; when "yes"; @dest = a; else; @dest = b; end'
    after = '@dest = case n; when "yes"; a; else; b; end'
    check_pairs('unobserved_forward_jumps', [[before, after]], law)
    held([[before, after]], %w[unobserved-branch-polls pure:@dest])
    held([[before, after.sub('"yes"', '"no"')], [before, after.sub('@dest', '@other')],
          [before.sub('@dest', '@other'), after], [before, after.sub('; a;', '; b;')]], law)
  end

  def test_unlinked_tails_after_return_or_a_loop_entry_still_need_matching_instructions
    pairs = [["if b\n  b\nelse\n  c while d\nend", 'b || (c while d)'],
             ['x = if b then b else return 1 end', 'x = b || (return 1)']]
    laws = %w[unobserved-branch-polls pure:b]
    check_pairs('combined', pairs, laws)
    check_pairs('combined', pairs, %w[unobserved-branch-polls unobserved-repeat:b])
    laws.each { |law| held(pairs, [law]) }
    held([[pairs.first.first, 'b || (c until d)'], [pairs.first.first, 'b || (d while c)'],
          [pairs.last.first, 'x = b || (return 2)'],
          [pairs.last.first, 'x = b || 1']], laws)
  end

  def test_nil_is_distinct_from_false_when_a_path_bypasses_a_predicate
    calls = ['a&.ready?(value)', 'a&.b&.ready?(value)', 'a&.b&.c&.ready?(value)']
    pairs = calls.map { |s| ["#{s} ? true : other", "#{s} || other"] }
    poll = 'unobserved-branch-polls'
    boolean = 'boolean:ready?/1'
    laws = [poll, boolean]
    check_pairs('combined', pairs, laws)
    [[], [poll], [boolean], [poll, 'boolean:ready?'], [poll, 'truthy:ready?/1']].each { |args| held(pairs, args) }
    held(pairs.flat_map do |before, after|
      [after.sub('&.', '.'), after.sub('value', 'extra'), after.sub('other', 'changed'),
       after.sub('ready?', 'test?'), after.sub('||', '&&')].map { |v| [before, v] }
    end, laws)
  end

  def test_unmarked_nil_tests_keep_their_local_result_proof
    poll = 'unobserved-branch-polls'
    fallbacks = { to_s: "''", to_i: '0', to_a: '[]', to_h: '{}', to_f: '0.0' }
    pairs = fallbacks.map { |name, empty| ["foo&.#{name} || #{empty}", "foo.#{name}"] }
    returns = %w[truthy:to_i truthy:to_a truthy:to_h truthy:to_f string-conversion]
    check_pairs('combined', pairs, [poll, 'truthy:foo', *returns])
    held(pairs, ['truthy:foo', *returns])
    held(pairs, [poll, *returns])
    held(pairs, [poll, 'truthy:foo'])
  end

  def test_switching_the_taken_edge_needs_no_assumption_on_the_value_of_the_test
    before = "if source\n  finish\nelse\n  prepare\n  finish\nend"
    after = "if source\nelse\n  prepare\nend\nfinish"
    pairs = [[before, after], ["tasks.each { #{before} }", "tasks.each { #{after} }"]]
    poll = ['unobserved-branch-polls']
    check_pairs('combined', pairs, poll)
    held(pairs, [])
    held(pairs, %w[unobserved-forward-jumps boolean:source pure:finish])
    held([[before, after.sub('source', 'other')], [before, after.sub('if', 'unless')],
          [before, after.sub('finish', 'changed')], [before, after.sub('prepare', 'changed')],
          [before, after.sub('prepare', 'finish')]], poll)
  end

  def test_replaying_one_arm_needs_no_result_restriction
    poll = 'unobserved-branch-polls'
    local = [['x ? x : fallback', 'x || fallback'],
             ['n = x ? x : fallback', 'n = x || fallback'],
             ['(x ? x : fallback).ok', '(x || fallback).ok']]
    check_pairs('combined', local, [poll])
    held(local, %w[truthy:local:x unobserved-forward-jumps])
    calls = [['b ? b : c', 'b || c'], ['n = b ? b : c', 'n = b || c'],
             ['unless b; c; else; b; end', 'b || c'], ['b ? b : (c || d)', 'b || (c || d)'],
             ['[b ? b : c, x ? x : other]', '[b || c, x || other]']]
    %w[pure:b unobserved-repeat:b].each do |assumption|
      check_pairs('combined', calls, [poll, assumption])
      held(calls, [assumption])
    end
    held(calls, [poll])
    held(calls, [poll, 'truthy:b'])
    held(calls, [poll, 'pure:c'])
    held([['b ? b : c', 'b || d'],
          ['b ? c : c', 'b || c'],
          ['x ? n : c', 'x || c'],
          ['b ? b : c', 'b && c'],
          ['b ? b : c', 'other || c'],
          ['b ? b : c', 'b || c; another'],
          ['b ? b : c', 'b || c(1)'],
          ['b ? b : c', 'b || c { touch }'],
          ['b { true } ? b { true } : c', 'b { true } || c'],
          ['b ? b : c', 'b || (c rescue d)']], [poll, 'pure:b', 'pure:c'])
  end

  def test_replaying_a_path_checks_each_receiver_argument_and_operator
    poll = 'unobserved-branch-polls'
    examples = {
      %w[pure:b pure:[]/1] => ['n = b[:x] ? b[:x] : b[:y]', 'n = b[:x] || b[:y]'],
      %w[pure:b pure:x] => ['b.x ? b.x : c', 'b.x || c'],
      %w[pure:b/1] => ['b(x) ? b(x) : c', 'b(x) || c']
    }
    examples.each do |laws, pair|
      check_pairs('combined', [pair], [poll, *laws])
      laws.each { |law| held([pair], [poll, *(laws - [law])]) }
    end
    held([['b(x) ? b(n) : c', 'b(x) || c'],
          ['b(x) ? b(x) : c', 'b(n) || c'],
          ['b.x ? b.y : c', 'b.x || c'],
          ['n = b[:x] ? b[:y] : b[:y]', 'n = b[:x] || b[:y]']], [poll, *examples.keys.flatten.uniq, 'pure:y'])
  end

  def test_shared_execution_rechecks_both_arms_and_the_surrounding_context
    laws = %w[pure:foo numeric-predicates number:n unobserved-branch-polls truthy:to_s]
    inputs = [
      ['[foo ? foo : x.to_s || fallback, n > 0]', '[foo || x.to_s, n.positive?]'],
      ['[n > 0, foo ? foo : x.to_s || fallback]', '[n.positive?, foo || x.to_s]'],
      ['[foo ? foo : bar, n > 0, x.to_s || fallback]', '[foo || bar, n.positive?, x.to_s]']
    ]
    check_pairs('combined', inputs, laws)
    %w[pure:foo number:n truthy:to_s unobserved-branch-polls].each { |law| held(inputs, laws - [law]) }
    held(inputs.map { |pair| pair.map { |text| "n = nil; #{text}" } }, laws)
  end

  def test_branch_polls_require_a_truthy_result_and_match_all_other_steps
    poll = 'unobserved-branch-polls'
    laws = [poll, 'truthy:to_s']
    pairs = [
      ['x.to_s || fallback', 'x.to_s'],
      ['x.to_s or fallback', 'x.to_s'],
      ['foo || x.to_s || fallback', 'foo || x.to_s'],
      ['x.to_s || fallback || other_fallback', 'x.to_s'],
      ['x.to_s || fallback; final', 'x.to_s; final'],
      ['[x.to_s || fallback, x.to_s || other]', '[x.to_s, x.to_s]'],
      ['(x.to_s || fallback).foo', 'x.to_s.foo'],
      ['(x.to_s || fallback) && other', 'x.to_s && other'],
      ['begin; x.to_s || fallback; rescue; alt; ensure; finish; end',
       'begin; x.to_s; rescue; alt; ensure; finish; end'],
      ['x.to_s || [1, 2, 3]', 'x.to_s']
    ]
    check_pairs('combined', pairs + pairs.map(&:reverse), laws)
    check_pairs('combined', pairs, [poll, 'string-conversion'])
    [[poll], %w[truthy:to_s], %w[truthy:to_s unobserved-forward-jumps],
     [poll, 'non-nil:to_s'], [poll, 'non-false:to_s'], [poll, 'truthy:to_s/1']].each do |args|
      held(pairs, args)
    end
    held([['x.to_s || fallback', 'y.to_s'],
          ['x.to_s || fallback', 'x.to_i'],
          ['x.to_s || fallback', 'x.to_s; other'],
          ['x.to_s || fallback', 'x.to_s && fallback'],
          ['x.to_s || fallback', 'x.to_s(1)'],
          ['x.to_s(1) || fallback', 'x.to_s(1)'],
          ['foo || x.to_s || fallback', 'x.to_s'],
          ['foo || x.to_s || fallback', 'bar || x.to_s'],
          ['(x.to_s || fallback).foo', 'x.to_s.bar'],
          ['x.to_s || fallback; final', 'x.to_s; other']], laws)
  end

  def test_branch_polls_compose_with_other_intervals_without_bypassing_entry_checks
    base = %w[unobserved-branch-polls truthy:to_s]
    decls = %w[numeric-predicates number:n]
    pairs = [['n = 3; [n > 0, x.to_s || fallback]', 'n = 3; [n.positive?, x.to_s]'],
             ['[x.to_s || fallback, n > 0]', '[x.to_s, n.positive?]']]
    check_pairs('combined', pairs, base + decls)
    held(pairs, base)
    held(pairs, decls)
    held(pairs.map { |p| p.map { |s| "n = nil; #{s.delete_prefix('n = 3; ')}" } }, base + decls)
    guards = [['foo&.to_s || fallback', 'foo.to_s']]
    check_pairs('combined', guards, [*base, 'truthy:foo'])
    held(guards, base)
    held(guards, %w[truthy:foo truthy:to_s])
  end

  def test_input_contracts_conflicting_with_a_known_literal_are_held
    laws = %w[unobserved-forward-jumps numeric-predicates number:n integer-order:n non-false:local:n]
    conflicts = [
      ['n = nil; n > 0', 'n = nil; n.positive?'],
      ['n = false; n && n.to_s', 'n = false; n&.to_s'],
      ['n = false; n = true if x; n && n.to_s', 'n = false; n = true if x; n&.to_s'],
      ['n = false; 0 < n', 'n = false; n > 0'],
      ['n = nil; n > 0 if x', 'n = nil; n.positive? if x'],
      ['n = 1; n = nil if x; n > 0', 'n = 1; n = nil if x; n.positive?'],
      ['n = 1; n = true if x; n > 0 if n', 'n = 1; n = true if x; n.positive? if n'],
      ['n = false; if x; a; n > 0; else; b; n > 0; end',
       'n = false; if x; a; else; b; end; n.positive?'],
      ['n = false if x; n && n.to_s', 'n = false if x; n&.to_s'],
      ['n = false; if x; a; n && n.to_s; else; b; n && n.to_s; end',
       'n = false; if x; a; else; b; end; n&.to_s']
    ]
    held(conflicts, laws)
    check_pairs('integer_order', [['n = 3; 0 < n', 'n = 3; n > 0']], laws)
    valid = [
      ['n = nil; n > 0 if n', 'n = nil; n.positive? if n'],
      ['n = 1; n = nil if x; n > 0 if n', 'n = 1; n = nil if x; n.positive? if n'],
      ['n = nil; n = 2; n > 0', 'n = nil; n = 2; n.positive?']
    ]
    check_pairs('numeric_predicates', valid, laws)
    mixed = [
      ['n = 1; if x; a; n > 0; else; b; n > 0; end', 'n = 1; if x; a; else; b; end; n.positive?'],
      ['n = nil; if x; a; n && n.to_s; else; b; n && n.to_s; end',
       'n = nil; if x; a; else; b; end; n&.to_s']
    ]
    check_pairs('combined', mixed, laws)
  end

  # rubocop:disable Lint/InterpolationCheck
  def test_unobserved_forward_jumps_require_matching_both_arms_and_every_other_instruction
    law = ['unobserved-forward-jumps']
    inputs = [
      ['if n; x = 1; else; x = 2; end', 'x = if n; 1; else; 2; end'],
      ['if n; $x = a; else; $x = b; end', '$x = if n; a; else; b; end'],
      ['if n; a; finish; elsif x; b; finish; else; c; finish; end', 'if n; a; elsif x; b; else; c; end; finish'],
      ['if n; a; fn(1); else; b; fn(1); end', 'if n; a; else; b; end; fn(1)']
    ]
    both = inputs + inputs.map(&:reverse)
    check_pairs('unobserved_forward_jumps', both, law)
    held(both, ['literal-interpolation'])
    first, second, third, last = inputs
    changes = [[first.first, first.last.sub('1', '3')],
               [first.first, first.last.sub('if n', 'if user')],
               [second.first, second.last.sub('$x', '$other')],
               [second.first, second.last.sub('else; b', 'else; a')],
               [third.first, third.last.sub('finish', 'other')],
               [last.first, last.last.sub('fn(1)', 'fn(2)')],
               [last.first, last.last.sub('a;', 'a; another;')],
               ['if n; value = 1; else; value = 2; end', 'value = if n; 1; else; 2; end'],
               ['if n; value = 1; else; value = 2; end; Ractor.make_shareable(-> { value })',
                'value = if n; 1; else; 2; end; Ractor.make_shareable(-> { value })'],
               ['"#{x}/#{42}"', '"#{x}/42"']]
    held(changes + changes.map(&:reverse), law)
  end

  def test_forward_jumps_compose_with_checked_intervals_on_either_arm_or_the_condition
    jump = 'unobserved-forward-jumps'
    laws = %w[numeric-predicates number:n number:user hash-key-alias program-name-alias
              literal-interpolation nil-comparison identity:Integer:itself non-nil:val
              non-false:local:n non-false:local:user method-alias:Integer:day:days
              endless-slice pure:really truthy:really returns:val:Integer]
    inputs = [
      ['if n > 0; x = 1; else; x = 2; end', 'x = if n.positive?; 1; else; 2; end'],
      ['if path; x = n > 0; else; x = user > 0; end', 'x = if path; n.positive?; else; user.positive?; end'],
      ['if path; x = n > 0; else; x = false; end', 'x = if path; n.positive?; else; false; end'],
      ['if path; a; n > 0; else; b; n > 0; end', 'if path; a; else; b; end; n.positive?'],
      ['if path; a; n.has_key?(:x); else; b; n.has_key?(:x); end', 'if path; a; else; b; end; n.key?(:x)'],
      ['if path; x = $0; else; x = $0; end', 'x = if path; $PROGRAM_NAME; else; $PROGRAM_NAME; end'],
      ['if path; x = n.has_key?(:a); else; x = n.has_key?(:b); end', 'x = if path; n.key?(:a); else; n.key?(:b); end'],
      ['if path; x = "a#{1}#{n}"; else; x = "b#{2}#{n}"; end', 'x = if path; "a1#{n}"; else; "b2#{n}"; end'],
      ['if path; x = n == nil; else; x = user == nil; end', 'x = if path; n.nil?; else; user.nil?; end'],
      ['if path; x = 1.itself; else; x = 2.itself; end', 'x = if path; 1; else; 2; end'],
      ['if path; x = val.itself; else; x = val.itself; end', 'x = if path; val; else; val; end'],
      ['if path; x = val&.ok; else; x = val&.other; end', 'x = if path; val.ok; else; val.other; end'],
      ['if path; x = n && n.run; else; x = user && user.run; end', 'x = if path; n&.run; else; user&.run; end'],
      ['if path; x = 1.day; else; x = 2.day; end', 'x = if path; 1.days; else; 2.days; end'],
      ['if path; x = n[1..-1]; else; x = n[2..-1]; end', 'x = if path; n[1..]; else; n[2..]; end'],
      ['if really && really.good; x = n > 0; else; x = user < 0; end',
       'x = if really&.good; n.positive?; else; user.negative?; end']
    ]
    args = [jump, *laws]
    check_pairs('combined', inputs, args)
    held(inputs, laws)
    held(inputs, [jump])
    held([inputs.last], args - ['truthy:really'] + ['non-false:really'])
    held([inputs[10]], args - ['returns:val:Integer'])
    held([['if path; x = n.itself; else; x = user.itself; end', 'x = if path; n; else; user; end'],
          [inputs[1].first, inputs[1].last.sub('user.positive?', 'user.negative?')],
          [inputs[3].first, inputs[3].last.sub('b;', 'b; extra;')],
          [inputs[7].first, inputs[7].last.sub('b2', 'b3')]], args)
  end

  def test_literal_interpolation_aligns_arbitrary_numbers_of_parts_and_calls
    inputs = [['"#{x}/#{42}"', '"#{x}/42"'],
              ['"#{-1} #{x} #{0x123} #{x} #{nil}a"', '"-1 #{x} 291 #{x} a"'],
              ['"#{2}#{1}#{0}#{x}"', '"210#{x}"'],
              ['"#{true}#{false}#{:alpha}#{1..2}#{x}"', '"truefalsealpha1..2#{x}"'],
              ['"#{1}#{foo(x.id)}#{nil}#{bar(42)}#{-2}"', '"1#{foo(x.id)}#{bar(42)}-2"'],
              ['"日#{1}本#{x}語"', '"日1本#{x}語"'],
              ['"#{x}#{..2}"', '"#{x}..2"'],
              ['["a", "#{:a}#{x}", :a, { x: "a" }]', '["a", "a#{x}", :a, { x: "a" }]']]
    law = ['literal-interpolation']
    check_pairs('literal_interpolation', inputs, law)
    held(inputs, ['string-conversion'])
    held([['"#{1}#{a}#{2}#{b}"', '"1#{b}2#{a}"'],
          ['"#{1}#{a}#{2}#{b}"', '"1#{a}3#{b}"'],
          ['"#{1}#{a}#{2}#{a}"', '"1#{a}2"'],
          ['"#{x(1)}#{2}"', '"#{x(2)}2"'],
          ['"#{a}#{1}"', '"#{a()}1"'],
          ['"#{x}#{1.5}"', '"#{x}1.6"'],
          ['"#{x}#{1...2}"', '"#{x}1..2"'],
          ['"#{x}/#{%i[s1 s2]}"', '"#{x}/[\"s1\", \"s2\"]"'],
          ['"#{x}/#{{foo: 1}}"', '"#{x}/{:foo=>1}"'],
          ['"#{1}"', '"1"'],
          ['using Overrides; "#{1}#{x}"', 'using Overrides; "1#{x}"']], law)
  end

  def test_array_interpolation_checks_every_inspected_element
    printable = (32..126).map { |b| [b.chr] }
    more = [[], %i[s1 s2], [true, nil, 42, false, :x], [1, 'x', false], ['#{x}', '#@x', '#$x'], ['a', 'b', 'a']]
    ends = [nil, -(2**62), -1, 0, 1, (2**62) - 1]
    bounds = ends.product(ends, [true, false]).map { |a, b, exclusive| [Range.new(a, b, exclusive)] }
    pairs = (printable + more + bounds).map do |values|
      ["\"\#{x}/\#{#{values.inspect}}\"", "\"\#{x}/#{values.inspect.dump.delete_prefix('"')}"]
    end
    args = ['literal-interpolation']
    check_pairs('literal_interpolation', pairs, args)
    held(pairs.map { |src, dest| [src, dest.sub('[', '{')] }, args)
    held([['"#{x}/#{%i[s1 s2]}"', '"#{x}/[\"s1\", \"s2\"]"'],
          ['"#{x}/#{[1, 2]}"', '"#{x}/[2, 1]"'],
          ['"#{x}/#{[nil..nil]}"', '"#{x}/[..]"'],
          ['"#{x}/#{[nil]}"', '"#{x}/[]"'],
          ['"#{x}/#{[side_effect]}"', '"#{x}/[1]"'],
          ['"#{x}/#{%w[#{v1}]}"', '"#{x}/[\"#{v1}\"]"']], args)
  end

  def test_literal_catalog_keeps_each_original_reference_and_combines_with_other_laws
    args = %w[literal-interpolation array-index integer-order:n]
    pair = ['["a", "#{:a}#{user}", :a, x[1..x.size - 2], 42 == n, { x: "a" }]',
            '["a", "a#{user}", :a, x[1..-2], n == 42, { x: "a" }]']
    check_pairs('combined', [pair], args)
    args.each { |law| held([pair], args - [law]) }
    variants = [pair.last.sub('"a"', '"b"'), pair.last.sub(':a', ':b'), pair.last.sub('1..', '2..'),
                pair.last.sub('x: "a"', 'x: "b"'), pair.last.sub('42', '43'), pair.last.sub('user', 'path')]
    held(variants.map { |replacement| [pair.first, replacement] }, args)
  end

  # rubocop:enable Lint/InterpolationCheck
  def test_negative_offsets_are_uniform_over_all_array_lengths
    cases = (-8..8).to_a.product((1..9).to_a, %w[.. ...])
    pairs = cases.map { |s, k, op| ["x[#{s}#{op}x.size - #{k}]", "x[#{s}#{op}-#{k}]"] }
    decisions = compare(pairs, ['array-index'])
    cases.zip(decisions).each do |(start, k, op), result|
      # Distinct elements distinguish different positions. Include nil
      # vs an empty array, both sides of k and the witness at k-1.
      uniform = (0..(k + 2)).all? do |n|
        a = (0...n).to_a
        a[Range.new(start, n - k, op == '...')] == a[Range.new(start, -k, op == '...')]
      end
      assert_equal uniform, result.matched_by == 'prism_array_index', [start, k, op].inspect
    end
  end

  def test_only_checked_array_arguments_and_repeatable_receiver_programs_can_disappear
    laws = %w[array-index pure:items pure:fetch/1 pure:key pure:id]
    nested = ['x.fetch(key.id)[x.fetch(key.id).length - 1]', 'x.fetch(key.id)[-1]']
    check_pairs('array_index', [nested, ['self[length - 1]', 'self[-1]'],
                                ['items[1..items.size - 2]', 'items[1..-2]'],
                                ['2.times { n.times { x[x.count - 1] } }', '2.times { n.times { x[-1] } }'],
                                ['x[0..x.count - 1]', 'x[0..-1]'],
                                ['[x[x.size - 1], x[0...x.count - 2]]', '[x[-1], x[0...-2]]']], laws)
    (laws - ['pure:items']).each { |law| held([nested], laws - [law]) }
    held([['x[x.size - 2]', 'x[-2]'], ['x[x.length - 0]', 'x[0]'], ['x[x.size - 1]', 'x[1]'],
          ['x[0..x.length - 2]', 'x[0..-2]'], ['x[1..x.size - 2]', 'x[1...-2]'],
          ['x[1...x.count - 2]', 'x[2...-2]'], ['x[1..x.size - 2]', 'x[1..-3]'],
          ['x[1..x.size - 2]', 'x[1..]'], ['x[x.count(1) - 1]', 'x[-1]'],
          ['x[x.count { true } - 1]', 'x[-1]'], ['x[x.bytesize - 1]', 'x[-1]'],
          ['x[x.size - 1.0]', 'x[-1]'], ['x[x.size + 1]', 'x[-1]'],
          ['x[n.size - 1]', 'x[-1]'], ['x[x.length - 1]', 'n[-1]'],
          ['items[items().size - 1]', 'items[-1]'], ['x[x.size - 1]', 'x[-1]; work'],
          ['items.shuffle[1..items.shuffle.length - 2]', 'items.shuffle[1..-2]'],
          ['x.fetch(1)[x.fetch(2).size - 1]', 'x.fetch(1)[-1]'],
          ['[x[x.size - 1], -1]', '[x[-1], 1]'],
          ['[x[0...x.size - 2], 0..-2]', '[x[0...-2], 0...-2]'],
          ['[x[0...x.size - 2], 1..-2]', '[x[0...-2], 2..-2]'],
          ['[x[x.size - 1], :length]', '[x[-1], :size]']], laws)
    check_pairs('combined', [['[x[x.size - 1], x[2..-1]]', '[x[-1], x[2..]]']], laws + ['endless-slice'])
  end

  def test_integer_order_applies_only_at_the_matching_local_read_with_zero_on_the_left
    laws = %w[numeric-predicates integer-order:n]
    signs = { '<' => 'positive?', '>' => 'negative?', '==' => 'zero?' }
    grid = %w[0 1 -1 0.0].product(%w[< > == <= >= !=], signs.values)
    pairs = grid.map { |value, op, pred| ["#{value} #{op} n", "n.#{pred}"] }
    grid.zip(compare(pairs, laws)).each do |(value, op, pred), result|
      if value == '0' && signs[op] == pred
        assert_equal 'prism_numeric_predicates', result.matched_by
      else
        assert_equal 'ISeq', result.reason, [value, op, pred].inspect
      end
    end
    valid = [['0 > n', 'n.negative?'], ['work; 0 < n', 'work; n.positive?'],
             ['[n < 0, 0 > n]', '[n < 0, n.negative?]'], ['[0 < n, 0 > n]', '[n.positive?, n.negative?]']]
    check_pairs('numeric_predicates', valid, laws)
    laws.each { |term| held(valid, laws - [term]) }
    held(valid, %w[numeric-predicates integer-order:x])
    held(valid.map(&:reverse), laws)
    held([['0 > n', 'x.negative?'], ['0 > x', 'n.negative?'], ['0 > n', 'n.negative?(x)'],
          ['0 > n', 'work; n.negative?'], ['0 > n', 'n.negative? { work }'],
          ['0 > n', 'n&.negative?'], ['0 > n', 'n.negative?; work'],
          ['0 > x.n', 'x.n.negative?'], ['0 > n()', 'n().negative?'],
          ['0 > @n', '@n.negative?'], ['tap { 0 > n }', 'tap { n.negative? }'],
          ['0 > (n || x)', '(n || x).negative?']], laws)
  end

  def test_a_local_order_check_cannot_supply_another_comparison_or_a_send_with_the_same_name
    terms = %w[numeric-predicates integer-order:n]
    direct = ['n < 0', 'n.negative?']
    other = ['[n < 0, 0 > n]', '[n.negative?, n.negative?]']
    call = ['[0 > n, 0 > x.n]', '[n.negative?, x.n.negative?]']
    held([direct, other, call], terms)
    check_pairs('numeric_predicates', [direct, other], [*terms, 'number:n'])
    check_pairs('combined', [call], [*terms, 'number:n'])
  end

  def test_a_predicate_can_consume_the_result_of_exchanging_an_integer_comparison
    args = %w[numeric-predicates integer-order:length]
    ops = { '<' => 'positive?', '>' => 'negative?', '==' => 'zero?' }
    pairs = %w[x @rest_singles ARGV next_item(x)].product(ops.to_a).map do |item, (op, name)|
      ["0 #{op} #{item}.length", "#{item}.length.#{name}"]
    end
    check_pairs('combined', pairs, args)
    args.each { |law| held(pairs, args - [law]) }
    held(pairs, %w[numeric-predicates integer-order:size])
    held(pairs.map(&:reverse), args)
    list = ['[x.length == 0, 0 < x.length, 2 <= x.length]', '[x.length.zero?, x.length.positive?, x.length >= 2]']
    check_pairs('combined', [list], args)
    pair = ['0 < measure(user, x)', 'measure(user, x).positive?']
    other = %w[numeric-predicates integer-order:measure number:measure]
    check_pairs('combined', [pair], other)
    other.drop(1).each { |law| held([pair], other - [law]) }
    held([pair], ['integer-order:measure'])
    # A candidate name inferred for the local slot cannot authorize a send.
    shadow = ['measure = x.length; [measure == 0, 0 < x.measure]',
              'measure = x.length; [measure.zero?, x.measure.positive?]']
    held([shadow], %w[numeric-predicates integer-order:measure])
    check_pairs('combined', [shadow], other)
  end

  def test_a_length_contract_cannot_authorize_index_on_the_same_receiver
    terms = %w[numeric-predicates integer-order:length]
    before = '[0 < x.length, x.index(user) == 0]'
    length = '[x.length.positive?, x.index(user) == 0]'
    both = '[x.length.positive?, x.index(user).zero?]'
    check_pairs('combined', [[before, length]], terms)
    pairs = [[before, both], [length, both]]
    held(pairs, terms)
    held(pairs, terms + ['number:length'])
    # This extra premise is false for String#index on a missing substring.
    check_pairs('combined', [[before, both]], terms + ['number:index'])
    check_pairs('numeric_predicates', [[length, both]], terms + ['number:index'])
  end

  def test_only_the_matching_predicate_consumes_a_comparison_against_integer_zero
    laws = %w[numeric-predicates integer-order:length]
    valid = { '<' => 'positive?', '>' => 'negative?', '==' => 'zero?' }
    grid = %w[0 1 -1 0.0].product(%w[< > == <= >= !=], valid.values)
    pairs = grid.map { |value, op, name| ["#{value} #{op} x.length", "x.length.#{name}"] }
    matches = compare(pairs, laws)
    grid.zip(matches).each do |(value, op, name), result|
      expected = value == '0' && valid[op] == name
      assert_equal expected, result.matched_by == 'prism_combined', [value, op, name].inspect
      assert result.reason unless expected
    end
  end

  def test_the_shared_comparison_requires_the_complete_same_operand
    args = %w[numeric-predicates integer-order:length integer-order:size]
    before = '0 < next_item(x).length'
    after = 'next_item(x).length.positive?'
    altered = ['1 < next_item(x).length', '0 <= next_item(x).length', '0 == next_item(x).length',
               '0 > next_item(x).length', '0 != next_item(x).length', '0 < next_item(x).size',
               '0 < next_item(user).length', '0 < user.next_item(x).length', '0 < next_item(x).length(1)',
               'next_item(x); 0 < next_item(x).length', '0 < (next_item(x) || user).length']
    wrong = ['next_item(x).length.negative?', 'next_item(x).length.positive?(1)', 'next_item(x).length.zero?',
             'next_item(x).length.positive?; work', 'next_item(x).length.positive? { work }']
    held(altered.map { |left| [left, after] } + wrong.map { |right| [before, right] }, args)
    held([['0 < next_item(x, user).length', 'next_item(user, x).length.positive?'],
          ['0 < x.length { work }', 'x.length { work }.positive?'],
          ['0 < x&.length', 'x&.length.positive?'],
          ['0 < x.length && work', 'x.length.positive? || work']], args)
  end

  def test_nested_orders_match_each_intermediate_in_both_directions
    args = %w[integer-order:foo integer-order:bar integer-order:x integer-order:user]
    pairs = [['2 == foo(1 == bar)', 'foo(bar == 1) == 2'],
             ['2 == foo(1 == x)', 'foo(x == 1) == 2'],
             ['2 == foo(1 == x, 9 <= user)', 'foo(x == 1, user >= 9) == 2'],
             ['2 == foo(1 == bar(3 < x))', 'foo(bar(x > 3) == 1) == 2'],
             ['2 == foo(x > 1, 9 <= user)', 'foo(1 < x, user >= 9) == 2']]
    check_pairs('integer_order', pairs + pairs.map(&:reverse), args)
    held([['2 == foo(1 == x)', 'foo(x == 1) != 2'],
          ['2 == foo(1 == bar)', 'foo(bar == 0) == 2'],
          ['2 == foo(1 == bar)', 'foo(other == 1) == 2'],
          ['2 == foo(x, 1 == bar)', 'foo(user, bar == 1) == 2'],
          ['2 == foo(1 == x)', 'foo(x != 1) == 2'],
          ['2 == foo(1 == bar)', 'foo(bar() == 1) == 2']], args)
    args.each { |law| held([pairs.fetch(3)], args - [law]) unless law == 'integer-order:user' }
  end

  def test_integer_order_moves_only_an_inert_integer_and_flips_the_selected_operation
    args = %w[integer-order:n integer-order:measure integer-order:@count integer-order:answer]
    comparisons = { '<' => '>', '>' => '<', '<=' => '>=', '>=' => '<=', '==' => '==', '!=' => '!=' }
    pairs = comparisons.map { |left, right| ["12 #{left} n", "n #{right} 12"] }
    pairs += [['1 < x.measure', 'x.measure > 1'], ['-1 == n', 'n == -1'], ['0 >= n', 'n <= 0'],
              ['-42 <= answer', 'answer >= -42'], ['15 != @count', '@count != 15'],
              ['12 < measure(42)', 'measure(42) > 12'], ['12 > measure(x, 5)', 'measure(x, 5) < 12'],
              ['if 2 < n then x else user end', 'if n > 2 then x else user end'],
              ['[12, 2 < n, n < 5]', '[12, n > 2, 5 > n]']]
    check_pairs('integer_order', pairs + pairs.map(&:reverse), args)
    held([['12 < n', 'n >= 12'], ['12 < n', 'n > 13'], ['12 < n', 'x > 12'], ['12 < n', 'n() > 12'],
          ['1 < x.measure', 'x.measure > 0'], ['12 < x', 'x > 12'], ['x < n', 'n > x'],
          ['answer < measure', 'measure > answer'], ['12 < measure(42)', 'measure(41) > 12'],
          ['12 < x.measure', 'user.measure > 12'], ['12 < answer', 'answer() > 12'],
          ['12 < n', 'n > 12; work'], ['12.0 < n', 'n > 12.0'], ['"12" == n', 'n == "12"'],
          ['nil == n', 'n == nil'], ['123456789012345678901 < n', 'n > 123456789012345678901'],
          ['12 < x.measure { work }', 'x.measure { work } > 12']], args)
    held([['12 < n', 'n > 12']], %w[numeric-predicates number:n])
  end

  def test_identity_tracks_the_exact_receiver_after_a_literal_or_creation
    laws = %w[identity:Integer:to_i identity:Float:to_f identity:Array:to_a identity:Hash:to_h
              identity:Rational:to_r identity:Complex:to_c identity:Symbol:to_sym identity:String:to_s]
    pairs = [%w[42.to_i 42], %w[42.to_i() 42], %w[42&.to_i 42], %w[1.5.to_f 1.5], %w[3r.to_r 3r],
             %w[3i.to_c 3i], %w[:a.to_sym :a], ["'x'.to_s", "'x'"], %w[[work].to_a [work]],
             ['{foo: bar}.to_h', '{foo: bar}']]
    check_pairs('identity', pairs + pairs.map(&:reverse), laws)
    held([%w[42.to_f 42], ["'42'.to_i", "'42'"], %w[x.to_i x], %w[[work].to_a [other]],
          ['using Other; 42.to_i', 'using Other; 42']], laws)
    held([%w[x.convert&.abs x.convert.abs]], laws)
  end

  def test_a_typed_result_does_not_authorize_removing_the_producer
    call = %w[returns:convert:Array]
    identity = %w[identity:Array:to_a]
    pair = %w[x.convert.to_a x.convert]
    check_pairs('identity', [%w[x.convert&.run x.convert.run]], call)
    held([pair], call)
    held([pair], identity)
    held([pair], identity + %w[returns:convert:Hash])
    held([%w[x.convert.to_a x]], call + identity)
    held([%w[x.to_s.to_s x.to_s]], %w[string-conversion])
    multi = call + identity + %w[identity:Array:itself]
    pairs = [pair, %w[x.convert.to_a.itself x.convert], %w[x&.convert&.to_a&.run x&.convert&.run],
             ['x.convert(work).to_a', 'x.convert(work)']]
    check_pairs('identity', pairs, multi)
    held([%w[x.convert.to_a(2) x.convert], %w[x.convert(*x).to_a x.convert(*x)],
          ['x.convert(a: 1).to_a', 'x.convert(a: 1)'], ['x.convert { y }.to_a', 'x.convert { y }'],
          ['x.convert.to_a { y }', 'x.convert'], %w[x.convert(1).to_a x.convert(2)],
          %w[x.convert.to_a n.convert], %w[x.convert.to_a.size x.convert]], multi)
  end

  def test_result_can_require_the_actual_constant_receiver_and_block
    laws = %w[returns:Hash.new/1:Hash returns:Hash.new/0/block:Hash returns:Hash.[]/0/kw/foo:Hash
              identity:Hash:to_h]
    plain = ['Hash.new(x)', 'Hash.new { |k, v| build(k, v) }', 'Hash[foo: bar]',
             'Hash.new(x ? 1 : 2)', 'Hash.new(x.b(c(1)))', 'Hash.new(Hash.new(x))', 'Hash.new { work }']
    wrong = ['::Hash.new(x)', 'Other::Hash.new(x)', 'Foo.new(x)', 'Hash.new(x, y)', 'Hash.new(*args)',
             'Hash[bar: foo]', 'Hash.new(x) { val }', 'Hash.new(x) { h[:f] }', '(ok ? Foo : Hash).new(x)',
             'Hash.new(x: foo)', 'Hash.new()', 'Hash.new(x, &blk)', 'Hash.new(**kw)', 'Hash.new(&blk)']
    check_dispatch(laws, 'to_h', plain, wrong)
    root = %w[returns:::Hash.new/1:Hash identity:Hash:to_h]
    check_dispatch(root, 'to_h', ['::Hash.new(x)'], ['Hash.new(x)', 'Other::Hash.new(x)'])
    held([['Hash.new { one }.to_h', 'Hash.new { two }'], ['Hash.new { one }.to_h', 'Hash.new { one }.dup'],
          ['Hash.new(work).to_h', 'Hash.new(other)'], ['Hash.new { one }.to_h', 'Hash.new'],
          ['Hash.new { work { a } }.to_h', 'Hash.new { work { b } }']], laws)
  end

  def test_result_signature_distinguishes_paths_even_when_the_same_call_is_reached
    laws = %w[returns:Foo::Box.make/1:Array returns:::App::Box.make/1:Array identity:Array:to_a]
    good = ['Foo::Box.make(x)', '::App::Box.make(x)', 'Foo::Box.make(y ? 1 : 2)',
            '(c ? Foo::Box : Foo::Box).make(x)']
    bad = ['::Hash.new(x)', '::App::Hash.new(x)', 'Factory.make(x)', '::Foo::Box.make(x)',
           'App::Box.make(x)', 'Box.make(x)', '(c ? ::Foo::Box : Foo::Box).make(x)',
           '(c ? Foo::Box : ::App::Box).make(x)']
    check_dispatch(laws, 'to_a', good, bad)
  end

  def test_boolean_and_nil_keyword_values_must_be_established_on_every_path
    laws = %w[returns:Integer/1/kw/exception=true:Integer identity:Integer:to_i]
    good = ['true', '(c ? true : true)'].map { |value| "Integer('x', exception: #{value})" }
    bad = ['false', 'nil', 'some', '(c ? true : false)'].map { |value| "Integer('x', exception: #{value})" }
    check_dispatch(laws, 'to_i', good, bad)
    strict = %w[returns:Builder.build/0/kw/a=true/b=nil:Array identity:Array:to_a]
    good = ['Builder.build(a: true, b: nil)', '(c ? Builder : Builder).build(a: true, b: nil)',
            'Builder.build(a: (x = true), b: nil)']
    bad = ['Builder.build(a: true, b: false)', 'Builder.build(a: false, b: nil)',
           '(c ? Builder : Foo).build(a: true, b: nil)', '(c ? Foo : Builder).build(a: true, b: nil)',
           '(c ? ::Builder : Builder).build(a: true, b: nil)', 'Factory.build(a: true, b: nil)',
           'Builder.build(a: true, b: nil) { v }', 'Builder.build(a: true, b: $nil)']
    check_dispatch(strict, 'to_a', good, bad)
  end

  def test_result_uses_values_retained_under_later_arguments
    laws = %w[returns:Builder.run/1/kw/a=true/b:Array returns:Builder.make/1/kw/kw:Array
              returns:Builder.make/1/block/kw/kw:Array returns:Result.make/2:Array
              returns:Array.new/1:Array returns:Array.[]/3:Array identity:Array:to_a]
    expressions = ['build(1)', 'x ? 1 : 2', 'false', '(x ? a : b)', 'get(arg)', 'modify(Builder)']
    good = expressions.map { |arg| "Builder.run(n, a: true, b: #{arg})" } +
           ['Builder.make(x, kw: y)', 'Builder.make(x, kw: y) { z }', 'Result.make(f(1), g(2))',
            'Array.new([1, 2, 3])', 'Array[1, 2, 3]']
    bad = ['Builder.run(n, a: false, b: true)', 'Builder.run(n, a: nil, b: false)',
           'Builder.run(n, b: false, a: true)', 'Builder.run(n, a: other, b: false)', 'choose.make(x)']
    check_dispatch(laws, 'to_a', good, bad)
    check_dispatch(%w[returns:Set.[]/3:Set identity:Set:to_set], 'to_set', ['Set[1, 2, 3]'], ['Set[1, 2]'])
    check_dispatch(%w[returns:String.new/1:String identity:String:to_s], 'to_s', ['String.new("string")'], [])
  end

  def test_a_producer_can_also_be_an_identity_on_another_known_receiver
    laws = %w[returns:to_i:Integer identity:Integer:to_i]
    check_pairs('identity', [%w[x.to_i(2).to_i x.to_i(2)], %w[x.to_i.to_i.to_i x.to_i],
                             %w[x&.to_i&.to_i&.bar x&.to_i&.bar]], laws)
    held([%w[x.to_i.to_i(2) x.to_i], %w[x.to_i.to_i x]], laws)
    mixed = %w[returns:as_int:Integer identity:Integer:to_i numeric-predicates number:n]
    check_pairs('combined', [['x.as_int.to_i; n > 0', 'x.as_int; n.positive?']], mixed)
  end

  def test_conditional_replays_use_the_observed_predicate_chain_and_its_own_postcondition
    pair = [['x.run if !x.nil?', 'x&.run']]
    all = %w[non-nil:local:x nil-comparison boolean-negation]
    check_pairs('combined', pair, all)
    all.each { |arg| held pair, all - [arg] }
    check_pairs('combined', [['x.run if x != nil', 'x&.run']], all - ['boolean-negation'])
    held pair, %w[nil-comparison boolean-negation non-false:local:x]
    held [
      ['x.run unless x.nil?', 'x&.run'], ['x.run if x.nil?', 'x&.run'],
      ['x.run if !!x', 'x&.run'], ['x.run if x', 'x&.run'],
      ['x.run if !n.nil?', 'x&.run'], ['n.run if !x.nil?', 'x&.run'],
      ['x.run if !x.nil?', 'x&.other'], ['x.run if x != 0', 'x&.run'],
      ['x.run if !x.nil? && check', 'x&.run']
    ], all
    check_pairs('combined', [['x.run if !!x', 'x&.run']], %w[truthy:local:x boolean-negation])
  end

  def test_a_second_read_after_a_non_nil_check_may_run_on_false
    pair = [['foo.run if !foo.nil?', 'foo&.run']]
    laws = %w[non-nil:foo pure:foo nil-comparison boolean-negation]
    check_pairs('combined', pair, laws)
    laws.each { |law| held pair, laws - [law] }
    memo = %w[unobserved-repeat:foo nil-comparison boolean-negation]
    held pair, memo + %w[non-nil:foo]
    check_pairs('combined', pair, memo + %w[truthy:foo])
    check_pairs('combined', [['@x.run if !@x.nil?', '@x&.run']],
                %w[pure:@x non-nil:@x nil-comparison boolean-negation])
  end

  def test_repeated_reads_compose_through_successive_guards
    one = ['foo && foo.bar && foo.bar.baz', 'foo&.bar&.baz']
    two = ['foo && foo.bar && foo.bar.baz && foo.bar.baz.quux', 'foo&.bar&.baz&.quux']
    laws = %w[pure:foo non-false:foo pure:bar non-false:bar pure:baz non-false:baz]
    check_pairs('repeated_read', [one, two], laws)
    laws.each { |law| held [two], laws - [law] }
    held([one], laws.map { |name| name.sub('non-false:foo', 'non-nil:foo') })
    held [
      ['foo && foo.bar && other.bar.baz', one.last],
      ['foo && foo.bar && foo.other.baz', one.last],
      ['foo && foo.bar && foo.bar.baz', 'foo&.other&.baz'],
      ['foo && foo.bar && foo.bar.baz', 'foo&.bar&.quux'],
      ['foo && foo.bar && foo.bar.baz', 'foo&.bar.baz'],
      ['foo && foo.bar && foo.bar.baz; record', 'foo&.bar&.baz; record']
    ], laws
    nested = two.map { |expr| "begin; #{expr}; rescue Interrupt; retry; ensure; record; end" }
    check_pairs('repeated_read', [nested], laws)
    held [[nested.first, nested.last.sub('record', 'changed')]], laws
  end

  def test_prior_nil_check_cannot_skip_an_extra_poll
    pair = [['foo&.bar && foo.bar.baz', 'foo&.bar&.baz']]
    base = %w[pure:foo pure:bar non-false:bar]
    check_pairs('repeated_read', pair, base + ['non-nil:foo'])
    check_pairs('repeated_read', pair, base + ['truthy:foo'])
    held pair, base + ['non-false:foo']
    held pair, base
    conditional = [['foo.bar.baz if foo&.bar', pair.first.last]]
    check_pairs('repeated_read', conditional, %w[pure:foo non-nil:foo pure:bar truthy:bar])
    held conditional, base + ['non-nil:foo']
  end

  def test_chains_use_each_original_load_and_check_every_step
    pair = ['x && x.bar && x.bar.baz', 'x&.bar&.baz']
    laws = %w[pure:bar non-false:bar]
    check_pairs('repeated_read', [pair], laws + ['non-false:local:x'])
    held [pair], laws + ['non-false:local:n']
    check_pairs('repeated_read', [pair.map { |s| s.gsub('x', '@x') }], laws + %w[pure:@x non-false:@x])
    steps = ['x']
    12.times { steps << "#{steps.last}.bar" }
    steps << "#{steps.last}.baz"
    chain = [steps.join(' && '), steps.last.gsub('.', '&.')]
    check_pairs('repeated_read', [chain], laws + ['non-false:local:x'])
    held [[chain.first.sub('bar.bar.bar', 'bar.other.bar'), chain.last]], laws + ['non-false:local:x']
  end

  def test_repeated_receiver_needs_a_stable_value_and_a_separate_result_condition
    single = [['foo && foo.fetch(work)', 'foo&.fetch(work)']]
    check_pairs('repeated_read', single, %w[pure:foo non-false:foo])
    check_pairs('repeated_read', single, %w[truthy:foo pure:foo])
    [[], %w[pure:foo], %w[non-false:foo], %w[pure:foo non-nil:foo],
     %w[pure:foo truthy:fetch], %w[pure:fetch non-false:foo]].each { |args| held(single, args) }

    calls = [['foo.bar && foo.bar.f', 'foo.bar&.f'], ['foo.bar.bar && foo.bar.bar.f', 'foo.bar.bar&.f']]
    args = %w[pure:foo pure:bar non-false:bar]
    check_pairs('repeated_read', calls, args)
    args.each { |arg| held(calls, args - [arg]) }
    held calls, %w[pure:foo pure:bar non-false:foo]
    held [
      ['foo.bar && foo.baz.f', 'foo.bar&.f'], ['foo(x) && foo(x).bar', 'foo(x)&.bar'],
      ['foo { x } && foo { x }.bar', 'foo { x }&.bar'], ['foo && foo.f', 'foo&.g'],
      ['foo && foo.f(x)', 'foo&.f(n)'], ['foo && foo.bar.f', 'foo&.bar&.f'],
      ['foo && foo.bar && bar', 'foo&.bar && bar'], ['foo && foo.bar; note', 'foo&.bar; note'],
      ['foo && foo.bar', 'foo.bar'], ['foo && foo.bar rescue nil', 'foo&.bar rescue false']
    ], %w[pure:foo non-false:foo pure:bar non-false:bar]
  end

  def test_the_nil_edges_can_rejoin_different_places_only_if_both_are_dead
    pairs = [['foo && foo.bar && bar', 'foo&.bar && bar'],
             ['foo && foo.bar && record(x)', 'foo&.bar && record(x)']]
    check_pairs('repeated_read', pairs, %w[pure:foo truthy:foo])
    held pairs, %w[pure:foo non-false:foo]
    held pairs, %w[pure:foo non-false:foo truthy:bar]
    held [
      ['foo && foo.bar && record(x)', 'foo&.bar && record(n)'],
      ['foo && foo.bar && bar', 'foo&.bar || bar'],
      ['foo && foo.bar && bar', 'foo&.other && bar']
    ], %w[pure:foo truthy:foo]
  end

  def test_optional_send_is_checked_only_for_nil_and_the_observed_result
    laws = %w[unobserved-branch-polls nil-result:respond_to?/sym/work:false]
    pairs = [
      'if x&.respond_to?(:work); :yes; else; :no; end',
      'y=x; :yes unless y&.respond_to?(:work)',
      'x&.respond_to?(:work) || 7',
      'x&.respond_to?(:work) ? 7 : 8'
    ].map { |source| [source, source.sub('&.', '.')] }
    check_pairs('combined', pairs + pairs.map(&:reverse), laws)
    held(pairs, laws.take(1))
    held(pairs, %w[unobserved-branch-polls nil-result:respond_to?/sym/work:true])
    held(pairs, %w[unobserved-branch-polls nil-result:respond_to?/sym/play:false])
    held([
           ['x&.respond_to?(:work)', 'x.respond_to?(:work)'],
           ['x&.respond_to?(:work).nil?', 'x.respond_to?(:work).nil?'],
           ['x&.respond_to?(:work) ? 7 : 8', 'x.respond_to?(:work) ? 8 : 7'],
           ['x&.respond_to?(:work) ? 7 : 8', 'n.respond_to?(:work) ? 7 : 8'],
           ['x&.respond_to?(:work) ? 7 : 8', 'x.respond_to?(:play) ? 7 : 8'],
           ['x&.respond_to?(:work) ? 7 : 8', 'x.other(:work) ? 7 : 8']
         ], laws)
    held([':work, true', 'work: true', 'x', '(log; :work)', 'work()', '"work"'].map do |arg|
      source = "x&.respond_to?(#{arg}) ? 7 : 8"
      [source, source.sub('&.', '.')]
    end, laws)
  end

  def test_optional_call_result_must_match_if_it_escapes
    values = [['x&.ask', 'x.ask'], ['x&.ask.nil?', 'x.ask.nil?']]
    check_pairs('combined', values + values.map(&:reverse), %w[unobserved-branch-polls nil-result:ask:nil])
    held(values, %w[unobserved-branch-polls nil-result:ask:false])
    held(values, %w[unobserved-branch-polls nil-result:ask:true])
    held(values, %w[unobserved-branch-polls nil-result:other:nil])
  end

  def test_nil_tests_allow_false_receivers_without_a_value_contract
    laws = %w[unobserved-branch-polls nil-comparison boolean-negation]
    guards = ['unless x.nil?', 'unless x == nil', 'unless x === nil', 'if x != nil',
              'if !x.nil?', 'unless !!x.nil?', 'if !(x == nil)', 'if !(x === nil)', 'unless !(x != nil)']
    pairs = guards.map { |test| ["x.run #{test}", 'x&.run'] }
    check_pairs('combined', pairs + pairs.map(&:reverse), laws)
    check_pairs('combined', pairs.take(4), laws.take(2))
    held pairs.drop(4), laws.take(2)
    held pairs, laws - ['nil-comparison']
    held pairs, laws.drop(1)
    held [
      ['x.run if x.nil?', 'x&.run'], ['x.run unless x != nil', 'x&.run'],
      ['x.run unless x == false', 'x&.run'], ['x.run unless x == n', 'x&.run'],
      ['n.run unless x.nil?', 'x&.run'], ['x.run unless x.nil?', 'x&.stop'],
      ['x.run unless x.nil?', 'n&.run'], ['x.run unless x.nil?', 'x&.run; nil'],
      ['x.run unless !x', 'x&.run'], ['x.nil? || x.run', 'x&.run']
    ], laws
  end

  def test_replay_on_false_requires_a_repeatable_receiver_for_every_operand
    laws = %w[unobserved-branch-polls nil-comparison pure:source pure:fetch/1]
    pair = [['source.fetch(n).run unless source.fetch(n).nil?', 'source.fetch(n)&.run']]
    check_pairs('combined', pair + pair.map(&:reverse), laws)
    laws.each { |law| held pair, laws - [law] }
    held [['source.fetch(n).run unless source.fetch(x).nil?', 'source.fetch(x)&.run']], laws
    held [['source.run unless source.nil?', 'source&.run']],
         %w[unobserved-branch-polls nil-comparison unobserved-repeat:source]
  end

  def test_two_distinct_branchnil_sites_can_have_different_poll_requirements
    laws = %w[unobserved-branch-polls nil-comparison pure:foo non-nil:one]
    pair = ['foo.one.two(baz) { |e| e.qux } unless foo.nil?', 'foo&.one&.two(baz) { |e| e.qux }']
    check_pairs('combined', [pair, pair.reverse], laws)
    laws.each { |law| held [pair], laws - [law] }
    held [pair], laws.take(3) + ['non-false:one']
    held [pair], laws.take(3) + ['non-nil:two']
    held [pair], laws.take(3) + ['non-nil:one/1']
    held %w[baz qux one two].map { |part| [pair.first, pair.last.sub(part, 'other')] }, laws
  end

  def test_guarded_dispatch_can_replay_only_the_live_receiver
    laws = %w[unobserved-branch-polls non-false:local:x nil-result:respond_to?/sym/work:false]
    guarded = 'if x && x.respond_to?(:work); log; end'
    optional = 'if x&.respond_to?(:work); log; end'
    direct = 'if x.respond_to?(:work); log; end'
    check_pairs('combined', [[guarded, optional], [optional, guarded], ['x.run if x', 'x&.run']], laws.take(2))
    check_pairs('combined', [[guarded, direct], [direct, guarded]], laws)
    laws.drop(1).each { |law| held [[guarded, direct]], laws - [law] }
    held [[guarded, direct]], laws.take(2) + %w[nil-result:respond_to?/sym/play:false]
    held [[guarded, direct]], laws.take(2) + %w[nil-result:respond_to?/sym/work:true]
    held [[guarded, direct]], %w[unobserved-branch-polls non-false:local:n] + laws.last(1)
    held [
      [guarded, direct.sub('log', 'other')],
      [guarded, direct.sub('work', 'play')],
      [guarded, direct.sub('x.', 'n.')],
      [guarded.sub('x.', 'n.'), direct],
      [guarded, optional.sub('log', 'other')],
      ['x && x.respond_to?(:work)', 'x.respond_to?(:work)']
    ], laws
    methods = [['if source && source.ask; log; end', 'if source.ask; log; end']]
    memo = %w[unobserved-branch-polls non-false:source unobserved-repeat:source nil-result:ask:false]
    check_pairs('combined', methods + methods.map(&:reverse), memo)
    memo.drop(1).each { |law| held methods, memo - [law] }
  end

  def test_every_parallel_assignment_slot_checks_its_own_value
    laws = %w[unobserved-branch-polls non-false:local:x]
    pairs = lambda do |value|
      [3, 4, 9].flat_map do |n|
        Array.new(n * 2) do |k|
          names = Array.new(n) { |i| "v#{i}" }
          names[k % n] = 'x'
          values = Array.new(n, k < n ? '[]' : '1')
          values[(k + 1) % n] = 'false'
          values[k % n] = value
          init = "#{names.join(',')} = #{values.join(',')}"
          ["#{init}; x.run if x", "#{init}; x&.run"]
        end
      end
    end
    check_pairs('combined', pairs.call('nil'), laws)
    held pairs.call('false'), laws
    held [['x = n ? nil : false; x.run if x', 'x = n ? nil : false; x&.run']], laws
  end

  def test_a_consumed_condition_may_go_directly_to_the_original_call
    locals = [['if x && x.respond_to?(:work); log; end', 'if x.respond_to?(:work); log; end']]
    check_pairs('repeated_read', locals, %w[truthy:local:x])
    held locals, %w[non-false:local:x]
    held locals, %w[truthy:local:n]
    held [
      ['if x && x.respond_to?(:work); log; end', 'if x.respond_to?(:other); log; end'],
      ['if x && x.respond_to?(:work); log; end', 'if n.respond_to?(:work); log; end'],
      ['if x && x.respond_to?(:work); log; end', 'if x.respond_to?(:work); other; end']
    ], %w[truthy:local:x truthy:local:n]
  end

  def test_a_consumed_condition_needs_a_truthy_receiver
    locals = [['x.run if x', 'x&.run'], ['if x; x.run; end', 'x&.run'], ['x ? x.run : nil', 'x&.run'],
              ['x && x.run; record', 'x&.run; record'], ['x && x.foo; x.run if x', 'x&.foo; x&.run']]
    check_pairs('repeated_read', locals, %w[truthy:local:x])
    held locals, %w[non-false:local:x]
    held locals, %w[truthy:local:n]
    methods = [['if source; source.run; end', 'source&.run'],
               ['if source && source.run; record; end', 'if source&.run; record; end']]
    check_pairs('repeated_read', methods, %w[truthy:source pure:source])
    check_pairs('repeated_read', methods, %w[truthy:source unobserved-repeat:source])
    held methods, %w[pure:source non-false:source]
    held methods, %w[truthy:source]
    held [
      ['x.run if x', 'x&.other'], ['x ? x.run : false', 'x&.run'],
      ['x.run if x', 'x&.run; nil'], ['x.run if x', 'n&.run'],
      ['if x; x.run; end', 'x&.run; record'], ['record; x.run if x', 'x&.run']
    ], %w[truthy:local:x truthy:local:n]
  end

  def test_read_conditions_use_the_exact_variable_or_constant_path
    names = %w[@foo @@foo $FOO FOO FOO::BAR ::FOO]
    names.each do |name|
      source = name.match?(/\A[A-Z:]/) ? "const:#{name}" : name
      args = ["pure:#{source}", "non-false:#{source}"]
      change = [["#{name} && #{name}.f", "#{name}&.f"]]
      check_pairs('repeated_read', change, args)
      held(change, %w[pure:foo non-false:foo])
      held(change, [args.first, 'non-false:foo'])
      held([["#{name} && @other.f", "#{name}&.f"]], args)
    end
    held [['FOO::BAR && FOO::BAR.f', 'FOO::BAR&.f']], %w[pure:const:BAR non-false:const:BAR]
    held [['@foo && @foo.f', '@foo&.f']], %w[pure:@@foo non-false:@@foo]
    locals = [['x && x.f', 'x&.f'], ['begin; x && x.f; rescue; retry; end', 'begin; x&.f; rescue; retry; end']]
    check_pairs('repeated_read', locals, %w[non-false:local:x])
    held(locals, %w[non-false:local:n non-false:x])
    held([['x && n.f', 'x&.f']], %w[truthy:local:x truthy:local:n])
    check_pairs('repeated_read', [['x.foo && x.foo.bar', 'x.foo&.bar']], %w[pure:foo non-false:foo])
  end

  def test_shifted_ivar_caches_keep_writes_probes_and_independent_reads
    args = %w[pure:@x truthy:@x pure:@y non-false:@y]
    pair = ['@x && @x.run; @y && @y.fetch', '@x&.run; @y&.fetch']
    prefix = '@x.run if @x; '
    replacement = '@x&.run; '
    suffix = '@z = 1; [defined?(@w), @z]'
    check_pairs('repeated_read', [pair, [prefix + suffix, replacement + suffix]], args)
    args.each { |arg| held [pair], args - [arg] }
    held [
      [prefix + suffix, replacement + suffix.sub('@w', '@z')],
      [prefix + suffix, replacement + suffix.sub('@z =', '@w =')],
      [prefix + suffix, replacement + suffix.sub(', @z', ', @w')],
      [prefix + suffix, replacement + suffix.sub(' = 1', ' = 2')],
      [pair.first, '@x&.run; @x&.fetch']
    ], args
  end

  def test_return_guards_keep_the_original_call_and_require_the_last_return
    calls = [['x.one&.run; x.one&.run', 'x.one.run; x.one.run']]
    check_pairs('return_guards', calls + calls.map(&:reverse), %w[non-nil:one])
    held calls, %w[non-false:one]
    held calls, %w[non-nil:run]
    held [
      ['x.one&.run; x.one&.run', 'x.other.run; x.one.run'],
      ['x.one(e)&.run; x.one&.run', 'x.one(e).run; x.one.run'],
      ['x.one&.run; x.one&.run', 'x.one.run; x.one.run; extra']
    ], %w[non-nil:one non-nil:other]
  end

  def test_changing_a_shared_nil_exit_requires_a_proof_for_each_producer
    pair = ['reader&.foo.bar', 'reader&.foo&.bar']
    two = [pair, ['reader&.foo.bar || reader&.foo.baz', 'reader&.foo&.bar || reader&.foo&.baz'],
           ['reader&.foo.bar && reader&.foo.baz', 'reader&.foo&.bar && reader&.foo.baz']]
    laws = %w[non-nil:reader non-nil:foo]
    check_pairs('return_guards', two + two.map(&:reverse), laws)
    laws.each { |law| held(two, laws - [law]) }
    held two, %w[non-false:reader non-nil:foo]
    held two, %w[non-nil:reader non-false:foo]
    check_pairs('identity', two + two.map(&:reverse), %w[returns:reader:Array returns:foo:Array])
    held two, %w[returns:foo:Array]
    held two, %w[returns:reader:Array]
    check_pairs('combined', two, %w[returns:reader:Array non-nil:foo])
    check_pairs('combined', two, %w[non-nil:reader returns:foo:Array])
    held [
      ['reader&.foo.bar', 'reader&.foo&.bar(1)'],
      ['reader&.foo.bar', 'reader&.bar&.foo'],
      ['reader&.foo.bar', 'reader&.foo&.other'],
      ['reader&.foo.bar', 'reader&.foo&.bar if ready'],
      ['reader&.foo.bar', 'reader&.foo&.bar; other']
    ], laws
  end

  def test_redirected_tests_include_earlier_exits_and_leave_reachable_paths_intact
    laws = %w[non-nil:reader non-nil:foo non-nil:bar]
    pairs = ['reader&.foo.bar.baz', 'reader&.foo&.bar.baz'].map { |before| [before, 'reader&.foo&.bar&.baz'] }
    check_pairs('return_guards', pairs + pairs.map(&:reverse), laws)
    laws.each { |law| held(pairs, laws - [law]) }
    many = (1..12).map do |count|
      prefix = "reader#{'&.foo' * count}"
      ["#{prefix}.bar", "#{prefix}&.bar"]
    end
    check_pairs('return_guards', many + many.map(&:reverse), laws.first(2))
    held many, %w[non-nil:foo]
    held many, %w[non-nil:reader]
    held [['reader&.foo[bar] = baz', 'reader&.foo&.[]=(bar, baz)']], laws
  end

  def test_lexical_addresses_are_preserved_at_each_block_depth
    laws = %w[pure:[]/1 non-false:[]/1]
    one = ['outer { x[n] && x[n].run }', 'outer { x[n]&.run }']
    two = one.map { |source| "outer { #{source} }" }
    check_pairs('repeated_read', [one, two], laws)
    held [[one.first, 'outer { x[user]&.run }'], [two.first, 'outer { outer { user[n]&.run } }'],
          ['outer { x[n] && user[n].run }', one.last],
          ['outer { |k| outer { x[n] && x[k].run } }', 'outer { |k| outer { x[n]&.run } }'],
          ['outer { |k| outer { x[k] && x[k].run } }', 'outer { |k| outer { x[n]&.run } }']], laws
    held [['outer { x && x.run }', 'outer { x&.run }']], %w[non-false:local:x]
  end

  def test_read_postconditions_are_for_the_exact_positional_send
    reads = ['x[1]', 'x[n]', 'x[:name]', 'x[false]', 'x[n].items[2]', 'fetch(n)', 'x.fetch(1, n.id)']
    laws = %w[pure:[]/1 truthy:[]/1 pure:items pure:fetch/1 truthy:fetch/1 pure:fetch/2 truthy:fetch/2 pure:id]
    pairs = reads.map { |read| ["#{read}.run if #{read}", "#{read}&.run"] }
    check_pairs('repeated_read', pairs, laws)
    held pairs, %w[pure:fetch truthy:fetch pure:[]/2 truthy:[]/2]
    held(pairs, laws.reject { |entry| entry.start_with?('pure:') })
    held pairs, laws.grep(/\Apure:/)
    held [['x[1].run if x[1]', 'x[2]&.run'], ['x[1].run if x[2]', 'x[2]&.run'],
          ['x[n].run if x[n]', 'x[user]&.run'], ['x.fetch(n).run if x[n]', 'x[n]&.run']], laws
  end

  def test_each_nested_argument_requires_its_own_read_contract
    laws = %w[pure:[]/1 truthy:[]/1 pure:lookup/1 pure:id pure:key]
    read = 'x[lookup(key.id)]'
    pair = [["#{read}.run if #{read}", "#{read}&.run"]]
    check_pairs('repeated_read', pair, laws)
    laws.each { |law| held(pair, laws - [law]) }
    held pair, (laws - %w[pure:lookup/1]) + %w[pure:lookup]
    held [[pair.first.first, 'x[lookup(key)].id&.run']], laws

    bad = ['x.fetch(key) { work }', 'x.fetch(*keys)', 'x.fetch(key, &blk)', 'x.fetch(k: key)',
           'x[other]', 'x[key(1)]', 'x[key = 1]', 'x[[]]', 'x[key || 1]', 'x[Object.new]']
    held bad.map { |expr| ["#{expr}.run if #{expr}", "#{expr}&.run"] }, laws + %w[pure:fetch/1 truthy:fetch/1]
  end

  def test_positional_reads_compose_with_short_circuits_and_filters
    laws = %w[pure:[]/1 non-false:[]/1 non-false:local:x]
    pair = [['x && x[n] && x[n].run', 'x&.[](n)&.run']]
    check_pairs('repeated_read', pair, laws)
    laws.each { |law| held(pair, laws - [law]) }
    filter = %w[non-nil:[]/1 boolean-negation nil-comparison pure:[]/1]
    tests = [['x[n].run if !x[n].nil?', 'x[n]&.run']]
    check_pairs('combined', tests, filter)
    filter.each { |law| held(tests, filter - [law]) }
  end

  def test_only_the_last_safe_navigation_is_removed_after_another_guard
    pairs = [['do_something unless foo&.bar&.blank?', 'do_something unless foo&.bar.blank?']]
    laws = %w[non-nil:foo non-nil:bar]
    check_pairs('return_guards', pairs, laws)
    laws.each { |law| held(pairs, [law]) }
    held([['do_something unless foo&.bar&.blank?', 'do_something if foo&.bar.blank?']], laws)
  end

  def test_return_conditions_follow_the_number_of_positional_arguments
    laws = %w[non-nil:one/1 non-nil:[]/2]
    calls = ['x.one(fetch)', 'x[1, 2]', 'one(work)']
    pairs = calls.map { |call| ["#{call}&.run", "#{call}.run"] }
    check_pairs('return_guards', pairs + pairs.map(&:reverse), laws)
    held pairs, %w[non-nil:one non-nil:one/2 non-nil:[]/1 non-nil:one/1/block]
    rejected = ['x.one', 'x.one(fetch, other)', 'x.one(*args)', 'one(k: fetch)', 'one(fetch, &blk)', 'x[1]']
    held rejected.map { |call| ["#{call}&.run", "#{call}.run"] }, laws
    held [['x.one(fetch)&.run', 'x.one(other).run']], laws
  end

  def test_retained_literal_blocks_require_the_exact_dispatch_and_subtree
    laws = %w[non-nil:one/0/block non-nil:one/1/block]
    calls = ['x.one { |a| a }', 'one { next nil }', 'x.one(1) { |a| a.fetch { 2 } }']
    pairs = calls.map { |call| ["#{call}&.run", "#{call}.run"] }
    check_pairs('return_guards', pairs + pairs.map(&:reverse), laws)
    held pairs, %w[non-nil:one non-nil:one/1]
    held pairs, %w[non-false:one/0/block non-false:one/1/block]
    rejected = ['x.one { break nil }', 'x.one { return nil }', 'x.one(&blk)', 'x.one(1, 2) { b }']
    held rejected.map { |call| ["#{call}&.run", "#{call}.run"] }, laws
    held [['x.one { |a| a }&.run', 'x.one { |a| other }.run']], laws
  end

  def test_retained_block_arguments_cannot_substitute_for_literal_blocks_or_positional_calls
    calls = ['reader.select(&:ok?)', 'reader.select(&callback)', 'select(&callback)', 'select(&nil)']
    pairs = calls.map { |call| ["#{call}.run", "#{call}&.run"] }
    check_pairs('return_guards', pairs + pairs.map(&:reverse), %w[non-nil:select/0/blockarg])
    held pairs, %w[non-nil:select/0/block non-nil:select non-nil:select/1/blockarg]
    held pairs, %w[non-false:select/0/blockarg]
    bad = ['reader.select { true }', 'reader.select', 'reader.select(1)', 'reader.select(*args, &callback)',
           'reader.select(arg: work, &callback)', 'reader.select(work, &callback)']
    held bad.map { |call| ["#{call}.run", "#{call}&.run"] }, %w[non-nil:select/0/blockarg]
    held [
      ['reader.select(&:ok?).run', 'reader.select(&:changed?)&.run'],
      ['reader.select(&callback).run', 'reader.select(&other)&.run'],
      ['reader.select(&:ok?).run', 'reader.select { true }&.run']
    ], %w[non-nil:select/0/blockarg non-nil:select/0/block]
  end

  def test_retained_operator_match_includes_the_actual_name_and_arity
    pairs = %w[+ - / * % != <=> <<].map { |op| ["(x #{op} 1).run", "(x #{op} 1)&.run"] }
    laws = %w[non-nil:+/1 non-nil:-/1 non-nil://1 non-nil:*/1 non-nil:%/1
              non-nil:!=/1 non-nil:<=>/1 non-nil:<</1]
    check_pairs('return_guards', pairs + pairs.map(&:reverse), laws)
    pairs.zip(laws).each { |pair, law| held([pair], laws - [law]) }
    held(pairs, laws.map { |law| law.sub('/1', '/2') })
    held [['(x + 1).run', '(x - 1)&.run'], ['(x + 1).run', '(x + 2)&.run']], laws
  end

  def test_a_block_result_can_follow_a_short_circuit
    first = %w[pure:foo non-false:foo]
    calls = ['one { |a| b }', 'one { |a| b { a } }']
    pairs = calls.map { |call| ["foo && foo.#{call}.next(baz) { |e| e.qux }", "foo&.#{call}&.next(baz) { |e| e.qux }"] }
    laws = first + %w[non-nil:one/0/block]
    check_pairs('combined', pairs, laws)
    laws.each { |law| held(pairs, laws - [law]) }
    held pairs, first + %w[non-nil:one non-nil:one/1/block]
    changed = ['foo && foo.one { |a| b { !!!a } }.f', 'foo&.one { |a| b { !a } }&.f']
    held [changed], laws + %w[boolean-negation]
  end

  def test_each_new_guard_has_its_own_postcondition
    first = %w[pure:foo non-false:foo]
    check_pairs('repeated_read', [['foo && foo&.f', 'foo&.f']], first)
    check_pairs('repeated_read', [['x && x&.f', 'x&.f']], %w[non-false:local:x])
    pair = [['foo && foo.one.f', 'foo&.one&.f'],
            ['foo && foo.one.f(fetch(x))', 'foo&.one&.f(fetch(x))'],
            ['begin; foo && foo.one.f; rescue; retry; end', 'begin; foo&.one&.f; rescue; retry; end']]
    check_pairs('combined', pair, first + %w[non-nil:one])
    check_pairs('combined', pair, first + %w[truthy:one])
    held pair, first + %w[pure:one non-false:one]
    held pair, first + %w[non-nil:f]
    chain = [['foo && foo.one.two.f', 'foo&.one&.two&.f']]
    args = first + %w[non-nil:one non-nil:two]
    check_pairs('combined', chain, args)
    args.each { |arg| held(chain, args - [arg]) }
    held [
      ['foo && foo.one { block }.f', 'foo&.one { block }&.f'],
      ['foo && foo.one(e).f', 'foo&.one(e)&.f'],
      ['foo && foo.one.f', 'foo&.one.f'],
      ['foo&.first&.one&.f', 'foo&.first&.one.f'],
      ['foo && foo.one.f', 'foo&.one&.other']
    ], args
  end

  def test_a_cache_fill_is_scoped_to_a_single_receiver_and_postcondition
    stable = %w[unobserved-repeat:source non-false:source]
    pairs = [['source && source.perform', 'source&.perform'],
             ['self.source && self.source.perform', 'self.source&.perform'],
             ['source && source&.perform', 'source&.perform']]
    check_pairs('repeated_read', pairs, stable)
    held pairs, %w[unobserved-repeat:source non-nil:source]
    held pairs, %w[unobserved-repeat:other non-false:source]
    held [
      ['x.source && x.source.perform', 'x.source&.perform'],
      ['source(x) && source(x).perform', 'source(x)&.perform'],
      ['source.foo && source.foo.run', 'source.foo&.run'],
      ['source && other.perform', 'source&.perform'],
      ['source && source.run(x)', 'source&.run(user)']
    ], stable + %w[pure:foo non-false:foo]
  end

  def test_method_alias_restricts_the_class_and_preserves_arguments
    int = %w[method-alias:Integer:day:days]
    other = %w[method-alias:Float:days:day method-alias:String:start_with?:starts_with?
               method-alias:Array:prepend:unshift]
    singles = [
      ['1.days.ago', '1.day.ago'], ['0.day', '0.days'], ['(-1).days', '(-1).day'],
      ['12345678901234567890123456789.days', '12345678901234567890123456789.day'],
      ['1.days(:days)', '1.day(:days)'], ['1&.days', '1&.day'],
      ['1.days + 2.day', '1.day + 2.days']
    ]
    check_pairs('method_alias', singles, int)
    held(singles, other)
    calls = [
      ['0.5.days', '0.5.day'],
      ['"s"&.starts_with?(n)', '"s"&.start_with?(n)'],
      ['"s".starts_with?("a", "b")', '"s".start_with?("a", "b")'],
      ['[1, 2].prepend(user)', '[1, 2].unshift(user)'],
      ['[n].prepend(fetch(x), path.read)', '[n].unshift(fetch(x), path.read)'],
      ['[].prepend(user, [1, n])', '[].unshift(user, [1, n])']
    ]
    check_pairs('method_alias', calls, other)
    held(calls, int)
    held [
      ['x.days', 'x.day'], ['x.to_i.days', 'x.to_i.day'], ['x = 1; x.days', 'x = 1; x.day'],
      ['"x".days', '"x".day'], ['1.days', '1.hours'], ['1.days', '2.day'],
      ['1.days(:days)', '1.day(:day)'], ['1.days; p :days', '1.day; p :day'],
      ['1.days(n)', '1.day(user)'], ['1.days(n)', '1.day'], ['1.days { 1 }', '1.day { 1 }'],
      ['1.days(n: 2)', '1.day(n: 2)'], ['1&.days', '1.day'],
      ['[].prepend(fetch(x))', '[].unshift(fetch(y))'],
      ['[].prepend(a, b)', '[].unshift(b, a)'],
      ['[].prepend(work) rescue nil', '[].unshift(work) rescue false']
    ], int + other
    held [['1.day', '1.days']], []
  end

  def test_method_names_compose_only_along_declared_paths_on_one_class
    chain = %w[method-alias:Integer:a:b method-alias:Integer:c:b method-alias:Integer:c:d]
    pairs = [['1.a', '1.d'], ['2.c', '2.a'], ['1.d(x); 1.b', '1.a(x); 1.c']]
    check_pairs('method_alias', pairs, chain)
    check_pairs('method_alias', pairs, chain.reverse + %w[method-alias:Integer:a:c])
    cross = %w[method-alias:Integer:a:b method-alias:Float:c:b method-alias:Integer:c:d]
    held(pairs, cross)
    held [['1.a', '1.e'], ['1.a(:a)', '1.d(:d)'], ['0.5.a', '0.5.d']], chain
  end

  def test_a_predicate_depends_on_its_consumer
    negated = ['boolean-negation']
    nil_test = ['nil-comparison']
    both = negated + nil_test
    check_pairs('boolean_negation', [['!!!x', '!x'], ['!!work; other', 'work; other']], negated)
    check_pairs('nil_comparison', [['x == nil', 'x.nil?'], ['x === nil', 'x.nil?'],
                                   ['nil if x == nil', 'nil if x.nil?']], nil_test)
    mixed = [
      ['x != nil', '!x.nil?'],
      ['!!x; other', '!x.nil?; other'],
      ['!!callback; more; !!callback; done', '!callback.nil?; more; !callback.nil?; done'],
      ['begin; !!work; other; rescue; recover; end', 'begin; !work.nil?; other; rescue; recover; end']
    ]
    check_pairs('combined', mixed, both)
    [nil_test, negated, []].each { |args| held(mixed, args) }
    held [
      ['!!x', '!x.nil?'], ['!!x', 'x'], ['!x', 'x'],
      ['use(!!x)', 'use(!x.nil?)'], ['n = !!x; n', 'n = !x.nil?; n'],
      ['x == false', 'x.nil?'], ['nil == x', 'x.nil?'], ['x == other', 'x.nil?'],
      ['x === nil', '!x.nil?'], ['x.eql?(nil)', 'x.nil?'], ['x.equal?(nil)', 'x.nil?'],
      ['x == nil', 'other.nil?'], ['x.nil?(n)', 'x == nil'],
      ['if !!x; a; else; b; end', 'if x; a; else; b; end'],
      ['if !x; a; else; b; end', 'if x; b; else; a; end'],
      ['!!work; other', '!work.nil?; changed'],
      ['!!work; other', '!other.nil?; other'],
      ['x == nil; def g = 1', 'x.nil?; def g = 2'],
      ['x == nil rescue a', 'x.nil? rescue b']
    ], both
  end

  def test_return_contract_belongs_to_the_exact_predicate_receiver
    ops = %w[nil-comparison boolean-negation]
    ret = ['non-false:work']
    value = [
      ['!!work', '!work.nil?'], ['!!work()', '!work().nil?'], ['!!user.work', '!user.work.nil?'],
      ['use(!!work)', 'use(!work.nil?)'],
      ['begin; !!work; rescue; recover; ensure; done; end',
       'begin; !work.nil?; rescue; recover; ensure; done; end']
    ]
    check_pairs('combined', value, ops + ret)
    check_pairs('combined', value, ops + ['truthy:work'])
    check_pairs('combined', [%w[!!42 !42.nil?], %w[!!nil !nil.nil?], %w[!!true !true.nil?]], ops)
    [ops, ops + ['non-nil:work'], ops + ['truthy:other'], ret, ret + [ops.first],
     ret + [ops.last]].each { |args| held(value, args) }

    held [
      ['!!false', '!false.nil?'], ['!!work', 'work'], ['!!work(n)', '!work(n).nil?'],
      ['!!work {}', '!work {}.nil?'], ['!!work(key: n)', '!work(key: n).nil?'],
      ['!!work', '!other.nil?'], ['!!work', '!work().nil?'], ['!!work.other', '!work.other.nil?'],
      ['!!(x || work)', '!(x || work).nil?'], ['!!(x && work)', '!(x && work).nil?'],
      ['!!work', '!work.nil?; work'], ['!!work rescue a', '!work.nil? rescue b']
    ], ops + ret
  end

  def test_predicate_return_and_branch_need_different_postconditions
    branch = [['if !!work; a; else; b; end', 'if work; a; else; b; end']]
    check_pairs('combined', branch, %w[boolean-negation non-nil:work])
    held branch, %w[boolean-negation non-false:work]
    held branch, %w[boolean-negation]
    held [['!!work', 'work']], %w[boolean-negation truthy:work]
  end

  def test_exception_arguments_and_whole_image
    check_pairs('exception_construction', [
                  ['raise ArgumentError.new(msg)', 'raise ArgumentError, msg'],
                  ['raise ::StandardError.new(detail(x))', 'raise ::StandardError, detail(x)'],
                  ['raise NotImplementedError.new', 'raise NotImplementedError'],
                  ['raise App::Error.new("hi")', 'raise App::Error, "hi"'],
                  ['if ok; raise ArgumentError.new(msg); else; a; end',
                   'if ok; raise ArgumentError, msg; else; a; end'],
                  ['begin; raise ArgumentError.new(msg); rescue; recover; end',
                   'begin; raise ArgumentError, msg; rescue; recover; end']
                ])
    held [
      ['raise Other::Error.new(msg)', 'raise Other::Error, msg'],
      ['raise ArgumentError.new(msg)', 'raise ArgumentError, other'],
      ['raise ArgumentError.new(msg)', 'raise RuntimeError, msg'],
      ['raise ArgumentError.new(msg)', 'fail ArgumentError, msg'],
      ['raise ArgumentError.new(msg, x)', 'raise ArgumentError, msg, x'],
      ['raise ArgumentError.new(msg) { foo }', 'raise ArgumentError, msg'],
      ['raise ArgumentError.new(*args)', 'raise ArgumentError, *args'],
      ['obj.raise(ArgumentError.new(msg))', 'obj.raise(ArgumentError, msg)'],
      ['if x; raise ArgumentError.new(msg); end', 'unless x; raise ArgumentError, msg; end'],
      ['raise ArgumentError.new(msg); def g = 1', 'raise ArgumentError, msg; def g = 2'],
      ['raise ArgumentError.new(msg) rescue a', 'raise ArgumentError, msg rescue b']
    ]
  end

  def test_declared_returns_constrain_only_the_named_normal_return
    check_pairs('return_guards', [
                  ['s = lstat!; s && s.file?', 's = lstat!; s&.file?'],
                  ['x.value&.strip', 'x.value.strip'], ['x.ready?&.foo', 'x.ready?.foo']
                ])
    held [
      ['s = other!; s && s.file?', 's = other!; s&.file?'],
      ['s = x.value; s && s.foo', 's = x.value; s&.foo'],
      ['x.lstat!&.file?', 'x.lstat!.file?'],
      ['x.value(1)&.strip', 'x.value(1).strip'],
      ['x.value { foo }&.strip', 'x.value { foo }.strip'],
      ['x.value&.strip', 'x.value.upcase'],
      ['x.value', 'x']
    ]
  end

  def test_declared_global_reads_dispatch_through_only_the_connected_names
    names = %w[global-alias:$~:$LAST_MATCH_INFO global-alias:$!:$ERROR_INFO global-alias:$>:$DEFAULT_OUTPUT]
    reads = [['$~', '$LAST_MATCH_INFO'], ['$!', '$ERROR_INFO'], ['$>.write(x)', '$DEFAULT_OUTPUT.write(x)'],
             ['[$~, $!, $>]', '[$LAST_MATCH_INFO, $ERROR_INFO, $DEFAULT_OUTPUT]']]
    check_pairs('global_alias', reads + reads.map(&:reverse), names)
    held([['$0', '$PROGRAM_NAME'], ['$~', '$ERROR_INFO'], ['$! = x', '$ERROR_INFO = x'],
          ['$~', 'require "English"; $LAST_MATCH_INFO'], ['defined?($~)', 'defined?($LAST_MATCH_INFO)'],
          ['[$~, :$~]', '[$LAST_MATCH_INFO, :$LAST_MATCH_INFO]'], ['$>.write(x)', '$DEFAULT_OUTPUT.write(n)'],
          ['if x; $!; end', 'unless x; $ERROR_INFO; end']], names)
    held([['$&', '$MATCH']], ['global-alias:$&:$MATCH'])
    check_pairs('global_alias', [['$,', '$OFS']], ['global-alias:$,:$OFS'])
    check_pairs('global_alias', [['$:', '$LOAD_PATH']], ['global-alias:$::$LOAD_PATH'])
    check_pairs('global_alias', [['$LOAD_PATH', '$:']], ['global-alias:$LOAD_PATH:$:'])
    check_pairs('global_alias', [['$a', '$c']], %w[global-alias:$a:$b global-alias:$c:$b])
    check_pairs('global_alias', [['$a', '$c']], %w[global-alias:$a:$b global-alias:$b:$c global-alias:$c:$a])
    held([['$a', '$c']], %w[global-alias:$a:$b global-alias:$c:$d])
    check_pairs('global_alias', [['$0', '$app']], %w[program-name-alias global-alias:$PROGRAM_NAME:$app])
    check_pairs('combined', [['$!; n > 0', '$ERROR_INFO; n.positive?']], names + %w[number:n numeric-predicates])
  end

  def test_program_name_read_only
    check_pairs('program_name_alias', [
                  ['$0', '$PROGRAM_NAME'], ['File.basename($PROGRAM_NAME)', 'File.basename($0)'],
                  ['[$0, $0]', '[$PROGRAM_NAME, $PROGRAM_NAME]']
                ])
    held [
      ['$0 = x', '$PROGRAM_NAME = x'], ['$!', '$ERROR_INFO'], ['$~', '$LAST_MATCH_INFO'],
      ['$0', 'require "English"; $PROGRAM_NAME'], ['$0', '$other'],
      ['[$0, :$0]', '[$PROGRAM_NAME, :$PROGRAM_NAME]'],
      ['if x; $0; end', 'unless x; $PROGRAM_NAME; end']
    ]
  end

  def test_hash_key_alias_requires_same_ordinary_send
    check_pairs('hash_key_alias', [
                  ['x.has_key?(n)', 'x.key?(n)'], ['x.key?(k())', 'x.has_key?(k())'],
                  ['x.has_key?(:a) && x.has_key?(:b)', 'x.key?(:a) && x.key?(:b)']
                ])
    held [
      ['x.has_value?(n)', 'x.value?(n)'], ['x.has_key?(:a)', 'x.key?(:b)'],
      ['x.has_key?(n)', 'user.key?(n)'], ['x.has_key?(n)', 'x.fetch(n)'],
      ['x.has_key?(*n)', 'x.key?(*n)'], ['x.has_key?(a: n)', 'x.key?(a: n)'],
      ['x.has_key?(n) { 1 }', 'x.key?(n) { 1 }'], ['x.has_key?(n, user)', 'x.key?(n, user)'],
      ['has_key?(n)', 'key?(n)'], ['x.has_key?(n); :has_key?', 'x.key?(n); :key?']
    ]
  end

  def test_endless_slice_requires_direct_inclusive_indexing
    check_pairs('endless_slice', [
                  ['x[n..-1]', 'x[n..]'], ['x[user.length..-1]', 'x[user.length..]'],
                  ['x[offset..-1]', 'x[offset..]'], ['x[2..-1]', 'x[2..]'], ['x[-1..-1]', 'x[-1..]'],
                  ['[x[1..-1], x[1..-1]]', '[x[1..], x[1..-1]]'],
                  ['[x[2..-1], x[n..-1]]', '[x[2..], x[n..]]']
                ])
    held [
      ['n..-1', 'n..'], ['1..-1', '1..'], ['x[0..-1]', 'x'],
      ['x[n...-1]', 'x[n...]'], ['x[1...-1]', 'x[1...]'], ['x[n..-2]', 'x[n..]'],
      ['x[n..-1]', 'x[user..]'], ['x[1..-1]', 'x[2..]'], ['x[1.5..-1]', 'x[1.5..]'],
      ['x.slice(n..-1)', 'x.slice(n..)'], ['x[n..-1] = user', 'x[n..] = user'],
      ['x[n..-1, 1]', 'x[n.., 1]'], ['x[n..-1]', 'user[n..]'],
      ['[1..-1, x[n..-1]]', '[1.., x[n..]]'], ['[x[1..-1], -1]', '[x[1..], nil]'],
      ['[x[1..-1], [1..-1]]', '[x[1..], [1..]]']
    ]
  end

  def test_mixed_windows_require_every_assumption
    changes = [['x.has_key?($0) && user[n..-1]', 'x.key?($PROGRAM_NAME) && user[n..]']]
    check_pairs('combined', changes)
    ALIASES_AND_SLICES.each { |law| held changes, ALIASES_AND_SLICES - [law] }
    held [['x.has_key?($0); user[n..-1]', 'x.key?($PROGRAM_NAME); user[path..]']]
    check_pairs('combined', [['x.has_key?($0); n > 0', 'x.key?($PROGRAM_NAME); n.positive?']])
  end

  def test_mri_slice_bounds_with_ordinary_receivers
    [[], [1, 2, 3], '', 'あいう', "a\xFF".b].each do |receiver|
      (-5..5).each do |index|
        closed = receiver[index..-1] # rubocop:disable Style/SlicingWithRange
        endless = receiver[index..]
        assert_equal [closed], [endless]
        assert_equal closed.encoding, endless.encoding if closed.is_a?(String)
      end
    end
  end

  def test_independent_opt_ins_and_reverification
    pairs = [['$0', '$PROGRAM_NAME'], ['x.has_key?(n)', 'x.key?(n)'], ['x[n..-1]', 'x[n..]']]
    held pairs, BASE
    ALIASES_AND_SLICES.each_with_index { |law, i| held pairs - [pairs[i]], [law] }
    files = { 'names.rb' => "p $0\n", 'hash.rb' => "x.has_key?(:a)\n", 'slice.rb' => "def f(x, i)\n  x[i..-1]\nend\n" }
    project(files) do
      flag = "--assume=#{ALIASES_AND_SLICES.join(',')}"
      only = %w[--only Style/SpecialGlobalVars,Style/PreferredHashMethods,Style/SlicingWithRange]
      expected = ALIASES_AND_SLICES.map { |name| "prism_#{name.tr('-', '_')}" }.sort
      preview = cli('--lean', flag, *only, '--preview', '-j1')
      assert_equal expected, preview.filter_map { |row| row[:matched_by] }.sort
      assert_equal 3, cli(flag, *only, '--commit', '-j2').last[:commits]
      assert_includes cli('--verify', 'HEAD~3..HEAD', exit_code: 2), 'verification failed'
      checks = cli(flag, '--verify', 'HEAD~3..HEAD')
      assert_equal expected, checks.flat_map { |row| row[:matched_by].values }.sort
    end
  end

  def test_all_commit_verifies_mixed_changes_in_one_file
    project({ 'mixed.rb' => "def f(x, i)\n  x.has_key?($0) && user[i..-1]\nend\n" }) do
      flag = "--assume=#{ALIASES_AND_SLICES.join(',')}"
      only = %w[--only Style/SpecialGlobalVars,Style/PreferredHashMethods,Style/SlicingWithRange]
      assert_equal 1, cli(flag, *only, '--commit=all', '-j1').last[:commits]
      assert_includes File.read('mixed.rb'), 'x.key?($PROGRAM_NAME) && user[i..]'
      check = cli(flag, '--verify=all', 'HEAD~1..HEAD').first
      assert_equal 'prism_combined', check[:matched_by][:'mixed.rb']
      assert_includes cli('--assume=program-name-alias,hash-key-alias', '--verify=all', 'HEAD~1..HEAD',
                          exit_code: 2), 'verification failed'
    end
  end

  def test_numeric_type_evidence_and_direction
    check_pairs('numeric_predicates', [
                  ['n == 0', 'n.zero?'], ['n < 0', 'n.negative?'], ['0 < n', 'n.positive?'],
                  ['@offset > 0', '@offset.positive?'], ['xs.size > 0', 'xs.size.positive?'],
                  ['23 > 0', '23.positive?'], ['n < 0 || n > 0', 'n.negative? || n.positive?']
                ])
    held [
      ['n < 0', 'n.positive?'], ['n == 0', 'n.negative?'], ['0 < n', 'n.negative?'],
      ['n > 1', 'n.positive?'], ['x == 0', 'x.zero?'], ['x.casecmp(y) == 0', 'x.casecmp(y).zero?'],
      ['0 > sec', 'sec.negative?'], ['Complex(1, 2) > 0', 'Complex(1, 2).positive?'],
      ['nil == 0', 'nil.zero?'], ['x.size > 0', 'y.size.positive?']
    ]
  end

  # The Ruby source under test contains literal interpolation syntax.
  # rubocop:disable Lint/InterpolationCheck
  def test_nested_and_sequential_sites_need_all_their_laws
    before = 'x.has_key?($0); user[n..-1]; raise ArgumentError.new("why " + user) if n > 0; ' \
             's = lstat!; s && s.file?'
    after = 'x.key?($PROGRAM_NAME); user[n..]; raise ArgumentError, "why #{user}" if n.positive?; ' \
            's = lstat!; s&.file?'
    pairs = [[before, after]]
    check_pairs('combined', pairs)
    (BASE + ALIASES_AND_SLICES).each { |law| held pairs, (BASE + ALIASES_AND_SLICES - [law]) + operands(law) }
    held pairs, DECLARED - ['string:user']
    held pairs, DECLARED - ['number:n']
    held [[before, after.sub('why ', 'how ')], [before, after.sub('file?', 'directory?')],
          [before, after.sub('ArgumentError', 'TypeError')], [before, after.sub('user[n..]', 'x[n..]')]]
  end

  def test_nested_argument_cannot_consume_the_exception_or_drop_effects
    check_pairs('combined', [['raise ArgumentError.new("why " + user)', 'raise ArgumentError, "why #{user}"']])
    held [
      ['raise ArgumentError.new("why " + user)', 'raise ArgumentError, "why #{user}#{user}"'],
      ['raise ArgumentError.new(log("why " + user))', 'raise ArgumentError, "why #{user}"'],
      ['raise ArgumentError.new("why " + user)', 'fail ArgumentError, "why #{user}"']
    ]
  end

  def test_conversion_and_return_contracts_can_share_a_method
    laws = DECLARED + ['string-conversion']
    pairs = [
      ['[x.value&.strip, "a".to_s]', '[x.value.strip, "a"]'],
      ['n > 0 || x.to_s&.strip', 'n.positive? || x.to_s.strip'],
      ['[n > 0, "s"&.to_s]', '[n.positive?, "s"]'],
      ['[x.value&.strip, x.value&.strip, n == 0]', '[x.value.strip, x.value.strip, n.zero?]']
    ]
    check_pairs('combined', pairs, laws)
    held pairs.take(3), DECLARED
    held [
      ['[x.value&.strip, "a".to_s]', '[x.value.upcase, "a"]'],
      ['[x.value&.strip, user.to_s]', '[x.value.strip, user]'],
      ['[x.value&.strip, "a".to_s]', '[x.other.strip, "a"]'],
      ['[x.value(1)&.strip, "a".to_s]', '[x.value(1).strip, "a"]'],
      ['[x.value&.strip, "a".to_s]', '[x.value.strip, "b"]'],
      ['s = x.value; n == 0; s && s.strip', 's = x.value; n.zero?; s&.strip']
    ], laws
  end

  def test_all_commit_with_nested_arguments_and_return_contracts
    source = <<~RUBY
      def report(n, user)
        raise ArgumentError.new("bad " + user) if n == 0
      end

      def check_file
        s = lstat!
        s && s.file?
      end
    RUBY
    project({ 'mixed.rb' => source }) do
      laws = BASE + %w[number:n string:user]
      flag = "--assume=#{laws.join(',')}"
      only = %w[--only Style/RaiseArgs,Style/StringConcatenation,Style/NumericPredicate,Style/SafeNavigation]
      assert_equal 1, cli(flag, *only, '--commit=all', '-j2').last[:commits]
      result = File.read('mixed.rb')
      assert_includes result, 'raise ArgumentError, "bad #{user}" if n.zero?'
      assert_includes result, 's&.file?'
      verify = %w[--verify=all HEAD~1..HEAD]
      assert_equal 'prism_combined', cli(flag, *verify).first[:matched_by][:'mixed.rb']
      assert_equal 'prism_combined', cli('--lean', flag, *verify).first[:matched_by][:'mixed.rb']
      assert_includes cli("--assume=#{(laws - ['non-false:lstat!']).join(',')}", *verify, exit_code: 2),
                      'verification failed'
    end
  end

  def test_line_shifts_use_both_projections_unless_line_numbers_are_required
    check_pairs('numeric_predicates', [['p __LINE__; n < 0', "\np __LINE__; n.negative?"]])
    held [['p __LINE__; n < 0', 'p 2; n.negative?'],
          ['p __LINE__, 2; n < 0', "\np 2, __LINE__; n.negative?"]]
    project({ 'a.rb' => "p __LINE__\np $0\nh.has_key?(k)\n" }) do
      File.write('a.rb', "\np __LINE__\np $PROGRAM_NAME\nh.key?(k)\n")
      git('commit', '-am', 'shift')
      args = %w[--assume=program-name-alias,hash-key-alias --verify=all HEAD~1..HEAD]
      assert_equal 'prism_combined', cli(*args).first[:matched_by][:'a.rb']
      assert_includes cli(*args, '--compare=line-numbers', exit_code: 2), 'line-numbers'
      assert_includes cli(*args, '--lean', exit_code: 2), 'line-numbers'
    end
  end

  def test_string_order_encoding_and_arity
    check_pairs('string_concatenation', [
                  ['"ab" + user', '"ab#{user}"'], ['"[" + user + "]"', '"[#{user}]"'],
                  ['path + "/"', '"#{path}/"'], ['"/" + path', '"/#{path}"'],
                  ['"[" + xs.join(",")', '"[#{xs.join(",")}"'],
                  ['path + "/" + path', '"#{path}/#{path}"']
                ])
    held [
      ['"ab" + user', '"xy#{user}"'], ['"ab" + user', '"ab#{other}"'],
      ['"a" + user', '"#{user}a"'], ['"a" + user', '"a#{user}#{user}"'],
      ['"a" + nil', '"a#{nil}"'], ['"#<" + obj.class.name', '"#<#{obj.class.name}"'],
      ['user + "/"', '"#{user}/"'], ['"ab".b + "/"', '"#{"ab".b}/"'],
      ['1.to_s + "/"', '"#{1.to_s}/"'], ['xs.join + "/"', '"#{xs.join}/"'],
      ['path + "/"', '"#{path}/".freeze'], ['"a" + path; y', '"a#{path}"; z']
    ]
  end

  def test_dynamic_prefix_requires_an_encoding_promise
    user = '1.0.0.127'.encode(Encoding::US_ASCII)
    concatenated = user + '.in-addr.arpa' # rubocop:disable Style/StringConcatenation
    interpolated = "#{user}.in-addr.arpa"
    assert_equal concatenated.bytes, interpolated.bytes
    assert_equal Encoding::US_ASCII, concatenated.encoding
    assert_equal Encoding::UTF_8, interpolated.encoding
    held [['user + ".in-addr.arpa"', '"#{user}.in-addr.arpa"']]
  end

  def test_laws_do_not_leak_across_modes_or_between_scopes
    held [['raise App::Error.new(msg)', 'raise App::Error, msg'], ['n == 0', 'n.zero?'],
          ['"a" + user', '"a#{user}"']], BASE
    held [['xs.size > 0', 'xs.size.positive?'], ['raise ArgumentError.new(msg)', 'raise ArgumentError, msg']],
         ['non-false:lstat!']
    held [['s = lstat!; s && s.file?', 's = lstat!; s&.file?']], ['numeric-predicates']
    held [['p n; n < 0', 'p 0; n.negative?'], ['n < 0 # same', 'n.negative? # changed']]
  end

  # rubocop:enable Lint/InterpolationCheck

  def test_strict_lean_and_fallback_use_identical_declared_laws
    project({ 'test.rb' => "def test(n)\n  n == 0\nend\n" }) do
      args = %w[--only Style/NumericPredicate --assume=number:n --assume=numeric-predicates --preview -j1]
      regular = cli(*args)
      strict = cli('--lean', *args)
      [regular, strict].each do |rows|
        assert_equal %w[number:n numeric-predicates], rows.first[:assume]
        assert_equal(['prism_numeric_predicates'], rows.filter_map { |r| r[:matched_by] })
      end
    end
  end

  def test_multiple_sites_and_reverification
    files = { 'a.rb' => "def a(n)\n  n > 0 || n < 0\nend\n",
              'b.rb' => "raise ArgumentError.new('a') if x\nraise StandardError.new('b') if y\n",
              'c.rb' => "s = lstat!\ns && s.file?\n",
              'd.rb' => "def d(user)\n  'name=' + user\nend\n" }
    project(files) do
      options = ["--assume=#{BASE.join(',')}", '--assume=number:n,string:user',
                 '--only', 'Style/RaiseArgs,Style/StringConcatenation,Style/NumericPredicate,Style/SafeNavigation']
      assert_equal 0, cli(*options.drop(2), '--preview', '-j1').last[:changed]
      result = cli(*options, '--commit', '-j2')
      assert_equal 4, result.last[:commits]
      assert_includes git('log', '-1', '--format=%B'), 'Assumptions: exception-construction,non-false:lstat!'
      assert_includes cli('--verify', 'HEAD~4..HEAD', exit_code: 2), 'verification failed'
      checks = cli(*options.take(2), '--verify', 'HEAD~4..HEAD')
      expected = %w[prism_exception_construction prism_numeric_predicates
                    prism_return_guards prism_string_concatenation]
      assert_equal expected, checks.flat_map { |row| row[:matched_by].values }.sort
    end
  end

  private

  def compare(pairs, args)
    Queneau::VerificationPool.open(2, assume: args) do |pool|
      pool.map(pairs) do |(old, replacement), worker|
        before, after = [old, replacement].map { |s| "def f(n,user,path,x)\n#{s}\nend\n" }
        worker.verifier(before, 'example.rb').compare(after)
      end
    end
  end

  def operands(excluded)
    extra = []
    extra << 'number:n' unless excluded == 'numeric-predicates'
    extra << 'string:user' unless excluded == 'string-concatenation'
    extra
  end

  def check_dispatch(laws, name, eligible, ineligible)
    pairs = lambda do |expressions|
      expressions.product(['.', '&.']).map { |expr, op| ["#{expr}#{op}#{name}", expr] }
    end
    ok = pairs.call(eligible)
    check_pairs('identity', ok + ok.map(&:reverse), laws)
    held(pairs.call(ineligible), laws) unless ineligible.empty?
  end

  def check_pairs(law, pairs, args = DECLARED)
    pairs.zip(compare(pairs, args)).each do |pair, result|
      assert_equal "prism_#{law}", result.matched_by, pair.inspect
    end
  end

  def held(pairs, args = DECLARED)
    pairs.zip(compare(pairs, args)).each do |pair, result|
      assert result.reason, pair.inspect
    end
  end
end
