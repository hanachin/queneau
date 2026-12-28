# frozen_string_literal: true

require_relative 'test_helper'
require 'stringio'
require_relative '../tool/flow_check/audit'

# Run separately from the Ruby-only gem suite after lake build.
class FlowCheckerTest < Minitest::Test
  def test_manifest_comes_from_the_input_images
    before = 'def f; return 1; end; def g; return 2; end'
    left, right = [before, before.gsub('return ', '')].map { |s| Queneau::Bytecode.capture(s, 'a.rb') }
    graphs = Queneau::Bytecode::ControlFlow.decode(left, right)
    proof = Queneau::Bytecode::Bisimulation.certify(graphs)
    request = FlowCheck::Checker.request(left, right, graphs, proof)
    count, ids, rows, = request
    assert_equal [1, 2], ids
    FlowCheck::Checker.open do |checker|
      assert checker.valid?(request)
      refute checker.valid?([count, ids, rows, proof.take(1)])
      refute checker.valid?([count, ids, rows.take(1), proof.take(1)])
      refute checker.valid?([count, ids, rows, proof.reverse])
      refute checker.valid?([count, [1, 1], rows.take(1) * 2, proof.take(1) * 2])
      refute checker.valid?([2, ids, rows, proof])
      refute checker.valid?([count, [], [], []])
    end
  end

  def test_loops_ordered_branches_and_unreachable_code
    loop_graph = [[0, [['branchif', 0], [5, 0]]], [5, [['leave', 0], []]]]
    proof = [[0, 0], [5, 5]]
    FlowCheck::Checker.open do |checker|
      assert checker.valid?(request(loop_graph, loop_graph, proof))
      refute checker.valid?(request(loop_graph, loop_graph, [[0, 0]]))
      refute checker.valid?(request(loop_graph, loop_graph, [[5, 5]]))
      refute checker.valid?(request(loop_graph, loop_graph, [*proof, [5, 8]]))
      [[0, 5], [5], [5, 0, 5]].each do |edges|
        other = [[0, [['branchif', 0], edges]], loop_graph.last]
        refute checker.valid?(request(loop_graph, other, proof))
      end
      dead = [*loop_graph, [7, [['jump', 0], [0]]]]
      assert checker.valid?(request(loop_graph, dead, proof))
      refute checker.valid?(request(loop_graph, dead + dead.last(1), proof))
      refute checker.valid?(request(loop_graph, [*dead, [9, [['jump', 0], [15]]]], proof))
    end
  end

  def test_operands_are_compared_in_full
    label = ['opt_send_without_block', 8, [7, 28, 2, [1, 2]]]
    graph = ->(op) { [[0, [op, [2]]], [2, [['leave', 0], []]]] }
    proof = [[0, 0], [2, 2]]
    FlowCheck::Checker.open do |checker|
      assert checker.valid?(request(graph.call(label), graph.call(label), proof))
      [[8, 28, 2, [1, 2]], [7, 20, 2, [1, 2]], [7, 28, 1, [1, 2]], [7, 28, 2, [2, 1]]].each do |call|
        refute checker.valid?(request(graph.call(label), graph.call([*label.first(2), call]), proof))
      end
      [['other', 8, label.last], [label.first, 0, label.last]].each do |other|
        refute checker.valid?(request(graph.call(label), graph.call(other), proof))
      end
      refute checker.valid?(request(graph.call(['putobject', 0, 2**63]),
                                    graph.call(['putobject', 0, (2**63) + 1]), proof))
    end
  end

  def test_invalid_input_never_looks_like_a_match
    FlowCheck::Checker.open do |checker|
      ['{', 'null', '[-1,[],[],[]]', '[1,[0],[],[[0,[[0]]]]]'].each do |input|
        assert_equal 'invalid', checker.query(input)
      end
      assert_raises(RuntimeError) { checker.valid?([]) }
    end
  end

  def test_real_edits_preserve_the_projection_boundary
    sample = File.expand_path('../tool/flow_check/example.jsonl', __dir__)
    left, right = JSON.parse(File.read(sample)).fetch('versions')
    FlowCheck::Checker.open do |checker|
      output = StringIO.new
      audit = FlowCheck::Audit.new(checker, output: output)
      assert_equal 'prism_flow', compare(audit, left, right).matched_by
      assert_equal 'local-variable-names', compare(audit, left, right, compare_local_variable_names: true).reason
      assert_equal 1, output.string.lines.size
      assert_equal 'prism_flow', compare(audit, "p __LINE__\n#{left}", "\np __LINE__\n#{right}").matched_by
      assert_equal 3, output.string.lines.size
      assert_equal 'ISeq', compare(audit, left, right.sub('local_variables', 'another_call')).reason
      assert_equal 3, output.string.lines.size
    end
  end

  private

  def request(left, right, relation)
    [1, [0], [[0, [left, right]]], [[0, relation]]]
  end

  def compare(audit, left, right, **)
    FlowCheck::Verifier.new(left, 'example.rb', audit, **).compare(right)
  end
end

class LeanImagesTest < RepoTest
  LEAN = "--lean=#{FlowCheck::Checker::BINARY}".freeze
  SOURCE = "def f(x)\n  return local_variables\nend\n"
  COP = %w[--only Style/RedundantReturn,Lint/UnusedMethodArgument].freeze

  def test_files_and_git_use_the_same_checker
    project({ 'a.rb' => SOURCE, 'b.rb' => SOURCE }) do
      rows = cli(*COP, LEAN, '--preview', '-j1')
      assert_equal rows, cli(*COP, LEAN, '--preview', '-j2')
      assert_equal true, rows.first[:lean]
      assert_equal 4, rows.last[:lean_checks]
      assert_equal 4, rows.last[:lean_changed_iseqs]
      assert_equal 'local-variable-names', rows.find { |r| r[:status] == 'held' }[:reason]
      %w[cop all].each do |mode|
        records = cli(*COP, LEAN, '-j2', "--commit=#{mode}", '--branch', mode)
        assert_equal 1, records.last[:commits]
        assert_includes git('log', '-1', '--format=%B', mode), 'Flow-Checker: Lean (ibf-v1)'
        assert_equal SOURCE.sub('return ', '').chomp, git('show', "#{mode}:a.rb")
        result = cli(LEAN, '-j2', "--verify=#{mode}", "main..#{mode}").first
        assert result[:lean]
        assert_equal %w[prism_flow prism_flow], result[:matched_by].values
      end
      File.write('extra.rb', SOURCE)
      cli(*COP, LEAN, '-j2', 'extra.rb')
      assert_equal SOURCE.sub('return ', ''), File.read('extra.rb')
      assert_equal SOURCE, File.read('a.rb')
    end
  end

  def test_stdin_checks_identical_iseqs_and_preserves_line_numbers
    original = "p  42\n"
    out = StringIO.new
    err = StringIO.new
    args = [LEAN, '--only', 'Layout/ExtraSpacing', '-']
    assert_equal 0, Queneau::CLI.run(args, out: out, err: err, input: StringIO.new(original)), err.string
    assert_equal "p 42\n", out.string
    summary = JSON.parse(err.string.lines.last)
    assert_equal 2, summary['lean_checks']
    assert_equal 0, summary['lean_changed_iseqs']
    project({ 'a.rb' => "p __LINE__\n" }) do
      File.write('a.rb', "\np __LINE__\n")
      git('commit', '-qam', 'move line')
      assert_includes cli(LEAN, '--verify', exit_code: 2), 'line-numbers'
    end
  end

  def test_strict_checks_require_an_exact_match_and_still_go_through_lean
    source = "if active?\n  run\nend\n"
    project({ 'a.rb' => source }) do
      args = [LEAN, '--only', 'Style/IfUnlessModifier', '--preview']
      assert_equal 1, cli(*args).last[:changed]
      rows = cli(*args, '--compare=trace-events')
      assert_equal %w[iseq], rows.first[:sources]
      assert_equal 0, rows.last[:changed]
      assert_equal 1, rows.last[:lean_checks]
      File.write('a.rb', "p  42\n")
      rows = cli(LEAN, '--only', 'Layout/ExtraSpacing', '--preview', '--compare=trace-events,node-ids')
      assert_equal 'prism_iseq', rows.find { |r| r[:event] == 'decision' }[:matched_by]
      assert_equal 2, rows.last[:lean_checks]
    end
  end

  def test_binary_path_never_invokes_the_ruby_ibf_reader_or_search
    methods = []
    trace = TracePoint.new(:call) do |event|
      methods << event.method_id if event.path.include?('/queneau/bytecode')
    end
    project({ 'a.rb' => SOURCE }) do
      rows = trace.enable { cli(LEAN, '--preview', *COP, '-j1') }
      assert_equal 1, rows.last[:changed]
      assert_empty methods - [:check!]
    end
  end

  def test_guards_are_opt_in_for_real_corrections_and_git_verification
    before = "{k: :v}&.count\n"
    opts = [LEAN, '--only', 'Lint/RedundantSafeNavigation', '-j2']
    guards = '--sources=iseq,flow,guards'
    project({ 'a.rb' => before, 'b.rb' => before }) do
      assert_equal 0, cli(*opts, '--preview').last[:changed]
      assert_equal 0, cli(*opts, guards, '--preview', '--compare=trace-events').last[:changed]
      assert_equal 0, cli(*opts, guards, '--preview', '--compare=node-ids').last[:changed]
      rows = cli(*opts, guards, '--commit')
      matches = rows.count { |r| r[:matched_by] == 'prism_guards' }
      assert_equal 2, matches
      assert_equal 1, rows.last[:commits]
      assert_equal before.sub('&.', '.'), File.read('a.rb')
      assert_includes git('log', '-1', '--format=%B'), 'Comparison-Sources: iseq,flow,guards'
      assert_includes cli(LEAN, '--verify', exit_code: 2), 'ISeq'
      checked = cli(LEAN, '--sources=guards', '--verify', '-j2').first
      assert_equal %w[prism_guards prism_guards], checked[:matched_by].values
    end
  end

  def test_guards_propagate_facts_across_different_slots_copies_and_repeated_tests
    cases = [
      'def f(a,b); a&.foo(2) if a; end',
      'def f(a,b); a&.foo if a; b&.bar if b; end',
      'def f(a,b); if a; b=2; a&.foo; end; end',
      'def f(a); if a; x=a; x&.foo; end; end',
      'def f(a,b); a&.foo if b && a; end',
      'foo.each { |v| v&.bar if v }',
      'def f; x=false; x&.foo; end',
      'def f; x=42; x&.foo; end',
      'def f; x=[]; x&.size; end',
      'def f; x={}; x&.size; end',
      'def f; x="str"; x&.foo; end',
      "def a; 'a'&.foo; end; def b; 'b'&.foo; end"
    ]
    with_checker do
      cases.each do |before|
        after = before.gsub('&.', '.')
        assert_equal 'ISeq', check(before, after).reason, before
        assert_equal 'prism_guards', check(before, after, flags: 8).matched_by, before
        assert_equal 'prism_guards', check(after, before, flags: 8).matched_by, before
      end
    end
  end

  def test_retesting_a_local_can_remove_only_unreachable_sends
    with_checker do
      left = 'def f(x,y); if x; x ? foo(y) : bar; else; bar; end; end'
      right = left.sub('x ? foo(y) : bar', 'foo(y)')
      assert_equal 'ISeq', check(left, right).reason
      assert_equal 'prism_guards', check(left, right, flags: 8).matched_by
      assert_equal 'prism_guards', check(right, left, flags: 8).matched_by

      ['if y;', 'if x; x = false;', 'if x; run;', 'if x; x = y;'].each do |condition|
        pair = [left, right].map { |code| code.sub('if x;', condition) }
        assert_equal 'ISeq', check(*pair, flags: 8).reason, condition
      end
      assert_equal 'ISeq', check(left, right.sub('foo(y)', 'bar'), flags: 8).reason
      assert_equal 'ISeq', check(left, right.sub('foo(y)', 'foo(x)'), flags: 8).reason
    end
  end

  def test_guards_never_assume_that_observable_sends_are_pure
    with_checker do
      %w[length size count].each do |message|
        assert_equal 'ISeq', check("self[#{message} - 1]", 'self[-1]', flags: 8).reason
      end
      left = 'a.shuffle[1..(a.shuffle.length - 2)]'
      assert_equal 'ISeq', check(left, 'a.shuffle[1..-2]', flags: 8).reason
      assert_equal 'ISeq', check('def f(x); x.foo; x.foo; end', 'def f(x); x.foo; end', flags: 8).reason
    end
  end

  def test_conjunction_needs_nonfalse_including_when_the_value_is_nil
    with_checker do
      ['x=nil; x && x.foo', 'x="ok"; x && x.foo', 'x=1; x && x.foo', 'if x; x && x.foo; end'].each do |body|
        before = "def f(x); #{body}; end"
        after = before.sub('x && x.', 'x&.')
        assert_equal 'prism_guards', check(before, after, flags: 8).matched_by, before
        assert_equal 'prism_guards', check(after, before, flags: 8).matched_by, before
      end
      ['x=false;', 'x=lstat!;', 'x=other;', 'x="str"; x=false;', ''].each do |setup|
        before = "def f(x); #{setup} x && x.foo; end"
        assert_equal 'ISeq', check(before, before.sub('x && x.', 'x&.'), flags: 8).reason, before
      end
    end
  end

  def test_guards_refuse_unknown_calls_stale_facts_and_changes_on_other_paths
    cases = [
      'def f(a,b); a&.foo if b; end',
      'def f(x); if x; x=nil; x&.foo; end; end',
      'def f(x); if x; run; x&.foo; end; end',
      'def f(x); a = x ? [] : nil; a&.foo; end',
      'def f(x); a = []; a&.foo; a&.foo; end',
      'def f; a=nil; a&.foo; end',
      'def f; "s"&.foo; rescue; 1; end',
      'foo.each { v&.bar if v }',
      'self&.foo', 'a.to_s&.strip'
    ]
    with_checker do
      cases.each do |before|
        assert_equal 'ISeq', check(before, before.gsub('&.', '.'), flags: 8).reason, before
      end
      left = 'def f(x); if x; x&.run(1); else; 2; end; end'
      right = left.sub('&.', '.')
      [right.sub('run', 'go'), right.sub('1', '2'), right.sub('2', '1'), right.sub('if', 'unless')].each do |text|
        assert_equal 'ISeq', check(left, text, flags: 8).reason
      end
    end
  end

  def test_truthy_locals_can_replace_a_conditional_send_in_both_directions
    with_checker do
      ['[]', '{}', '42', '"text"', 'true', '(1..k)'].each do |value|
        left = "def f; x=#{value}; x.size if x; end"
        right = left.sub('x.size if x', 'x&.size')
        assert_equal 'prism_guards', check(left, right, flags: 8).matched_by, left
        assert_equal 'prism_guards', check(right, left, flags: 8).matched_by, left
      end
      %w[false nil other].each do |value|
        left = "def f; x=#{value}; x.size if x; end"
        assert_equal 'ISeq', check(left, left.sub('x.size if x', 'x&.size'), flags: 8).reason
      end
      left = 'def f; x=[]; y=1; y.size if x; end'
      assert_equal 'ISeq', check(left, left.sub('y.size if x', 'x&.size'), flags: 8).reason
    end
  end

  def test_guard_comparison_rejects_unresolved_paths_and_checks_every_body
    with_checker do
      left = "def f; 'a'&.foo; end; def g; 'b'&.foo; end"
      right = left.gsub('&.', '.')
      assert_equal 'prism_guards', check(left, right, flags: 8).matched_by
      assert_equal 2, @checker.stats[:lean_changed_iseqs]
      assert_equal 'ISeq', check(left, right.sub('b', 'c'), flags: 8).reason
      left = "def f(x); while x; 'a'&.foo; end; end"
      assert_equal 'ISeq', check(left, left.sub('&.', '.'), flags: 8).reason
      left = "def f; #{'a; ' * 130}'a'&.foo; end"
      assert_equal 'ISeq', check(left, left.sub('&.', '.'), flags: 8).reason
    end
  end

  def test_multiple_bodies_and_call_tables
    before = 'def f; return g(k: 1); end; def h; return 2; end'
    after = before.gsub('return ', '')
    with_checker do
      assert_equal 'prism_flow', check(before, after).matched_by
      assert_equal 2, @checker.stats[:lean_changed_iseqs]
      assert_equal 'ISeq', check(before, after, flags: 0).reason
      assert_equal 'prism_iseq', check(before, before).matched_by
      [after.sub('2', '3'), after.sub('k:', 'j:'), after.sub('g(', 'call('),
       after.sub('1)', '1, j: 2)'), after.sub('def h; 2; end', '')].each do |other|
        assert_equal 'ISeq', check(before, other).reason
      end
      assert_equal 'ISeq', check('price', 'price()').reason
      assert_equal 'ISeq', check('def f(x); 1; end', 'def f(y); 1; end').reason
    end
  end

  def test_lean_decodes_signed_back_edges_and_ordered_successors
    with_checker do
      left = 'begin; top; end while [1]'
      right = 'begin; top; end while true'
      assert_equal 'prism_flow', check(left, right).matched_by
      assert_equal 'ISeq', check('while ok; top; end', 'until ok; top; end').reason
      assert_equal 'prism_flow', check('if x; k; else; k; end', 'if x; else; end; k').matched_by
      assert_equal 'ISeq', check('if x; k; else; k; end', 'if x; else; k; end; k').reason
      ['def f(a = x); return a; end', 'def f; return x; rescue; nil; end'].each do |s|
        assert_equal 'ISeq', check(s, s.sub('return ', '')).reason
      end
    end
  end

  def test_new_flow_instructions_preserve_literals_branch_kind_and_stack_changes
    with_checker do
      ['def f; return {a: 1, b: 2}; end', 'def f; return [1, 2]; end',
       'def f(x); return x&.to_s; end',
       'def f(x); case x; in y then return 1; in z then return 2; in q; else; return 3; end; end'].each do |before|
        after = before.gsub('return ', '')
        assert_equal 'ISeq', check(before, after, flags: 0).reason
        assert_equal 'prism_flow', check(before, after).matched_by
        assert_equal 'prism_flow', check(after, before).matched_by
      end
      assert_equal 'ISeq', check('def f; return {a: 1, b: 2}; end', 'def f; {a: 1, b: 3}; end').reason
      assert_equal 'ISeq', check('def f(x); return x&.to_s; end', 'def f(x); x && x.to_s; end').reason
      assert_equal 'ISeq', check('def f(x); return x&.to_s; end', 'def f(x); x&.to_i; end').reason
    end
  end

  def test_exact_comparison_normalizes_offsets_without_losing_literal_metadata
    samples = [
      '[0.0, -0.0, 18446744073709551617, 1r, 3i, (1..2), "日本語", :y, /foo/i, nil, __ENCODING__]',
      'def f(x=1, a:, b: "s", **kw, &blk); [x,a,b,kw,blk]; end',
      'def f(x); -> { x.to_s }; rescue ArgumentError; nil; ensure; cleanup; end',
      'case x; when :a, :b; 0; when :c; 1; end',
      'def f; [1, 2, 3]; end',
      %q([{"a" => [1, 2]}, "\xff\x00".b]),
      "def f; /\#{value}/o; end"
    ]
    with_checker do
      samples.each do |source|
        assert_equal 'prism_iseq', check(source, ("\n" * 150) + source).matched_by, source
      end
      [["# frozen_string_literal: true\n'x'", "# frozen_string_literal: false\n'x'"],
       ['0.0', '-0.0'], ['/[a]/i', '/[a]/'], ['(1..3)', '(1...3)'],
       ['18446744073709551617', '18446744073709551618'], ['1r', '2r'],
       ['[1, 2]', '[2, 1]'], ['p __LINE__', "\np __LINE__"]].each do |left, right|
        assert_equal 'ISeq', check(left, right).reason, left
      end
    end
  end

  def test_whole_body_reuse_is_keyed_by_both_complete_binaries_and_arguments
    laws = ['global-alias:$!:$ERROR_INFO', 'program-name-alias']
    global = Queneau::Lean::Assumptions::MODES.fetch('global-alias')
    program = Queneau::Lean::Assumptions::MODES.fetch('program-name-alias')
    a, b = ['$!', '$ERROR_INFO'].map do |name|
      Queneau::Lean::Binary.compile("def g; 1; end; def f; #{name}; end", 'a.rb', specialized_instruction: false)
    end
    with_checker(assume: laws) do
      assert_equal 1, @checker.send(:query, a, b, global)
      assert_nil @checker.send(:query, a, b, program)
      assert_nil @checker.send(:query, a, b, global, [laws.last])
      assert_equal 1, @checker.send(:query, a, b, global)
      [a, b].each_with_index do |input, i|
        corrupted = input.bytes.dup
        corrupted.setbyte(0, 0)
        [input.with(bytes: corrupted), input.with(stamp: input.stamp + 1)].each do |invalid|
          pair = [a, b]
          pair[i] = invalid
          2.times do
            error = assert_raises(Queneau::Error) { @checker.send(:query, *pair, global) }
            assert_includes error.message, 'rejected IBF'
          end
          assert_equal 1, @checker.send(:query, a, b, global)
        end
      end
    end
  end

  def test_keeps_header_bits_and_rejects_invalid_input_even_when_both_sides_are_identical
    with_checker do
      binary = compile('"a unique literal"')
      flipped = binary.bytes.dup
      offset = flipped.index('a unique literal') - 3
      assert_equal 5, flipped.getbyte(offset) & 31
      flipped.setbyte(offset, flipped.getbyte(offset) ^ 64)
      assert_equal 'ISeq', compare(binary, binary.with(bytes: flipped)).reason
      [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 45, 46, 48].each do |i|
        bad = binary.bytes.dup
        bad.setbyte(i, 0xff)
        reject_bad(binary.with(bytes: bad))
      end
      reject_bad(binary.with(stamp: binary.stamp + 1))
      [0, 12, 48, binary.bytes.size - 1].each do |len|
        reject_bad(binary.with(bytes: binary.bytes.byteslice(0, len)))
      end
      assert_equal 'prism_iseq', compare(binary, binary).matched_by
    end
  end

  def test_reversed_ensure_range_from_mri_is_preserved
    source = 'def f(x);case x;when B;return unless b;else;return;end;c;ensure;log;end'
    binary = compile(source)
    # The four small integers are kind, start, end, continuation.
    row = [5, 30, 12, 38].map { |value| (2 * value) + 1 }.pack('C*')
    at = binary.bytes.index(row)
    assert at
    assert_equal at, binary.bytes.rindex(row)
    with_checker do
      assert_equal 'prism_iseq', check(source, "\n#{source}").matched_by
      assert_equal 'ISeq', check(source, source.sub('log', 'audit')).reason
      [4, 8].each do |flags|
        [1, 2, 3].each do |index|
          other = binary.with(bytes: binary.bytes.dup.tap { |v| v.setbyte(at + index, row.getbyte(index) + 2) })
          assert_equal 'ISeq', compare(binary, other, flags: flags).reason
        end
      end
      [[0, 3], [1, 120], [2, 120], [3, 120], [-1, 0]].each do |offset, value|
        bad = binary.bytes.dup
        bad.setbyte(at + offset, (2 * value) + 1)
        reject_bad(binary.with(bytes: bad))
      end
    end
  end

  def test_the_break_handler_must_target_the_block_and_the_actual_resume_pc
    source = 'def f(x); if x; return 42 if x&.respond_to?(audit { x = nil; break :itself }); end; 0; end'
    left = compile(source)
    right = compile(source.sub('&.', '.'))
    flag = Queneau::Lean::Checker::BLOCK_GUARDS
    with_checker(assume: ['sync-yield:audit']) do
      assert_equal 1, @checker.send(:query, left, right, flag)
      [left, right].each_with_index do |image, index|
        start = index.zero? ? 9 : 6
        row = [3, 9, start, start + 4, start + 4, 1].map { |i| (2 * i) + 1 }.pack('C*')
        pos = image.bytes.index(row)
        assert pos
        assert_equal pos, image.bytes.rindex(row)
        [2, 3, start + 1, start + 3, start + 5, 0].each_with_index do |value, field|
          bytes = image.bytes.dup
          bytes.setbyte(pos + field, (2 * value) + 1)
          pair = [left, right]
          pair[index] = image.with(bytes: bytes)
          assert_nil @checker.send(:query, *pair, flag), [index, field].inspect
        end
      end
    end
  end

  def test_rejects_a_redundant_event_header_even_on_identical_inputs
    # MRI emits an extended instruction header for the initial LINE event.
    # Clear its payload while leaving the marker and length intact. The
    # fields parse, but canonical re-encoding would drop the redundant byte.
    binary = compile('42')
    bytes = binary.bytes.dup
    assert_equal [31, 5], bytes.byteslice(48, 2).bytes
    bytes.setbyte(49, 1)
    bad = binary.with(bytes:)
    with_checker do
      error = assert_raises(Queneau::Error) { compare(bad, bad) }
      assert_includes error.message, 'rejected IBF: roundtrip'
      assert_equal 'prism_iseq', compare(binary, binary).matched_by
    end
  end

  def test_ids_and_events_are_optional_but_operands_are_not
    with_checker do
      assert_equal 'prism_iseq', check('p 1', 'p (1)').matched_by
      assert_equal 'ISeq', check('p 1', 'p (1)', flags: 1).reason
      assert_equal 'ISeq', check('p 1', 'p (2)').reason
      assert_equal 'prism_iseq', check("if a\n  b\nend", 'if a; b; end').matched_by
      assert_equal 'ISeq', check("if a\n  b\nend", 'if a; b; end', flags: 2).reason
    end
  end

  private

  def with_checker(assume: [])
    @checker = Queneau::Lean::Checker.new(FlowCheck::Checker::BINARY, assume: assume)
    yield
    @checker.finish!
  ensure
    @checker&.close
  end

  def compile(text)
    Queneau::Lean::Binary.compile(text, 'a.rb')
  end

  def check(left, right, flags: 4)
    compare(compile(left), compile(right), flags:)
  end

  def compare(left, right, flags: 4)
    sources = { 4 => %w[iseq flow], 8 => %w[iseq guards] }.fetch(flags, %w[iseq])
    @checker.compare(Queneau::Lean::Pending.new(left, right, flags, sources))
  end

  def reject_bad(binary)
    error = assert_raises(Queneau::Error) { compare(binary, binary) }
    assert_includes error.message, 'rejected IBF'
  end
end
