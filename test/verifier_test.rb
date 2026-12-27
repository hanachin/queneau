# frozen_string_literal: true

require_relative 'test_helper'

class VerifierTest < Minitest::Test
  PARSERS = [%w[prism parse.y], %w[prism], %w[parse.y]].freeze

  def difference(left, right, **)
    Queneau::Verifier.new(left, 'sample.rb', **).difference(right)
  end

  def test_conditionals_can_expose_an_equality_result_or_dispatch_negation
    positive = <<~RUBY
      x = Object.new
      def x.==(other) = :same
      p(x == :y ? true : false)
    RUBY
    negative = <<~RUBY
      x = Object.new
      def x.==(other) = self
      def x.! = :called
      p(x == 0 ? false : true)
    RUBY
    assert_equal 'ISeq', difference(positive, positive.sub(' ? true : false', ''))
    assert_equal 'ISeq', difference(negative, negative.sub('x == 0 ? false : true', '!(x == 0)'))
  end

  def test_truthy_predicate_result_can_differ_from_true
    before = <<~RUBY
      probe = Object.new
      def probe.zero? = :yes
      p(probe.zero? ? true : 5)
    RUBY
    assert_equal 'ISeq', difference(before, before.sub('zero? ? true : 5', 'zero? || 5'))
  end

  def test_conditional_read_can_call_a_method_twice
    before = <<~RUBY
      def value
        @count = (@count || 0) + 1
      end

      p(value ? value : 0)
    RUBY
    assert_equal 'ISeq', difference(before, before.sub('value ? value : 0', 'value || 0'))
  end

  def test_removing_conversions_can_expose_a_subclass_or_a_non_string_result
    pairs = [
      ['module App; class Hash < ::Hash; end; Hash.new(0).to_h; end', '.to_h'],
      ['module App; class Array < ::Array; end; Array[1, 2].to_a; end', '.to_a'],
      ['class Item; def inspect = 123; end; Item.new.inspect.to_s', '.to_s']
    ]
    pairs.each { |text, call| assert_equal 'ISeq', difference(text, text.sub(call, '')) }
  end

  def test_assignment_sites_affect_whether_a_proc_is_shareable
    before = <<~RUBY
      def self.pick(flag)
        if flag
          value = 1
        else
          value = 2
        end
        Ractor.make_shareable(-> { value }).call
      end
    RUBY
    after = before.sub(/if flag.*?end/m, 'value = if flag then 1 else 2 end')
    assert_equal 'ISeq', difference(before, after)
  end

  def test_merging_unless_with_if_can_introduce_a_call_to_bang
    setup = "class Flag; def ! = true; end; flag = Flag.new; enabled = true\n"
    assert_equal 'ISeq', difference("#{setup}p(:called) unless flag if enabled",
                                    "#{setup}p(:called) if enabled && !flag")
    assert_equal 'ISeq', difference("#{setup}if enabled; p(:called) unless flag; end",
                                    "#{setup}if enabled && !flag; p(:called); end")
  end

  def test_a_short_circuit_can_change_the_state_of_a_captured_variable
    before = <<~RUBY
      def self.run
        if source
          value = source
        else
          value = 0
        end
        Ractor.make_shareable(-> { value }).call
      end
    RUBY
    assert_equal 'ISeq', difference(before, before.sub(/if source.*?end/m, 'value = source || 0'))
  end

  def test_interpolation_can_change_symbol_or_key_rendering_even_with_a_dynamic_part
    pairs = [
      ["\"this is \#{a} with \#{{\"a\" => \"b\"}} now\"", %q("this is #{a} with {\"a\"=>\"b\"} now")],
      ["\"this is \#{a} with \#{%i[s1 s2]} now\"", %q("this is #{a} with [\"s1\", \"s2\"] now")],
      ["\"this is \#{a} with \#{{foo: 1}} now\"", "\"this is \#{a} with {:foo=>1} now\""]
    ]
    pairs.each { |left, right| assert_equal 'ISeq', difference(left, right) }
  end

  def test_validates_the_header_before_ignoring_the_source_hash
    left, right = ['p "abc"', "p 'abc'"].map { |s| RubyVM::InstructionSequence.compile(s) }
    refute_equal left.source_hash, right.source_hash
    refute_equal left.to_binary, right.to_binary
    payload = Queneau::Bytecode.payload(left.to_binary, left.source_hash)
    assert_equal payload, Queneau::Bytecode.payload(right.to_binary, right.source_hash)
    assert_raises(Queneau::Error) { Queneau::Bytecode.payload(left.to_binary, right.source_hash) }
    corrupt = left.to_binary
    corrupt.setbyte(0, 0)
    assert_raises(Queneau::Error) { Queneau::Bytecode.payload(corrupt, left.source_hash) }
  end

  def test_rejects_unknown_opcodes_and_corrupt_offsets
    iseq = RubyVM::InstructionSequence.compile('p 1')
    unknown = iseq.to_binary
    unknown[48, 2] = "\x06\xFE".b # compact integer for opcode 255, without events
    assert_raises(Queneau::Error) { Queneau::Bytecode.payload(unknown, iseq.source_hash) }
    corrupt = iseq.to_binary
    corrupt[28, 4] = [corrupt.bytesize].pack('L')
    assert_raises(Queneau::Error) { Queneau::Bytecode.payload(corrupt, iseq.source_hash) }
  end

  def test_ignores_columns_and_line_numbers_including_nested_records_and_alignment_changes
    assert_nil difference("x=1\n", "x = 1\n")
    assert_nil difference("p 1\n", "\n  p 1\n")
    src = <<~RUBY
      def f(a = Math::PI, b:, n: 1.25, **rest)
        a.times.map { |i| [i, b, n, rest, 123456789012345678901234567890, (1..4), 1r, 2i] }
      rescue StandardError
        :error
      ensure
        p __ENCODING__
      end
    RUBY
    shifted = ("\n" * 130) + src.lines.map { |line| (' ' * 140) + line }.join
    assert_nil difference(src, shifted)
    refute_equal Queneau::Bytecode.capture(src, 'f.rb'), Queneau::Bytecode.capture(shifted.sub('1.25', '1.5'), 'f.rb')
  end

  def test_signed_zero_is_preserved_by_each_comparison
    [['+0.0', '-0.0'], ['p 0e3', 'p -0e3'], ['def f = [0.0i]', 'def f = [-0.0i]'],
     ['[0.0, -0.0]', '[-0.0, 0.0]']].each do |left, right|
      assert_equal 'ISeq', difference(left, right)
      assert_equal 'ISeq', difference(right, left)
      PARSERS.each do |parsers|
        assert_equal 'AST', difference(left, right, sources: %w[ast], parsers: parsers)
        assert_equal 'ISeq', difference(left, right, sources: %w[iseq], parsers: parsers)
        assert_equal 'ISeq', difference(left, right, sources: %w[iseq ast], parsers: parsers)
      end
    end
    assert_nil difference('-0.0', '-0.00', sources: %w[ast])
    assert_nil difference('1.25', '1.250', sources: %w[ast])
    refute_equal Queneau::Bytecode.capture('a + b', 'f.rb'), Queneau::Bytecode.capture('a - b', 'f.rb')
    refute_equal Queneau::Bytecode.capture('p 12', 'f.rb'), Queneau::Bytecode.capture("\np 13", 'f.rb')
  end

  def test_line_values_can_shift_independently_in_the_same_file
    before = "p '前', __LINE__, __LINE__\n[1].map { __LINE__ }\n"
    after = "\np '前', __LINE__,\n  __LINE__\n\n[1].map { __LINE__ }\n"
    %w[prism parse.y].each do |parser|
      assert_nil difference(before, after, sources: %w[iseq], parsers: [parser])
      assert_nil difference(after, before, sources: %w[iseq], parsers: [parser])
      assert_equal 'line-numbers',
                   difference(before, after, sources: %w[iseq], parsers: [parser], compare_line_numbers: true)
    end
    assert_equal 'line-numbers',
                 difference(before, after, compare_line_numbers: true, sources: %w[ast], parsers: %w[prism])
    assert_equal 'line-numbers', difference('__LINE__', '1', compare_line_numbers: true)
  end

  def test_normalizing_line_values_still_checks_bytecode_when_the_ast_changes
    before = "if ok\n  p 7\nend\np __LINE__\n"
    after = "p 7 if ok\np __LINE__\n"
    assert_nil difference(before, after)
    assert_equal 'line-numbers', difference(before, after, compare_line_numbers: true)
    assert_equal 'AST', difference(before, after, sources: %w[ast], parsers: %w[prism])
    assert_equal 'ISeq', difference(before, after, compare_trace_events: true)
    assert_equal 'ISeq', difference(before, after.sub('7', '8'))
    assert_equal 'ISeq', difference(before, after.sub('ok', 'other'))
    assert_equal 'ISeq', difference('p __LINE__, 1', "\np 1, __LINE__")
    assert_equal 'ISeq', difference('p __LINE__, 2', "\np 1, __LINE__")
  end

  def test_only_prism_source_line_nodes_are_treated_as_line_values
    source = "p '__LINE__', :__LINE__, self.__LINE__ # __LINE__\n"
    assert_nil difference(source, "\n#{source}", compare_line_numbers: true)
    assert_equal 'ISeq', difference(source, source.sub("'__LINE__'", "'1'"))
    assert_equal 'comments', difference(source, source.sub('# __LINE__', '# 1'))
    assert_nil difference("p __LINE__\n", "p  __LINE__\n", compare_line_numbers: true)
  end

  def test_line_events_can_change_independently_of_opcodes_and_the_ast
    multiline = "if active?\n  run\nend\n"
    modifier = "run if active?\n"
    inline = "if active?; run; end\n"
    %i[compile_prism compile_parsey].each do |parser|
      original, *rewrites = [multiline, modifier, inline].map do |source|
        RubyVM::InstructionSequence.public_send(parser, source).to_a.last
      end
      assert_equal 2, original.count(:RUBY_EVENT_LINE)
      rewrites.each do |body|
        assert_equal original.grep(Array), body.grep(Array)
        assert_equal 1, body.count(:RUBY_EVENT_LINE)
      end
    end

    assert_equal 'AST', difference(multiline, modifier, sources: %w[ast], parsers: %w[prism])
    assert_nil difference(multiline, inline, sources: %w[ast iseq], compare_node_ids: true)
    assert_equal 'ISeq', difference(multiline, inline, sources: %w[ast iseq], compare_trace_events: true)
    verifier = Queneau::Verifier.new(multiline, 'sample.rb')
    assert_equal 'prism_iseq', verifier.compare(modifier).matched_by
    both = Queneau::Verifier.new(multiline, 'sample.rb', parsers: %w[prism parse.y])
    assert_equal 'parsey_ast', both.compare(modifier).matched_by
    assert_equal 'prism_ast', verifier.compare(inline).matched_by
    [modifier, inline].each do |candidate|
      assert_equal 'ISeq', difference(multiline, candidate, compare_trace_events: true)
      PARSERS.each do |parsers|
        assert_nil difference(multiline, candidate, sources: %w[iseq], parsers: parsers)
        assert_equal 'ISeq',
                     difference(multiline, candidate, sources: %w[iseq], parsers: parsers, compare_trace_events: true)
      end
    end
  end

  def test_trace_events_in_nested_iseqs_ignore_line_numbers_but_check_each_instruction
    ['def f', 'items.each do'].each do |opening|
      original = "#{opening}\n  if active?\n    run\n  end\nend"
      rewritten = "#{opening}\n  run if active?\nend"
      assert_nil difference(original, rewritten, sources: %w[iseq])
      assert_equal 'ISeq', difference(original, rewritten, compare_trace_events: true)
      assert_nil difference(original, "\n#{original}", compare_trace_events: true)
    end
    # The same number of line events attached to different instructions.
    assert_nil difference("x; y\nz", "x\ny; z", sources: %w[iseq])
    assert_equal 'ISeq', difference("x; y\nz", "x\ny; z", compare_trace_events: true)
  end

  def test_ignoring_line_events_preserves_call_and_return_bits
    # MRI event.h defines CALL/RETURN as bits 3/4, B_CALL/B_RETURN as bits 8/9.
    { 'def f' => 3, 'items.each do' => 8 }.each do |opening, bit|
      source = "#{opening}\n  x\n  y\nend"
      relaxed, strict = [false, true].map do |enabled|
        records, = Queneau::Bytecode.capture(source, 'sample.rb', compare_trace_events: enabled)
        records.last[1] # The nested ISeq's opcode, event and operand stream.
      end
      assert_equal (1 << bit) | 1, strict[1]
      assert_equal 1 << bit, relaxed[1]
      assert_equal 1 << (bit + 1), relaxed.last
      assert_equal strict.last, relaxed.last
    end
  end

  def test_parsey_can_match_when_prism_bytecode_and_ast_differ
    before = "def f\n  return 42\nend\n"
    after = before.sub('return ', '')
    both = Queneau::Verifier.new(before, 'f.rb', parsers: %w[prism parse.y])
    assert_equal 'parsey_iseq', both.compare(after).matched_by
    assert_equal 'ISeq', difference(before, after)
    assert_equal 'ISeq', difference(before, after, sources: %w[iseq])
    assert_nil difference(before, after, sources: %w[iseq], parsers: %w[parse.y])
    assert_equal 'ISeq', difference(before, after, sources: %w[iseq], parsers: %w[prism])
    assert_equal 'AST', difference(before, after, sources: %w[ast], parsers: %w[prism])
    assert_nil difference(before, after, sources: %w[ast iseq], parsers: %w[parse.y])
    assert_equal 'ISeq', difference(before, after, sources: %w[iseq], parsers: %w[parse.y], compare_node_ids: true)
    assert_equal 'ISeq', difference(before, after.sub('42', '43'))
    assert_equal 'comments', difference(before, after.sub('42', '42 # note'))
  end

  def test_all_modes_keep_the_common_checks
    [%w[ast], %w[iseq], %w[ast iseq]].product(PARSERS).each do |sources, parsers|
      verifier = Queneau::Verifier.new("x = 1 # note\n", 'f.rb', sources: sources, parsers: parsers)
      assert_nil verifier.difference("x=1 # note\n")
      assert_equal 'comments', verifier.difference("x = 1 # changed\n")
      renamed = verifier.difference("y = 1 # note\n")
      sources == %w[ast] ? assert_equal('AST', renamed) : assert_nil(renamed)
      assert_equal 'syntax error', verifier.difference("x = ( # note\n")
      refute_nil verifier.difference("x = 2 # note\n")
    end
  end

  def test_warning_comparison_is_independent_of_the_selected_representation
    misaligned = "def answer\n  42\n  end\n"
    aligned = misaligned.sub('  end', 'end')
    [%w[ast], %w[iseq], %w[ast iseq]].product(PARSERS).each do |sources, parsers|
      options = { sources: sources, parsers: parsers }
      assert_nil difference(misaligned, aligned, **options)
      assert_nil difference(aligned, misaligned, **options)
      assert_equal 'warnings', difference(misaligned, aligned, **options, compare_warnings: true)
      assert_equal 'warnings', difference(aligned, misaligned, **options, compare_warnings: true)
    end
  end

  def test_ignoring_warnings_still_checks_the_code_when_an_unused_assignment_is_removed
    original = "def run\n  result = compute\n  log\nend\n"
    candidate = original.sub('result = ', '')
    assert_equal 'ISeq', difference(original, candidate)
    assert_equal 'warnings', difference(original, candidate, compare_warnings: true)
  end

  def test_ignores_multibyte_node_ids_in_nested_code_without_losing_tables_by_default
    src = <<~RUBY
      def f(a = 1, b: 2)
        x = (a)
        [x].map { |i| i + b }
      rescue StandardError
        :err
      end
    RUBY
    nested = src.sub('(a)', "#{'(' * 140}a#{')' * 140}")
    strict = Queneau::Verifier.new(src, 'sample.rb', compare_node_ids: true)
    assert_equal 'ISeq', strict.difference(nested)
    verifier = Queneau::Verifier.new(src, 'sample.rb')
    assert_nil verifier.difference(nested)
    assert_equal 'ISeq', verifier.difference(nested.sub('b: 2', 'b: 3'))
    assert_equal 'ISeq', verifier.difference(nested.sub('StandardError', 'RuntimeError'))
    assert_nil verifier.difference(nested.gsub('x', 'y'))
    assert_equal 'ISeq', verifier.difference(nested.sub('[x]', '[a]'))
    assert_equal 'ISeq', verifier.difference(nested.sub('.map', '.each'))
    assert_equal 'ISeq', verifier.difference(nested.sub('i + b', 'i - b'))
  end

  def test_iseq_and_instruction_node_ids_are_each_opt_in
    iseq = RubyVM::InstructionSequence.compile('p 1')
    bytes = iseq.to_binary
    node_id, info = node_id_offsets(bytes)
    # Change one ID at a time. The stream length occupies one byte for this fixture.
    [node_id, info + 1].each do |pos|
      changed = bytes.dup
      changed.setbyte(pos, bytes.getbyte(pos) ^ 2)
      assert_equal Queneau::Bytecode.payload(bytes, iseq.source_hash),
                   Queneau::Bytecode.payload(changed, iseq.source_hash)
      refute_equal Queneau::Bytecode.payload(bytes, iseq.source_hash, compare_node_ids: true),
                   Queneau::Bytecode.payload(changed, iseq.source_hash, compare_node_ids: true)
    end
  end

  def test_checks_the_node_id_stream_before_omitting_it
    iseq = RubyVM::InstructionSequence.compile('p 1')
    bytes = iseq.to_binary
    _, info = node_id_offsets(bytes)
    # A zero size, a size extending into another table, and invalid varints.
    [[info, 1], [info, 127], [info + 1, 128], [info + 4, 255]].each do |pos, byte|
      invalid = bytes.dup
      invalid.setbyte(pos, byte)
      assert_raises(Queneau::Error) { Queneau::Bytecode.payload(invalid, iseq.source_hash) }
      assert_raises(Queneau::Error) { Queneau::Bytecode.payload(invalid, iseq.source_hash, compare_node_ids: true) }
    end
  end

  def test_preserves_string_freezing_and_exception_handlers
    [['# frozen_string_literal: true', '# frozen_string_literal: false'],
     ['def f; call; rescue; :a; end', 'def f; call; rescue; :b; end']].each do |left, right|
      refute_equal Queneau::Bytecode.capture("#{left}\n'hello'", 'f.rb'),
                   Queneau::Bytecode.capture("#{right}\n'hello'", 'f.rb')
    end
  end

  def test_quoted_utf8_literal_in_nested_iseq
    assert_nil difference('def f; ["映画"].map { |s| s.upcase }; end',
                          "def f; ['映画'].map { |s| s.upcase }; end")
  end

  def test_compares_numbers_hash_order_and_nested_code
    [['100', '1e2'], ['{a: 1, b: 2}', '{b: 2, a: 1}'],
     ['def f; 1; end', 'def f; 2; end'], ['"a"', '"b"']].each do |a, b|
      refute_nil difference(a, b)
      refute_equal Queneau::Bytecode.capture(a, 'f.rb'), Queneau::Bytecode.capture(b, 'f.rb')
    end
  end

  def test_ignores_comment_and_warning_positions
    assert_nil difference('x=1 # note', 'x = 1 # note')
    assert_nil difference("x=1\n", "\nx=1\n", compare_warnings: true)
    assert_nil difference("# 日本語\nx=1 # note\n", "\n  # 日本語\n  x = 1 # note\n")
    assert_nil difference("=begin\ntext\n=end\np 1\n", "\n=begin\ntext\n=end\np 1\n")
    assert_nil difference("p __LINE__ # note\n", "\np __LINE__ # note\n", sources: %w[iseq])
  end

  def test_ignores_only_outer_comment_whitespace_by_default
    [
      ['p 1 # note', 'p 1 # note '],
      ["#名前\n", "#  名前\t\n"],
      ["p 1 #\t a  b  \n", "p 1 #a  b\n"],
      ["=begin rdoc\n  hello  \n=end\n", "=begin rdoc\nhello\n=end\n"]
    ].each do |before, after|
      assert_nil difference(before, after)
      assert_equal 'comments', difference(before, after, compare_comment_whitespace: true)
    end
    assert_nil difference("# hello\n", "\n# hello\n", compare_comment_whitespace: true)
    assert_equal 'comments', difference('p 1 #a  b', 'p 1 # a b')
    assert_equal 'comments', difference("=begin\na\n b\n=end\n", "=begin\na\nb\n=end\n")
    assert_equal 'comments', difference("=begin rdoc\na\n=end\n", "=begin\na\n=end\n")
  end

  def test_empty_comments_are_independent_of_comment_whitespace
    ["#\np 1", "  # \t\np 1", 'p 1 #', 'p 1 #  '].each do |source|
      assert_nil difference(source, 'p 1')
      assert_nil difference(source, 'p 1', compare_comment_whitespace: true)
      assert_equal 'comments', difference(source, 'p 1', compare_empty_comments: true)
    end
    assert_nil difference("#\n", "# \n", compare_empty_comments: true)
    assert_equal 'comments', difference("#\n", "# \n", compare_empty_comments: true, compare_comment_whitespace: true)
    assert_equal 'comments', difference("##\np 1", 'p 1')
    assert_equal 'comments', difference("=begin\n=end\np 1", 'p 1')
    assert_equal 'comments', difference("# note\np 1", "#\np 1")
  end

  def test_keeps_comment_text_order_and_duplicates
    assert_equal 'comments', difference("# one\n# two\np 1", "# two\n# one\np 1")
    assert_equal 'comments', difference("# note\n# note\np 1", "# note\np 1")
    assert_equal 'comments', difference("# typed: true\np 1", "# typed: false\np 1")
    assert_equal 'comments', difference("# frozen_string_literal: true\n'x'",
                                        "# frozen_string_literal: false\n'x'")
  end

  def test_preserves_active_directives_when_the_comment_text_is_unchanged
    script = "#!/usr/bin/env ruby\np 1\n"
    assert_equal 'comments', difference(script, script.sub('#!', '# !'))
    assert_equal 'comments', difference(script, script.sub("ruby\n", "ruby \n"))
    assert_equal 'comments', difference(script, "\n#{script}")
    assert_equal 'comments', difference("\n#{script}", script)
    assert_nil difference(script, "#!/usr/bin/env ruby\n\np 1\n")
    original = "# frozen_string_literal: true\np 1\np 'x'\n"
    moved = "p 1\n# frozen_string_literal: true\np 'x'\n"
    assert_equal 'ISeq', difference(original, moved)
    assert_equal 'warnings', difference(original, moved, compare_warnings: true)
  end

  def test_optional_warning_check_keeps_content_order_and_count
    assert_equal 'warnings', difference('x=1', 'p 1', compare_warnings: true)
    assert_equal 'warnings', difference("x=1\n", "\ny=1\n", compare_warnings: true)
    assert_equal 'warnings', difference("x=1\ny=2\n", "y=2\nx=1\n", compare_warnings: true)
    assert_equal 'warnings', difference("def f; x=1; end\ndef g; x=1; end", 'def f; x=1; end', compare_warnings: true)
  end

  def test_missing_calls_with_and_without_vcall_raise_different_errors
    bare = "def price\n  catalog_price\nrescue NoMethodError\n  :fallback\nend"
    assert_raises(NameError) { Class.new { class_eval(bare) }.new.price }
    %w[self.catalog_price catalog_price()].each do |call|
      explicit = bare.sub('catalog_price', call)
      assert_equal :fallback, Class.new { class_eval(explicit) }.new.price
      assert_equal 'ISeq', difference(explicit, bare)
      assert_nil difference(explicit, bare, compare_vcall: false)
      assert_equal 'AST', difference(explicit, bare, compare_vcall: false, sources: %w[ast], parsers: %w[prism])
    end
  end

  def test_ignoring_vcall_still_checks_method_names_arguments_locals_and_nested_calls
    source = 'def f; [1].map { log(price(), unit: Math::PI) }; rescue; price(); end'
    bare = source.gsub('price()', 'price')
    %w[prism parse.y].each do |parser|
      assert_equal 'ISeq', difference(source, bare, sources: %w[iseq], parsers: [parser])
      verifier = Queneau::Verifier.new(source, 'sample.rb', sources: %w[iseq], parsers: [parser], compare_vcall: false)
      assert_equal "#{parser.delete('.')}_iseq", verifier.compare(bare).matched_by
      [bare.sub('price', 'cost'), bare.sub('price', 'price(1)'), bare.sub('unit:', 'tax:'),
       bare.sub('PI', 'E'), bare.sub('rescue', 'rescue StandardError')].each do |candidate|
        assert_equal 'ISeq', verifier.difference(candidate)
      end
      assert_equal 'ISeq',
                   difference('x = 1; x()', 'x = 1; x', sources: %w[iseq], parsers: [parser], compare_vcall: false)
    end
    assert_equal 'comments', difference('price() # old', 'price # new', compare_vcall: false)
  end

  def test_call_table_preserves_holes_other_flags_and_keyword_ids_and_checks_the_size
    # A hole, a VCALL with FCALL|ARGS_SIMPLE and a call with one keyword.
    fields = [0, 7, 28, 0, 0, 8, 36, 1, 1, 9]
    bytes = fields.map { |n| (n << 1) | 1 }.pack('C*')
    table = Queneau::Bytecode::CallTable
    objects = Queneau::Bytecode::Objects.new(Array.new(10))
    10.times { |i| objects.reference(i) }
    assert_equal fields, table.new(bytes, 0).read(3, objects, true)
    assert_equal [0, 7, 20, 0, 0, 8, 36, 1, 1, 9], table.new(bytes, 0).read(3, objects, false)
    assert_raises(Queneau::Error) { table.new(bytes, 0).read(2, objects, false) }
    assert_raises(Queneau::Error) { table.new(bytes.chop, 0).read(3, objects, false) }
  end

  def test_bare_rescue_and_constant_lookup_differ_even_without_optimizations
    implicit = "def price\n  raise RuntimeError\nrescue\n  :fallback\nend"
    explicit = implicit.sub('rescue', 'rescue StandardError')
    assert_equal 'ISeq', difference(implicit, explicit)
    %i[compile_prism compile_parsey].product([nil, false]).each do |compiler, options|
      images = [implicit, explicit].map do |src|
        iseq = RubyVM::InstructionSequence.public_send(compiler, src, 'sample.rb', 'sample.rb', 1, options)
        Queneau::Bytecode.payload(iseq.to_binary, iseq.source_hash)
      end
      refute_equal images.first, images.last
    end
    scope = Class.new
    scope.const_set(:StandardError, ArgumentError)
    scope.class_eval(implicit)
    assert_equal :fallback, scope.new.price
    scope.class_eval(explicit)
    assert_raises(RuntimeError) { scope.new.price }
  end

  def test_rejects_invalid_syntax
    assert_equal 'syntax error', difference('p 1', 'def (')
  end

  def test_no_ast_retains_other_checks
    verifier = Queneau::Verifier.new("x = ?a\n", 'sample.rb', sources: %w[iseq], compare_warnings: true)
    assert_nil verifier.difference("x = 'a'\n")
    assert_equal 'ISeq', verifier.difference("x = 'b'\n")
    assert_equal 'comments', verifier.difference("x = ?a # note\n")
    assert_equal 'warnings', verifier.difference("y = ?a\n")
    assert_equal 'syntax error', verifier.difference("x = (\n")
    assert_equal '__END__', verifier.difference("x = ?a\n__END__\n")
    line = Queneau::Verifier.new('p __LINE__', 'sample.rb', sources: %w[iseq])
    assert_nil line.difference("\np __LINE__")
    assert_equal 'ISeq', line.difference("\np __LINE__ + 1")
  end

  def test_bytecode_at_line_one_does_not_prove_equality_at_another_start_line
    verifier = Queneau::Verifier.new('__LINE__', 'sample.rb')
    assert_nil verifier.difference('1')
    assert_equal 'AST',
                 Queneau::Verifier.new('__LINE__', 'sample.rb', sources: %w[ast], parsers: %w[prism]).difference('1')
    assert_equal 42, RubyVM::InstructionSequence.compile('__LINE__', 'sample.rb', 'sample.rb', 42).eval
    assert_equal 1, RubyVM::InstructionSequence.compile('1', 'sample.rb', 'sample.rb', 42).eval
  end

  def test_unsupported_inputs_on_either_side
    ["p 1\n__END__\ndata\n", "p 1\r\n", "# encoding: us-ascii\np 1", "\uFEFFx", "\xFF", "\0"].each do |src|
      assert_raises(Queneau::Unsupported) { Queneau::Verifier.new(src, 'sample.rb') }
      refute_nil difference('p 1', src)
    end
  end

  private

  def node_id_offsets(bytes)
    index = bytes.unpack1('L', offset: 28)
    body = bytes.unpack1('L', offset: index)
    reader = Queneau::Bytecode::Reader.new(bytes, body)
    16.times { reader.value }
    node_id = reader.pos # Field 16 is location.node_id.
    info = body - Array.new(6) { reader.value }.last # Field 21 locates the instruction ID stream.
    [node_id, info]
  end
end
