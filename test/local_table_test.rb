# frozen_string_literal: true

require_relative 'test_helper'

class LocalTableTest < RepoTest
  def test_all_cops_use_the_same_comparison_even_without_a_rubocop_registration
    before = 'def f(left, right) = left - right'
    after = 'def f(x, y) = x - y'
    inspector = Object.new
    inspector.define_singleton_method(:propose) do |_path, text, _cop|
      Queneau::Inspector::Batch.new(after, text == before ? 1 : 0, true, nil)
    end
    default = Queneau::Selector.new(inspector, 4)
    strict = Queneau::Selector.new(inspector, 4, compare_local_variable_names: true)
    assert_equal after, default.select('x.rb', before, 'Example/CustomRename').text
    assert_equal 'local-variable-names', strict.select('x.rb', before, 'Example/CustomRename').reason
    assert_different before, 'def f(x, y) = y - x'
  end

  def test_operator_block_and_assignment_fixes_share_the_same_git_verification
    config = "#{CONFIG}Style/SingleLineBlockParams:\n  Enabled: true\n"
    args = %w[--only Naming/BinaryOperatorParameterName,Style/SingleLineBlockParams,Lint/UselessAssignment]
    files = { 'a.rb' => "def +(amount) = amount + 1\n",
              'b.rb' => "xs.reduce { |total, n| total + n }\n",
              'c.rb' => "def f(pair); first, rest = pair; first; end\n" }
    project(files, config: config) do
      assert_empty cli(*args, '--diff', '--compare=local-variable-names')
      assert_equal cli(*args, '--head'), cli(*args, '--head', '-j3')
      assert_equal 3, cli(*args, '--commit', '-j3').last[:commits]
      assert_equal "def +(other) = other + 1\n", File.read('a.rb')
      assert_equal "xs.reduce { |acc, elem| acc + elem }\n", File.read('b.rb')
      assert_equal "def f(pair); first, _ = pair; first; end\n", File.read('c.rb')
      assert_equal 3, cli('--verify=cop', 'HEAD~3', '-j2').size
      assert_equal files.keys, cli('--verify=all', 'HEAD~3', '-j2').first[:paths]
      error = cli('--verify=all', 'HEAD~3', '--compare=local-variable-names', exit_code: 2)
      assert_includes error, 'local-variable-names'
    end
  end

  def test_operator_correction_must_preserve_calls_hash_keys_and_captured_slots
    project({ 'a.rb' => "def +(amount) = amount + other\n",
              'b.rb' => "def +(amount) = {amount:}\n",
              'c.rb' => "def +(amount) = [1].map { |other| amount + other }\n" }) do
      rows = cli('--only', 'Naming/BinaryOperatorParameterName', '--preview', '-j2')
      assert_equal(%w[held held held], rows.filter_map { |r| r[:status] })
      assert_equal 0, rows.last[:changed]
    end
  end

  def test_outer_variable_names_resolve_to_slots_at_the_correct_depth
    source = 'def f(x, y); xs.each { |z| ys.each { x = y + z } }; x; end'
    renamed = 'def f(b, a); xs.each { |v| ys.each { b = a + v } }; b; end'
    assert_rename source, renamed
    assert_different source, renamed.sub('a + v', 'v + a')
    assert_different source, renamed.sub('b = a', 'a = b')
    assert_different source, renamed.sub('b = a', 'b = b')
    assert_rename 'def f(a); -> { a }; end', 'def f(b); -> { b }; end'
    assert_rename 'def f(x); work; rescue => err; [x, err]; end',
                  'def f(other); work; rescue => ex; [other, ex]; end'
  end

  def test_parameter_structure_keyword_names_and_global_names_are_still_compared
    [
      ['def f(x:) = x', 'def f(y:) = y'],
      ['def f(x: 1) = 1', 'def f(y: 1) = 1'],
      ['def f(a, b) = a', 'def f(a) = a'],
      ['def f(x, y) = x', 'def f(x, y = nil) = x'],
      ['def f(*args) = g(*args)', 'def f(*) = g(*)'],
      ['def f(**kwargs) = g(**kwargs)', 'def f(**) = g(**)'],
      ['x = $0', 'y = $PROGRAM_NAME'],
      ['x = $!', 'y = $ERROR_INFO'],
      ['x = $1', 'y = $2']
    ].each { |before, after| assert_different before, after }
  end

  def test_safe_forwarding_corrections_can_observe_mutations_to_the_callers_collection
    # Given f(items, *items), forwarding with * can reuse the caller's array.
    # The same applies to k(hash, **hash). Named rest arguments take copies.
    source = <<~RUBY
      def f(items, *args)
        items << 2
        collect(*args)
      end

      def k(hash, **kwargs)
        hash[:two] = 2
        options_for(**kwargs)
      end
    RUBY
    cop = 'Style/ArgumentsForwarding'
    project({ 'a.rb' => source }, config: "#{CONFIG}#{cop}:\n  Enabled: true\n") do
      batch = Queneau::Inspector.new([]).propose('a.rb', source, cop)
      refute batch.unsafe
      assert_includes batch.text, 'collect(*)'
      assert_includes batch.text, 'options_for(**)'
      assert_different source, batch.text
      assert_empty cli('--only', cop, '--diff')
    end
  end

  def test_local_name_symbols_can_be_shared_by_unrelated_objects
    [
      ['[:x, :y]', '[:y, :x]'],
      ['{x: 1, y: 2}', '{y: 1, x: 2}'],
      ['obj.x', 'obj.y'],
      ['obj.call(x: 1)', 'obj.call(y: 1)'],
      ['case v; when :x then 1; when :a then 2; end', 'case v; when :y then 1; when :a then 2; end'],
      ['def x; 1; end', 'def y; 1; end']
    ].each do |left, right|
      assert_rename "x = source; #{left}", "y = source; #{left}"
      assert_different "x = source; #{left}", "y = source; #{right}"
    end
    assert_rename 'def f(x, k: :x) = x', 'def f(y, k: :x) = y'
    assert_different 'def f(x, k: :x) = x', 'def f(y, k: :y) = y'
  end

  def test_object_indices_shift_across_compact_integer_boundaries
    symbols = Array.new(150) { |i| ":v#{i}" }.join(', ')
    literals = "[#{symbols}, :x, /hi/i, (1..20), 1r, 2i, 1.25, __ENCODING__, Math::PI]"
    source = "x = 1; def f(x) = [x, #{literals}]"
    renamed = "a = 1; def f(b) = [b, #{literals}]"
    assert_rename source, renamed
    %w[:v128 /hi/i 1..20 1r 2i 1.25 Math::PI].zip(%w[:x /hi/ 1...20 2r 3i 1.5 Math::E]).each do |old, new_text|
      assert_different source, renamed.sub(old, new_text)
    end
    assert_different 'x = 1; p +0.0', 'y = 1; p -0.0'
    assert_different 'x = 1; p "word"', 'y = 1; p "word".freeze'
  end

  private

  def assert_rename(left, right)
    %i[prism parsey].each do |parser|
      assert_equal capture(left, parser), capture(right, parser), left
      refute_equal capture(left, parser, strict: true), capture(right, parser, strict: true), left
    end
  end

  def assert_different(left, right)
    %i[prism parsey].each do |parser|
      refute_equal capture(left, parser), capture(right, parser), left
    end
  end

  def capture(source, parser, strict: false)
    Queneau::Bytecode.capture(source, 'demo.rb', parser: parser, compare_local_variable_names: strict)
  end
end
