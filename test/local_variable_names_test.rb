# frozen_string_literal: true

require_relative 'test_helper'

class LocalVariableNamesTest < RepoTest
  COPS = %w[--only Lint/UnusedMethodArgument,Lint/UnusedBlockArgument].freeze
  ORIGINAL = <<~RUBY
    # 引数
    def f(引数, y = 1, *args, **options)
      [1].each { |v| 42 }
    rescue
      ->(u) { 1 }
    end
  RUBY
  RENAMED = <<~RUBY
    # 引数
    def f(_引数, _y = 1, *_args, **_options)
      [1].each { |_v| 42 }
    rescue
      ->(_u) { 1 }
    end
  RUBY

  def test_rename_preserves_instructions_for_both_compilers
    %w[prism parse.y].each do |parser|
      result = compare(ORIGINAL, RENAMED, parsers: [parser], compare_node_ids: true, compare_trace_events: true)
      assert_nil result.reason
      assert_equal "#{parser.delete('.')}_iseq", result.matched_by
    end
    assert_equal 'AST', compare(ORIGINAL, RENAMED, sources: %w[ast], parsers: %w[prism]).reason
    assert_equal 'local-variable-names', compare(ORIGINAL, RENAMED, compare_local_variable_names: true).reason
  end

  def test_local_slots_are_compared_independently_of_cop_or_usage
    {
      'def f(x) = x' => 'def f(_x) = _x',
      'def f(x) = binding' => 'def f(_x) = binding',
      'def f(x) = 1' => 'def f(y) = 1',
      'def f(_x) = 1' => 'def f(__x) = 1',
      'def f(&x) = 1' => 'def f(&_x) = 1',
      'def f(x) = 1 # rubocop:disable Lint/UnusedMethodArgument' =>
        'def f(_x) = 1 # rubocop:disable Lint/UnusedMethodArgument',
      'x = 1' => '_x = 1'
    }.each do |before, after|
      assert_nil compare(before, after).reason, before
      assert_equal 'local-variable-names', compare(before, after, compare_local_variable_names: true).reason
      assert_equal 'AST', compare(before, after, sources: %w[ast], parsers: %w[prism]).reason
    end
  end

  def test_a_new_name_must_not_capture_an_existing_reference
    [
      'def f(x) = _x',
      'def f(x, _x) = _x',
      'def f(x, y = _x) = y',
      'def f(x) = -> { _x }',
      'def f; _x = 1; [42].map { |x| _x }; end'
    ].each do |source|
      candidate = source.sub(/\bx\b/, '_x')
      assert_equal 'ISeq', compare(source, candidate, compare_vcall: false).reason, source
    end
  end

  def test_dynamic_name_lookup_is_observable_and_can_be_held_back
    ["eval('x')", 'local_variables', 'method(:f).parameters'].each do |body|
      source = "def f(x) = #{body}"
      renamed = source.sub('(x)', '(_x)')
      assert_nil compare(source, renamed).reason
      assert_equal 'local-variable-names', compare(source, renamed, compare_local_variable_names: true).reason
    end
  end

  def test_name_check_includes_declarations_eliminated_by_the_compiler
    original = 'if false; def f(x) = 1; end'
    renamed = original.sub('(x)', '(_x)')
    assert_nil compare(original, renamed).reason
    assert_equal 'local-variable-names', compare(original, renamed, compare_local_variable_names: true).reason
  end

  def test_parentheses_do_not_reorder_sibling_local_tables
    source = 'a = ->(x) { x }; b = ->(y) { y }'
    grouped = 'a = (->(x) { x }); b = ->(y) { y }'
    assert_equal 'prism_iseq', compare(source, grouped, compare_local_variable_names: true).matched_by
  end

  def test_optimized_out_names_still_belong_to_their_scopes
    source = 'if false; def f(x) = 1; def g(y) = 1; end'
    [
      'if false; (def f(y) = 1); def g(x) = 1; end',
      'if false; def g(x) = 1; def f(y) = 1; end'
    ].each do |candidate|
      assert_nil compare(source, candidate).reason
      assert_equal 'local-variable-names', compare(source, candidate, compare_local_variable_names: true).reason
    end
  end

  def test_combined_changes_still_check_literals_comments_and_line_numbers
    source = "def f(x) = [__LINE__, +0.0, 'YARVInstructionSequence/SimpleDataFormat']\n"
    renamed = "\n#{source.sub('(x)', '(_x)')}"
    assert_nil compare(source, renamed).reason
    assert_equal 'line-numbers', compare(source, renamed, compare_line_numbers: true).reason
    assert_equal 'comments', compare(source, "# note\n#{renamed}").reason
    assert_equal 'ISeq', compare(source, renamed.sub('+0.0', '-0.0')).reason
    assert_equal 'ISeq', compare(source, renamed.sub('__LINE__', '2')).reason
  end

  def test_stdin_accepts_only_the_non_capturing_edit_in_a_batch
    project({}) do
      input = "def first(x) = 1\ndef second(x) = _x\n"
      output = StringIO.new
      log = StringIO.new
      args = [*COPS, '--stdin', 'f.rb']
      assert_equal 0, Queneau::CLI.run(args, input: StringIO.new(input), out: output, err: log), log.string
      assert_equal input.sub('first(x)', 'first(_x)'), output.string
      assert_includes log.string, '"status":"partial"'
    end
  end

  def test_parallel_proposals_and_git_reverification_use_the_same_rule
    project({ 'a.rb' => ORIGINAL, 'b.rb' => "def g(arg) = 1\n" }) do
      assert_empty cli(*COPS, '--diff', '--sources=iseq', '--compare=local-variable-names')
      assert_empty cli(*COPS, '--diff', '--sources=ast')
      serial = cli(*COPS, '--head', '-j1')
      assert_equal serial, cli(*COPS, '--head', '-j2')
      assert_equal false, serial.first[:compare_local_variable_names]
      changes = cli(*COPS, '--commit', '--branch', 'fix', '-j2')
      assert_equal 2, changes.last[:commits]
      assert_equal RENAMED.chomp, git('show', 'fix:a.rb')
      assert_includes git('log', '-1', '--format=%B', 'fix'), 'Local-Variable-Name-Comparison: disabled'
      File.write('.rubocop.yml', "require: ./missing-plugin\n")
      assert_equal 2, cli('--verify=cop', 'main..fix', '-j2').size
      verified = cli('--verify=all', 'main..fix', '-j2').first
      assert_equal %w[a.rb b.rb], verified[:paths]
      assert_equal false, verified[:compare_local_variable_names]
      error = cli('--verify=all', 'main..fix', '--compare=local-variable-names', '-j2', exit_code: 2)
      assert_includes error, 'local-variable-names'
    end
  end

  def test_commit_all_can_combine_renaming_and_formatting
    project({ 'a.rb' => "def f(x) = 1+2\n" }) do
      args = ['--only', "#{COPS.last},Layout/SpaceAroundOperators", '--commit=all']
      strict = cli(*args, '--compare=local-variable-names', '--branch', 'strict')
      assert_equal true, strict.first[:compare_local_variable_names]
      assert_equal 'def f(x) = 1 + 2', git('show', 'strict:a.rb')
      assert_includes git('log', '-1', '--format=%B', 'strict'), 'Local-Variable-Name-Comparison: enabled'
      assert_equal 1, cli(*args).last[:commits]
      assert_equal "def f(_x) = 1 + 2\n", File.read('a.rb')
      assert_equal ['a.rb'], cli('--verify=all', '--sources=iseq', '--parsers=parse.y').first[:paths]
    end
  end

  def test_verify_is_independent_of_the_commit_message_and_rubocop_configuration
    project({ 'f.rb' => "def f(x) = binding\n" }) do
      File.write('f.rb', "def f(_x) = binding\n")
      git('commit', '-qam', 'Rename a parameter')
      File.write('.rubocop.yml', "require: ./missing-plugin\n")
      assert_equal ['f.rb'], cli('--verify', '-j2').first[:paths]
      assert_includes cli('--verify', '-j2', '--compare=local-variable-names', exit_code: 2), 'local-variable-names'
    end
  end

  def test_project_can_enable_renames_in_empty_methods
    source = "def f(x)\nend\n"
    project({ 'f.rb' => source }) do
      assert_empty cli(*COPS, '--diff')
      File.write('.rubocop.yml', "#{CONFIG}Lint/UnusedMethodArgument:\n  IgnoreEmptyMethods: false\n")
      assert_equal 1, cli(*COPS).last[:changed]
      assert_equal "def f(_x)\nend\n", File.read('f.rb')
    end
  end

  private

  def compare(before, after, **)
    Queneau::Verifier.new(before, 'f.rb', **).compare(after)
  end
end
