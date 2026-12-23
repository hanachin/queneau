# frozen_string_literal: true

require_relative 'test_helper'

class RescueVariableNamesTest < RepoTest
  COP = 'Naming/RescuedExceptionsVariableName'
  ORIGINAL = <<~RUBY
    def f
      begin
        work
      rescue => err
        log(err.message)
      end
      err
    end
  RUBY
  RENAMED = ORIGINAL.gsub('err', 'e').freeze

  def test_rename_includes_reads_after_the_rescue
    %w[prism parse.y].each do |parser|
      result = compare(ORIGINAL, RENAMED, parsers: [parser], compare_node_ids: true, compare_trace_events: true)
      assert_equal "#{parser.delete('.')}_iseq", result.matched_by
      assert_nil result.reason
    end
    assert_equal 'local-variable-names', compare(ORIGINAL, RENAMED, compare_local_variable_names: true).reason
    assert_equal 'AST', compare(ORIGINAL, RENAMED, sources: %w[ast], parsers: %w[prism]).reason
    assert_equal 'ISeq', compare(ORIGINAL, ORIGINAL.sub('=> err', '=> e')).reason
  end

  def test_rejects_collisions_and_changes_to_which_variable_is_read
    [
      ORIGINAL.sub('def f', 'def f(e)'),
      'def f; e = :outer; [1].each do; work; rescue => err; log(err); end; e; end',
      'def f; work; rescue => err; e; end'
    ].each do |source|
      assert_equal 'ISeq', compare(source, source.gsub('err', 'e'), compare_vcall: false).reason, source
    end
    source = 'def f; work; rescue => err; [1].map { |err| err }; end'
    assert_equal 'ISeq', compare(source, 'def f; work; rescue => e; [1].map { |err| e }; end').reason
  end

  def test_only_local_targets_and_the_original_references_can_change
    source = 'def f; work; rescue => err; {err:}; end'
    assert_nil compare(source, 'def f; work; rescue => e; {err: e}; end').reason
    assert_equal 'ISeq', compare(source, 'def f; work; rescue => e; {e:}; end').reason
    assert_equal 'ISeq', compare(ORIGINAL, RENAMED.sub('e.message', 'e.cause')).reason
    assert_equal 'ISeq', compare(ORIGINAL, RENAMED.sub('log(', 'warn(')).reason
    assert_equal 'ISeq', compare(ORIGINAL.gsub('err', '@err'), RENAMED).reason
    assert_nil compare('err = work', 'e = work').reason
    assert_equal 'ISeq', compare('p $0', 'p $PROGRAM_NAME').reason
    assert_equal 'ISeq', compare('p $!', 'p $ERROR_INFO').reason
  end

  def test_strict_mode_includes_optimized_out_locals_and_observable_rescue_names
    [
      'def f; work; rescue => err; p binding.local_variable_defined?(:err); end',
      'if false; def f; work; rescue => err; nil; end; end',
      'if false; def f; err = 1; end; end'
    ].each do |source|
      after = source.sub('err', 'e')
      assert_nil compare(source, after).reason
      assert_equal 'local-variable-names', compare(source, after, compare_local_variable_names: true).reason
    end
  end

  def test_partial_batch_leaves_a_colliding_rename_alone
    unsafe = ORIGINAL.sub('def f', 'def other(e)')
    project({ 'f.rb' => ORIGINAL + unsafe }) do
      rows = cli('--only', COP, '-j2')
      assert_equal 'partial', rows.find { |row| row[:event] == 'decision' }[:status]
      assert_equal RENAMED + unsafe, File.read('f.rb')
    end
  end

  def test_custom_name_combines_with_argument_renames_and_formatting_in_git
    config = "#{CONFIG}#{COP}:\n  PreferredName: exception\n"
    source = ORIGINAL.sub('def f', 'def f(引数)').sub('work', '1+2')
    other = 'def g; work; rescue => _failure; nil; end'
    args = ['--only', "#{COP},Lint/UnusedMethodArgument,Layout/SpaceAroundOperators"]
    project({ 'a.rb' => source, 'b.rb' => other }, config: config) do
      assert_empty cli('--only', COP, '--diff', '--compare=local-variable-names')
      assert_equal cli('-j1', *args, '--head'), cli(*args, '--head', '-j2')
      assert_equal 3, cli(*args, '--commit=cop', '--branch', 'split', '-j2').last[:commits]
      assert_equal 1, cli(*args, '--commit=all', '--branch', 'combined').last[:commits]
      assert_empty git('diff', 'split..combined')
      expected = source.gsub('err', 'exception').sub('引数', '_引数').sub('1+2', '1 + 2')
      assert_equal expected.chomp, git('show', 'combined:a.rb')
      assert_equal other.sub('_failure', '_exception'), git('show', 'combined:b.rb')

      File.write('.rubocop.yml', "require: ./missing-plugin\n")
      assert_equal 3, cli('--verify=cop', 'main..split', '-j2').size
      %w[split combined].each do |branch|
        assert_equal %w[a.rb b.rb], cli('--verify=all', "main..#{branch}", '-j2').first[:paths]
        error = cli('--verify=all', "main..#{branch}", '--compare=local-variable-names', exit_code: 2)
        assert_includes error, 'local-variable-names'
      end
    end
  end

  private

  def compare(before, after, **)
    Queneau::Verifier.new(before, 'f.rb', **).compare(after)
  end
end
