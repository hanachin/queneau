# frozen_string_literal: true

require_relative 'test_helper'

class FlowTest < RepoTest
  BEFORE = "def f\n  return 42\nend\n"
  AFTER = BEFORE.sub('return ', '').freeze
  COP = %w[--only Style/RedundantReturn].freeze
  SOURCES = '--sources=ast,iseq,flow'

  def test_strong_flow_is_opt_in_and_uses_the_selected_parser
    assert_equal 'ISeq', Queneau::Verifier.new(BEFORE, 'a.rb').difference(AFTER)
    assert_equal 'prism_flow', flow(BEFORE, AFTER).matched_by
    assert_equal 'parsey_flow', flow(BEFORE, AFTER, parsers: %w[parse.y prism]).matched_by
    assert_equal 'prism_flow', flow(AFTER, BEFORE).matched_by
    assert_equal 'flow', flow(BEFORE, AFTER.sub('42', '43')).reason
    assert_equal %i[parsey prism], Queneau::Verifier.compilers(sources: %w[flow], parsers: %w[parse.y prism])
  end

  def test_flow_checks_both_branches_and_preserves_jumps
    left = 'def f(x); if x; k; else; k; end; end'
    right = 'def f(x); if x; else; end; k; end'
    assert_equal 'prism_flow', flow(left, right).matched_by
    assert_equal 'flow', flow(left, right.sub('else;', 'else; k;')).reason
    assert_equal 'flow', flow('while [1]; top; end', 'while true; top; end').reason
    assert_equal 'prism_flow', flow('begin; top; end while [1]', 'begin; top; end while true').matched_by
    assert_equal 'flow', flow('while ok; f; end', 'until ok; f; end').reason
  end

  def test_nil_branch_and_literal_copies_in_changed_methods
    ['def f(x); return x&.to_s; end', 'def f; return {a: 1, b: 2}; end', 'def f; return [1, 2]; end'].each do |source|
      assert_equal 'prism_flow', flow(source, source.sub('return ', '')).matched_by
    end
    assert_equal 'flow', flow('def f(x); return x&.to_s; end', 'def f(x); x && x.to_s; end').reason
  end

  def test_flow_checks_the_same_metadata_and_compilation_options
    assert_equal 'comments', flow(BEFORE, "#{AFTER}# new\n").reason
    assert_equal 'syntax error', flow(BEFORE, "#{AFTER}(").reason
    assert_equal 'flow', flow('def f; return 0.0; end', 'def f; -0.0; end').reason
    assert_equal 'flow', flow('def f; return price(); end', 'def f; price; end').reason
    assert_equal 'prism_flow', flow('def f; return price(); end', 'def f; price; end', compare_vcall: false).matched_by
    left = 'def f(x); return x; end'
    right = 'def f(y); y; end'
    assert_equal 'prism_flow', flow(left, right).matched_by
    assert_equal 'local-variable-names', flow(left, right, compare_local_variable_names: true).reason
    %w[node-ids trace-events].each do |check|
      assert_includes cli('--sources=flow', "--compare=#{check}", exit_code: 2), 'require iseq'
      policy = Queneau::Verifier.policy(sources: %w[flow iseq], "compare_#{check.tr('-', '_')}": true)
      assert_equal %w[iseq], policy[:sources]
    end
  end

  def test_shifted_lines_need_both_comparisons_with_the_same_source
    left = "p __LINE__\n#{BEFORE}"
    right = "\np __LINE__\n#{AFTER}"
    assert_equal 'prism_flow', flow(left, right).matched_by
    assert_equal 'line-numbers', flow(left, right, compare_line_numbers: true).reason
    assert_equal 'flow', flow("p __LINE__, 1\n#{BEFORE}", "\np 1, __LINE__\n#{AFTER}").reason
    assert_equal 'flow', flow("p __LINE__, 2\n#{BEFORE}", "\np 1, __LINE__\n#{AFTER}").reason
  end

  def test_flow_refuses_unsupported_changes_in_any_record
    ['def f(a = x); return a; end', 'def f; return x; rescue; nil; end'].each do |source|
      assert_equal 'flow', flow("#{BEFORE}#{source}", "#{AFTER}#{source.sub('return ', '')}").reason
    end
    left = <<~'RUBY'
      def f(a); if a; s = "a"; /#{s}/o; else; s = "b"; /#{s}/o; end; end
    RUBY
    right = <<~'RUBY'
      def f(a); if a; s = "a"; else; s = "b"; end; /#{s}/o; end
    RUBY
    assert_equal 'flow', flow(left, right).reason
  end

  def test_preview_and_reverification_across_ractors_and_commit_modes
    project({ 'a.rb' => BEFORE, 'b.rb' => BEFORE }) do
      assert_empty cli(*COP, '--diff')
      rows = cli(*COP, SOURCES, '--preview', '-j1')
      assert_equal rows, cli(*COP, SOURCES, '--preview', '-j2')
      assert_equal(%w[prism_flow prism_flow], rows.filter_map { |row| row[:matched_by] })
      parsey = cli(*COP, '--sources=flow', '--parsers=parse.y', '--preview', '-j2')
      assert_equal(%w[parsey_flow parsey_flow], parsey.filter_map { |row| row[:matched_by] })
      assert_equal 0, cli(*COP, SOURCES, '--compare=node-ids', '--preview').last[:changed]
      %w[cop all].each do |mode|
        changes = cli(*COP, SOURCES, '-j2', "--commit=#{mode}", '--branch', mode)
        assert_equal 1, changes.last[:commits]
        assert_equal AFTER.chomp, git('show', "#{mode}:a.rb")
        assert_includes git('log', '-1', '--format=%B', mode), 'Comparison-Sources: ast,iseq,flow'
        verified = cli(SOURCES, '-j2', "--verify=#{mode}", "main..#{mode}")
        assert_equal %w[prism_flow prism_flow], verified.first[:matched_by].values
        assert_includes cli('--verify', "main..#{mode}", exit_code: 2), 'verification failed'
      end
    end
  end

  private

  def flow(before, after, **)
    Queneau::Verifier.new(before, 'example.rb', sources: %w[flow], **).compare(after)
  end
end
