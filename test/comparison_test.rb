# frozen_string_literal: true

require_relative 'test_helper'

class ComparisonTest < RepoTest
  RETURN = "def answer\n  return 42\nend\n"
  LINES = "p 1\n\n\np __LINE__\n"
  TERNARY = "def f(a)\n  b = (a ?\n       1\n     : 2)\n  return b\nend\n"
  COPS = %w[--only Style/RedundantReturn,Layout/EmptyLines].freeze

  def test_help_separates_required_checks_from_ignored_checks
    out = StringIO.new
    assert_equal 0, Queneau::CLI.run(%w[--help], out: out)
    assert_includes out.string, '--sources=LIST'
    assert_includes out.string, '--compare=CHECKS'
    assert_includes out.string, '--parsers=LIST'
    assert_includes out.string, 'ast,iseq'
    assert_includes out.string, 'prism, parse.y (default: prism)'
    refute_includes out.string, 'iseq:'
    assert_includes out.string, 'warnings, node-ids, trace-events, comment-whitespace'
    assert_includes out.string, 'empty-comments, line-numbers, local-variable-names'
    assert_includes out.string, '__LINE__'
    assert_includes out.string, '--ignore=CHECKS'
    refute_includes out.string, '--no-compare'
    assert_includes out.string, 'vcall'
    refute_match(/--(?:iseq|node-ids|warnings|ast|no-ast|trace-events|comment-whitespace)/, out.string)
  end

  def test_ignore_vcall_is_explicit_and_applies_to_parallel_selection_and_reverification
    project({ 'a.rb' => "self.price\n", 'b.rb' => "price()\n" }) do
      args = %w[--only Style/RedundantSelf,Style/MethodCallWithoutArgsParentheses]
      assert_empty cli(*args, '--diff')
      refute_empty cli(*args, '--ignore=vcall', '--sources=iseq,ast', '--diff')
      relaxed = cli('-j1', *args, '--ignore=vcall', '--head')
      assert_equal %w[ast iseq], relaxed.first[:sources]
      assert_equal false, relaxed.first[:compare_vcall]
      assert_equal relaxed, cli(*args, '--ignore=vcall', '--head', '-j2')
      changes = cli(*args, '--sources=iseq', '--parsers=parse.y', '--compare=warnings', '--ignore=vcall',
                    '--commit=all', '-j2')
      assert_equal 1, changes.last[:commits]
      assert_equal relaxed.last[:tree], changes.last[:tree]
      assert_equal "price\n", File.read('a.rb')
      assert_equal "price\n", File.read('b.rb')
      assert_includes git('log', '-1', '--format=%B'), 'VCALL-Comparison: disabled'
      assert_includes cli('--verify', 'HEAD', exit_code: 2), 'ISeq'
      verified = cli('--verify', 'HEAD', '--sources=iseq', '--ignore=vcall', '-j2').first
      assert_equal %w[a.rb b.rb], verified[:paths]
      assert_equal false, verified[:compare_vcall]
    end
  end

  def test_invalid_ignore_checks_do_not_weaken_the_defaults_or_write_files
    project({ 'a.rb' => "self.price\n" }) do
      assert_includes cli('--ignore', exit_code: 2), '--ignore'
      ['', 'v', 'vcall,', 'vcall,unknown', 'warnings', 'iseq'].each do |name|
        assert_includes cli("--ignore=#{name}", exit_code: 2), '--ignore'
      end
      assert_includes cli('--no-compare=vcall', exit_code: 2), '--no-compare'
      assert_includes cli('--compare=no-vcall', exit_code: 2), '--compare'
      assert_equal "self.price\n", File.read('a.rb')
    end
  end

  def test_compare_and_ignore_are_independent_in_either_order
    project({ 'a.rb' => "self.price\n" }) do
      args = %w[--only Style/RedundantSelf --preview]
      assert_equal true, cli(*args).first[:compare_vcall]
      checks = %w[--sources=iseq --parsers=prism --compare=warnings --ignore=vcall]
      rows = cli(*args, *checks)
      assert_equal rows, cli(*args, *checks.reverse)
      assert_equal rows, cli(*args, *checks.take(3), '--ignore', 'vcall')
      assert_equal rows, cli(*args, *checks, '--ignore=vcall,vcall')
      assert_equal %w[prism], rows.first[:parsers]
      assert_equal true, rows.first[:compare_warnings]
      assert_equal false, rows.first[:compare_vcall]
      assert_equal 1, rows.last[:changed]
    end
  end

  def test_lists_keep_the_first_occurrence_and_combine_with_legacy_flags
    project({ 'a.rb' => RETURN }) do
      args = [*COPS, '--preview']
      expected = cli(*args, '--sources=iseq,ast', '--parsers=parse.y,prism', '--compare=warnings')
      assert_equal expected, cli(*args, '--sources=iseq', '--parsers=parsey', '--sources=ast, iseq',
                                 '--warnings', '--parsers=prism,parse.y')
      assert_equal expected, cli(*args, '--iseq=parsey', '--ast', '--warnings', '--parsers=prism')
      assert_equal cli(*args, '--sources=iseq', '--compare=warnings'), cli(*args, '--no-ast', '--warnings')
      assert_equal cli(*args, '--sources=iseq'), cli(*args, '--ast', '--no-ast')
      assert_equal %w[iseq], cli(*args, '--compare=warnings,node-ids').first[:sources]
    end
  end

  def test_malformed_lists_and_misplaced_checks_do_not_write
    project({ 'a.rb' => RETURN }) do
      ['', ',ast', 'ast,', 'ast,,iseq', 'iseq:p', 'ast,unknown', 'warnings', 'vcall'].each do |list|
        assert_includes cli(*COPS, "--sources=#{list}", exit_code: 2), '--sources'
      end
      ['', ',warnings', 'warnings,', 'warnings,,line-numbers', 'warnings,unknown'].each do |list|
        assert_includes cli(*COPS, "--compare=#{list}", exit_code: 2), '--compare'
      end
      %w[iseq iseq:prism iseq:parsey ast].each do |source|
        assert_includes cli(*COPS, "--compare=#{source},warnings", exit_code: 2), '--sources'
      end
      assert_includes cli(*COPS, '--sources', exit_code: 2), '--sources'
      assert_equal RETURN, File.read('a.rb')
    end
  end

  def test_parsers_and_sources_are_separate_lists
    project({ 'a.rb' => RETURN }) do
      ['', 'prism,', 'p', 'iseq', 'parse.y,,prism', 'ast', 'unknown'].each do |name|
        assert_includes cli(*COPS, "--parsers=#{name}", exit_code: 2), '--parsers'
      end
      %w[iseq:prism iseq:parsey parse.y].each do |name|
        assert_includes cli(*COPS, "--sources=#{name}", exit_code: 2), '--parsers'
      end
      assert_includes cli(*COPS, '--parsers', exit_code: 2), '--parsers'
      assert_equal RETURN, File.read('a.rb')
    end
  end

  def test_default_is_prism_for_selection_commit_and_verify
    project({ 'a.rb' => RETURN, 'b.rb' => LINES }) do
      rows = cli(*COPS, '--preview')
      assert_equal rows, cli(*COPS, '--preview', '--sources=ast,iseq', '--parsers=prism')
      assert_equal %w[prism], rows.first[:parsers]
      assert_equal %w[ast iseq], rows.first[:sources]
      assert_equal 1, cli(*COPS, '--commit=all', '-j2').last[:commits]
      assert_equal RETURN, File.read('a.rb')
      assert_includes git('log', '-1', '--format=%B').lines.map(&:chomp), 'Comparison-Parsers: prism'
      check = cli('--verify=all').first
      assert_equal %w[prism], check[:parsers]
      assert_equal({ 'b.rb': 'prism_ast' }, check[:matched_by])
    end
  end

  def test_default_holds_a_heredoc_edit_that_changes_the_prism_literal_instruction
    source = "def run\n  <<-`TEXT`\nhello\nworld\nTEXT\nend\n"
    project({ 'a.rb' => source }) do
      args = %w[--only Layout/HeredocIndentation]
      assert_equal 0, cli(*args).last[:changed]
      assert_equal source, File.read('a.rb')
      assert_equal 1, cli(*args, '--parsers=prism,parse.y').last[:changed]
      assert_includes File.read('a.rb'), '<<~`TEXT`'
    end
  end

  def test_first_match_in_serial_and_parallel
    project({ 'a.rb' => RETURN, 'b.rb' => LINES }) do
      {
        [] => [nil, 'prism_ast'],
        %w[--parsers=prism,parse.y] => %w[parsey_iseq prism_ast],
        %w[--compare=warnings] => [nil, 'prism_ast'],
        %w[--sources=iseq] => [nil, 'prism_iseq'],
        %w[--sources=iseq --parsers=parse.y] => %w[parsey_iseq parsey_iseq],
        %w[--sources=iseq --parsers=prism] => [nil, 'prism_iseq'],
        %w[--sources=ast] => [nil, 'prism_ast'],
        %w[--sources=ast,iseq] => [nil, 'prism_ast'],
        %w[--sources=iseq,ast] => [nil, 'prism_iseq'],
        %w[--parsers=parse.y,prism] => %w[parsey_iseq parsey_ast],
        %w[--sources=iseq,ast --parsers=parse.y,prism] => %w[parsey_iseq parsey_iseq],
        %w[--sources=ast,iseq --parsers=prism] => [nil, 'prism_ast'],
        %w[--sources=ast --parsers=parse.y] => [nil, 'parsey_ast'],
        %w[--compare=node-ids] => [nil, 'prism_iseq'],
        %w[--compare=line-numbers] => [nil, nil],
        %w[--compare=line-numbers --parsers=prism,parse.y] => ['parsey_iseq', nil],
        %w[--sources=ast --compare=line-numbers] => [nil, nil]
      }.each do |flags, expected|
        rows = cli('-j1', '--preview', *COPS, *flags)
        assert_equal rows, cli('-j2', '--preview', *COPS, *flags)
        decisions = rows.select { |row| row[:event] == 'decision' && row[:pass] == 1 }
        assert_equal expected, decisions.sort_by { |row| row[:path] }.map { |row| row[:matched_by] }, flags.inspect
        assert_equal expected.compact.size, rows.last[:changed]
      end
    end
  end

  def test_warning_check_is_opt_in_for_selection_commits_and_reverification
    source = "def answer\n  42\n  end\n"
    project({ 'a.rb' => source, 'b.rb' => source }) do
      args = %w[--only Layout/DefEndAlignment]
      strict = cli('-j1', *args, '--compare=warnings', '--head')
      assert_equal strict, cli(*args, '--head', '--compare=warnings', '-j2')
      assert_equal true, strict.first[:compare_warnings]
      assert_equal 0, strict.last[:steps]
      reasons = strict.filter_map { |row| row[:reason] }
      assert_equal %w[warnings warnings], reasons

      rows = cli(*args, '--commit=all', '-j2')
      assert_equal false, rows.first[:compare_warnings]
      assert_equal 1, rows.last[:commits]
      assert_includes git('log', '-1', '--format=%B'), 'Warning-Comparison: disabled'
      assert_equal %w[a.rb b.rb], cli('--verify', 'HEAD').first[:paths]
      assert_includes cli('-j2', '--compare=warnings', '--verify', 'HEAD', exit_code: 2), 'a.rb: warnings'
    end
  end

  def test_trace_events_are_opt_in_for_parallel_selection_commits_and_reverification
    source = "if active?\n  run\nend\n"
    project({ 'a.rb' => source, 'b.rb' => source }) do
      args = %w[--only Style/IfUnlessModifier]
      strict = cli('-j1', *args, '--compare=trace-events', '--head')
      assert_equal strict, cli(*args, '--head', '--compare=trace-events', '-j2')
      assert_equal true, strict.first[:compare_trace_events]
      assert_equal %w[iseq], strict.first[:sources]
      reasons = strict.filter_map { |row| row[:reason] }
      assert_equal %w[ISeq ISeq], reasons
      assert_equal 0, strict.last[:steps]

      rows = cli(*args, '--commit=all', '-j2')
      assert_equal false, rows.first[:compare_trace_events]
      assert_equal 1, rows.last[:commits]
      assert_equal "run if active?\n", File.read('a.rb')
      assert_includes git('log', '-1', '--format=%B'), 'Trace-Event-Comparison: disabled'
      assert_equal %w[a.rb b.rb], cli('--sources=iseq', '--verify', 'HEAD').first[:paths]
      assert_includes cli('-j2', '--compare=trace-events', '--verify', 'HEAD', exit_code: 2), 'a.rb: ISeq'
    end
  end

  def test_comment_whitespace_is_opt_in_for_parallel_selection_and_verification
    project({ 'a.rb' => "#hello\np 1\n", 'b.rb' => "p 2 # note  \n" }) do
      args = %w[--only Layout/LeadingCommentSpace,Layout/TrailingWhitespace]
      strict = cli('-j1', *args, '--head', '--compare=comment-whitespace')
      assert_equal strict, cli(*args, '--head', '--compare=comment-whitespace', '-j2')
      assert_equal %w[ast iseq], strict.first[:sources]
      assert_equal true, strict.first[:compare_comment_whitespace]
      assert_equal 0, strict.last[:steps]
      reasons = strict.filter_map { |row| row[:reason] }
      assert_equal %w[comments comments], reasons

      rows = cli(*args, '--commit=all', '-j2')
      assert_equal false, rows.first[:compare_comment_whitespace]
      assert_equal 1, rows.last[:commits]
      assert_equal "# hello\np 1\n", File.read('a.rb')
      assert_equal "p 2 # note\n", File.read('b.rb')
      assert_includes git('log', '-1', '--format=%B'), 'Comment-Whitespace: trimmed'
      assert_equal %w[a.rb b.rb], cli('--verify', 'HEAD').first[:paths]
      error = cli('-j2', '--verify', 'HEAD', '--sources=ast', '--compare=warnings,comment-whitespace', exit_code: 2)
      assert_includes error, 'a.rb: comments'
    end
  end

  def test_empty_comments_and_line_numbers_are_independent_in_parallel_and_in_git
    project({ 'a.rb' => "#\nclass A\nend\n", 'b.rb' => LINES }) do
      args = %w[--only Layout/EmptyComment,Layout/EmptyLines]
      both = cli('-j1', *args, '--head', '--compare=empty-comments,line-numbers')
      assert_equal both, cli(*args, '--head', '-j2', '--compare=line-numbers', '--compare=empty-comments')
      assert_equal true, both.first[:compare_line_numbers]
      assert_equal true, both.first[:compare_empty_comments]
      assert_equal(%w[comments line-numbers], both.filter_map { |r| r[:reason] })
      assert_equal 0, both.last[:steps]

      rows = cli(*args, '--commit=cop', '-j2')
      assert_equal false, rows.first[:compare_empty_comments]
      assert_equal false, rows.first[:compare_line_numbers]
      assert_equal 2, rows.last[:commits]
      assert_equal "class A\nend\n", File.read('a.rb')
      assert_equal 2, cli('--verify', 'HEAD~2', '-j2').size
      assert_includes cli('--verify', 'HEAD~2', '--compare=empty-comments', exit_code: 2), 'a.rb: comments'
      assert_includes cli('--verify=all', 'HEAD~2', '--compare=line-numbers', exit_code: 2), 'b.rb: line-numbers'
      assert_includes git('log', '-1', '--format=%B'), 'Line-Number-Comparison: disabled'
      assert_includes git('log', '-1', '--format=%B'), 'Empty-Comment-Comparison: disabled'
    end
  end

  def test_reverify_each_file_of_a_combined_commit_with_the_requested_rules
    project({ 'a.rb' => RETURN, 'b.rb' => LINES }) do
      both = '--parsers=prism,parse.y'
      rows = cli('--commit=all', '-j2', both, *COPS)
      assert_equal 1, rows.last[:commits]
      assert_equal RETURN.sub('return ', ''), File.read('a.rb')
      assert_equal "p 1\n\np __LINE__\n", File.read('b.rb')
      checked = cli('-j2', '--verify', both, 'HEAD').first
      assert_equal({ 'a.rb': 'parsey_iseq', 'b.rb': 'prism_ast' }, checked[:matched_by])
      assert_includes cli('--verify', 'HEAD', exit_code: 2), 'a.rb: ISeq'
      error = cli(both, '--sources=iseq', '--compare=line-numbers', '--verify', 'HEAD', exit_code: 2)
      assert_includes error, 'b.rb: line-numbers'
      assert_includes cli('--sources=ast', '--verify', 'HEAD', exit_code: 2), 'a.rb: AST'
      assert_includes cli('--sources=iseq', '--parsers=prism', '--verify', 'HEAD', exit_code: 2), 'a.rb: ISeq'
    end
  end

  def test_commit_and_verification_report_the_first_matching_pair
    project({ 'a.rb' => RETURN, 'b.rb' => LINES }) do
      flags = %w[--sources=ast,iseq --parsers=parse.y,prism]
      rows = cli(*COPS, *flags, '--commit=all', '-j2')
      assert_equal %w[parse.y prism], rows.first[:parsers]
      log = git('log', '-1', '--format=%B')
      assert_includes log, 'Comparison-Sources: ast,iseq'
      assert_includes log, 'Comparison-Parsers: parse.y,prism'
      assert_equal({ 'a.rb': 'parsey_iseq', 'b.rb': 'parsey_ast' }, cli('--verify=all', *flags).first[:matched_by])
      other = cli('--sources=iseq,ast', '--parsers=prism,parse.y', '--verify=all', '-j2').first
      assert_equal({ 'a.rb': 'parsey_iseq', 'b.rb': 'prism_iseq' }, other[:matched_by])
      assert_includes cli('--verify', '--parsers=prism', exit_code: 2), 'a.rb: ISeq'
    end
  end

  def test_bytecode_checks_cannot_be_bypassed_with_an_ast_match
    project({ 'a.rb' => LINES }) do
      %w[node-ids trace-events].each do |check|
        error = cli(*COPS, '--sources=ast', "--compare=#{check}", exit_code: 2)
        assert_includes error, 'iseq'
        assert_equal LINES, File.read('a.rb')
        rows = cli(*COPS, '--sources=ast,iseq', "--compare=#{check}", '--preview')
        assert_equal %w[iseq], rows.first[:sources]
        assert_equal 'prism_iseq', rows.find { |row| row[:event] == 'decision' }[:matched_by]
      end
    end
  end

  def test_explicit_parser_applies_to_stdin_and_commits
    project({ 'a.rb' => RETURN }) do
      %w[parsey prism].each do |name|
        out = StringIO.new
        status = Queneau::CLI.run([*COPS, '--sources=iseq', "--parsers=#{name}", '--stdin', 'a.rb'],
                                  out: out, err: StringIO.new, input: StringIO.new(RETURN))
        assert_equal 0, status
        assert_equal name == 'parsey' ? RETURN.sub('return ', '') : RETURN, out.string
      end
      assert_equal 0, cli(*COPS, '--commit', '--sources=iseq', '--parsers=prism').last[:commits]
      assert_equal 1, cli(*COPS, '--commit', '--sources=iseq', '--parsers=parse.y').last[:commits]
      assert_includes git('log', '-1', '--format=%B'), 'Comparison-Parsers: parse.y'
      assert_equal %w[parse.y], cli('--verify', 'HEAD', '--parsers=parse.y').first[:parsers]
      assert_includes cli('--sources=iseq', '--verify', 'HEAD', exit_code: 2), 'a.rb: ISeq'
    end
  end

  def test_combined_requirements_accept_matching_edits
    project({ 'f.rb' => "p \"ok\"\n" }) do
      args = %w[--sources=ast,iseq --parsers=parse.y --compare=node-ids,warnings,trace-events]
      rows = cli('--only', 'Style/StringLiterals', *args, '--commit')
      assert_equal "p 'ok'\n", File.read('f.rb')
      assert_equal 'parsey_iseq', rows.find { |row| row[:event] == 'decision' }[:matched_by]
      assert_includes git('log', '-1', '--format=%B'), 'Warning-Comparison: enabled'
      assert_includes git('log', '-1', '--format=%B'), 'Trace-Event-Comparison: enabled'
      assert_equal true, cli(*args, '--verify', 'HEAD').first[:compare_trace_events]
      assert_equal true, cli(*args, '--verify', 'HEAD').first[:compare_warnings]
      assert_equal false, cli('--verify', 'HEAD').first[:compare_warnings]
    end
  end

  def test_successive_cops_can_match_by_different_parsers_when_either_is_allowed
    project({ 'f.rb' => TERNARY }) do
      args = %w[--only Style/MultilineTernaryOperator,Style/RedundantReturn --compare=trace-events]
      prism = cli(*args, '--sources=iseq', '--parsers=prism', '--diff')
      parsey = cli(*args, '--sources=iseq', '--parsers=parse.y', '--diff')
      assert_includes prism, '+  b = (if a'
      refute_includes prism, '-  return b'
      assert_includes parsey, '-  return b'
      refute_includes parsey, '+  b = (if a'
      assert_equal prism, cli(*args, '--diff')
      args << '--parsers=prism,parse.y'
      both = cli(*args, '--diff')
      assert_includes both, '+  b = (if a'
      assert_includes both, '-  return b'
      assert_equal both, cli(*args, '--sources=iseq', '--diff')
      grouped = cli(*args, '--commit', '--branch', 'grouped')
      assert_equal 2, grouped.last[:commits]
      assert_equal(%w[prism_iseq parsey_iseq], grouped.filter_map { |row| row[:matched_by] })
      checks = %w[--parsers=prism,parse.y --compare=trace-events]
      assert_equal 2, cli(*checks, '--verify=cop', 'main..grouped').size
      error = cli(*checks, '--verify=all', 'main..grouped', exit_code: 2)
      assert_includes error, 'f.rb: ISeq'
      failure = cli(*args, '--commit=all', '--branch', 'single', exit_code: 2)
      assert_includes failure, 'f.rb: ISeq'
      assert_empty git('branch', '--list', 'single')
      assert_equal TERNARY, File.read('f.rb')
    end
  end

  def test_invalid_or_conflicting_parser_names_cannot_modify_files
    project({ 'f.rb' => RETURN }) do
      [%w[--iseq=], %w[--iseq=p], %w[--iseq=other], %w[--iseq=prism --iseq=parsey]].each do |args|
        assert_match(/iseq/i, cli(*args, exit_code: 2))
        assert_equal RETURN, File.read('f.rb')
      end
    end
  end
end
