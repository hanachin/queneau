# frozen_string_literal: true

require_relative 'test_helper'

class CommitModeTest < RepoTest
  SOURCE = "if a and b\n  p \"hello\"\nend\n"
  COPS = %w[--only Style/AndOr,Style/StringLiterals].freeze

  def test_bare_commit_and_commit_cop_produce_the_same_history
    project({ 'a.rb' => SOURCE, 'b.rb' => SOURCE }) do
      cli('--commit', '--branch', 'implicit', *COPS)
      cli('--commit=cop', '--branch', 'explicit', *COPS)
      log = %w[log --reverse --format=%T%x20%s]
      history = git(*log, 'main..implicit')
      assert_equal 2, history.lines.size
      assert_equal history, git(*log, 'main..explicit')
    end
  end

  def test_one_commit_contains_the_same_changes_and_still_passes_verification
    project({ 'a.rb' => SOURCE, 'b.rb' => SOURCE }) do
      File.write('a.rb', 'staged')
      git('add', 'a.rb')
      staged = git('write-tree')
      File.write('a.rb', 'unstaged')
      File.write('new.rb', SOURCE)
      grouped = cli(*COPS, '--commit=cop', '--branch', 'grouped')
      single = cli(*COPS, '-j2', '--commit=all', '--branch', 'single')
      assert_equal 2, grouped.last[:commits]
      assert_equal 1, single.last[:commits]
      assert_equal 2, single.last[:steps]
      assert_equal '1', git('rev-list', '--count', 'main..single')
      assert_equal git('rev-parse', 'single'), single.last[:commit]
      assert_equal grouped.last[:tree], single.last[:tree]
      assert_equal %w[a.rb b.rb], cli('--verify=all', 'main..single', '-j2').first[:paths]
      message = git('log', '-1', '--format=%B', 'single')
      assert_includes message, 'Cops: Style/AndOr, Style/StringLiterals'
      assert_includes message, 'Verified-Files: 2'
      assert_equal 'unstaged', File.read('a.rb')
      assert_equal staged, git('write-tree')
      assert_equal 'main', git('branch', '--show-current')
    end
  end

  def test_single_commit_skips_empty_results
    project({ 'a.rb' => 'p 1' }) do
      rows = cli(*COPS, '--commit=all', '--branch', 'empty')
      assert_equal 0, rows.last[:commits]
      assert_nil rows.last[:branch]
      assert_empty git('branch', '--list', 'empty')
    end
  end

  def test_invalid_commit_spellings_do_not_edit_or_commit
    project({ 'a.rb' => SOURCE }) do
      base = git('rev-parse', 'HEAD')
      [%w[--comm], %w[--commit=], %w[--commit=a], %w[--commit=c], %w[--commit=unknown],
       %w[--commit all], %w[--commit-mode all], %w[--commit --commit-mode all]].each do |args|
        cli(*COPS, *args, exit_code: 2)
      end
      assert_equal base, git('rev-parse', 'HEAD')
      assert_equal SOURCE, File.read('a.rb')
      assert_empty git('status', '--porcelain')
    end
  end

  def test_incompatible_options_do_not_edit_or_commit
    project({ 'a.rb' => SOURCE }) do
      [%w[--preview --commit --branch x], %w[--diff --stdin a.rb],
       %w[--stdin a.rb --commit --branch x], %w[--verify HEAD a.rb], %w[--commit --branch x a.rb],
       %w[--commit=cop --verify HEAD], %w[--commit=all --diff], %w[--commit --head], %w[--commit --stdin a.rb],
       %w[--head a.rb], %w[--stdin a.rb b.rb]].each do |args|
        cli(*args, exit_code: 2)
      end
      assert_equal SOURCE, File.read('a.rb')
      assert_empty git('branch', '--list', 'x')
    end
  end
end
