# frozen_string_literal: true

require_relative 'test_helper'

class CommitTargetTest < RepoTest
  SOURCE = "if a and b\n  p \"hello\"\nend\n"
  FIXED = "if a && b\n  p 'hello'\nend\n"
  COPS = %w[--only Style/AndOr,Style/StringLiterals].freeze

  def test_commit_alone_advances_the_current_branch_and_updates_the_checkout
    project({ 'a.rb' => SOURCE, 'b.rb' => SOURCE }) do
      git('switch', '-qc', 'feature/example')
      base = git('rev-parse', 'HEAD')
      result = cli('-j2', '--commit', *COPS)
      assert_equal 'feature/example', result.last[:branch]
      assert_equal 2, result.last[:commits]
      assert_equal 'feature/example', git('branch', '--show-current')
      assert_equal base, git('rev-parse', 'main')
      assert_equal base, git('rev-parse', 'HEAD~2')
      assert_equal result.last[:tree], git('write-tree')
      assert_equal result.last[:tree], git('rev-parse', 'HEAD^{tree}')
      assert_equal FIXED, File.read('a.rb')
      assert_empty git('status', '--porcelain')
      %w[HEAD HEAD~].each { |ref| assert_equal %w[a.rb b.rb], cli('--verify', ref).first[:paths] }
      assert_equal 0, cli('--commit', *COPS).last[:commits]
    end
  end

  def test_explicit_current_branch_preserves_unrelated_staged_unstaged_and_new_files
    project({ 'a.rb' => SOURCE, 'other.rb' => 'p 1' }) do
      File.write('other.rb', 'p 2')
      git('add', 'other.rb')
      File.write('other.rb', 'p 3')
      File.write('new.rb', SOURCE)
      result = cli(*COPS, '--branch', 'main', '--commit=all')
      assert_equal 1, result.last[:commits]
      assert_equal git('rev-parse', 'HEAD'), result.last[:commit]
      assert_equal ['a.rb'], cli('--verify', 'HEAD').first[:paths]
      assert_equal 'p 1', git('show', 'HEAD:other.rb')
      assert_equal 'p 2', git('show', ':other.rb')
      assert_equal 'p 3', File.read('other.rb')
      assert_equal SOURCE, File.read('new.rb')
      assert_equal FIXED, File.read('a.rb')
    end
  end

  def test_local_changes_to_an_affected_file_abort_before_fast_forward
    project({ 'a.rb' => SOURCE, 'b.rb' => SOURCE }) do
      base = git('rev-parse', 'HEAD')
      git('config', 'merge.autoStash', 'true')
      File.write('b.rb', "p 3\n")
      assert_includes cli(*COPS, '--commit', exit_code: 2), 'local changes in b.rb'
      assert_equal "p 3\n", File.read('b.rb')
      git('add', 'b.rb')
      stage = git('write-tree')
      File.write('b.rb', SOURCE)
      assert_includes cli(*COPS, '--commit', exit_code: 2), 'local changes in b.rb'
      assert_equal base, git('rev-parse', 'HEAD')
      assert_equal stage, git('write-tree')
      assert_equal SOURCE, File.read('a.rb')
      assert_equal SOURCE, File.read('b.rb')
      assert_empty git('stash', 'list')
    end
  end

  def test_existing_branch_supplies_its_own_base_and_configuration
    project({ 'a.rb' => SOURCE }) do
      git('switch', '-qc', 'topic')
      File.write('b.rb', SOURCE)
      File.write('.rubocop.yml', "#{CONFIG}Style/StringLiterals:\n  AutoCorrect: false\n")
      git('add', '.')
      git('commit', '-qm', 'topic only')
      base = git('rev-parse', 'HEAD')
      git('switch', '-q', 'main')
      main = git('rev-parse', 'HEAD')
      rows = cli('--commit', '--branch', 'topic', *COPS)
      assert_equal base, rows.first[:base]
      assert_equal 1, rows.last[:commits]
      assert_equal 'topic', rows.last[:branch]
      assert_equal base, git('rev-parse', 'topic~')
      assert_equal SOURCE.sub('and', '&&').chomp, git('show', 'topic:b.rb')
      assert_equal main, git('rev-parse', 'HEAD')
      assert_equal 'main', git('branch', '--show-current')
      refute_path_exists 'b.rb'
      assert_empty git('status', '--porcelain')
    end
  end

  def test_branch_checked_out_in_another_worktree_is_not_moved
    project({ 'a.rb' => SOURCE }) do
      git('worktree', 'add', '-qb', 'busy', 'other')
      base = git('rev-parse', 'busy')
      err = cli('--commit', '--branch', 'busy', *COPS, exit_code: 2)
      assert_includes err, 'another worktree'
      assert_equal base, git('rev-parse', 'busy')
      assert_equal SOURCE, File.read('other/a.rb')
    end
  end

  def test_detached_head_requires_a_named_destination
    project({ 'a.rb' => SOURCE }) do
      git('switch', '--detach', '-q')
      base = git('rev-parse', 'HEAD')
      assert_includes cli('--commit', *COPS, exit_code: 2), 'detached HEAD'
      assert_equal 'new', cli('--commit', '--branch', 'new', *COPS).last[:branch]
      assert_equal base, git('rev-parse', 'HEAD')
      assert_equal base, git('rev-parse', 'new~2')
      assert_empty git('branch', '--show-current')
    end
  end

  def test_branch_alone_never_triggers_writes
    project({ 'a.rb' => SOURCE }) do
      base = git('rev-parse', 'HEAD')
      assert_includes cli(*COPS, '--branch', 'x', exit_code: 2), '--branch requires --commit'
      assert_equal SOURCE, File.read('a.rb')
      assert_equal base, git('rev-parse', 'HEAD')
      assert_empty git('branch', '--list', 'x')
    end
  end

  def test_failed_pass_does_not_advance_the_current_branch
    project({ 'a.rb' => SOURCE }) do
      base = git('rev-parse', 'HEAD')
      assert_includes cli(*COPS, '--commit', '--max-passes', '1', exit_code: 2), 'max-passes'
      assert_equal base, git('rev-parse', 'HEAD')
      assert_equal SOURCE, File.read('a.rb')
      assert_empty git('status', '--porcelain')
    end
  end

  def test_checkout_switch_during_analysis_cannot_redirect_commits
    project({ 'a.rb' => SOURCE }) do
      base = git('rev-parse', 'HEAD')
      target = Queneau::CommitTarget.new(Queneau::Repository.open, nil)
      git('switch', '-qc', 'other')
      err = assert_raises(Queneau::Error) { target.publish(base) }
      assert_includes err.message, 'current branch changed'
      assert_equal base, git('rev-parse', 'main')
    end
  end

  def test_destination_cannot_move_during_analysis
    project({ 'a.rb' => SOURCE }) do
      base = git('rev-parse', 'HEAD')
      target = Queneau::CommitTarget.new(Queneau::Repository.open, 'topic')
      git('branch', 'topic')
      err = assert_raises(Queneau::Error) { target.publish(base) }
      assert_includes err.message, 'branch changed'
    end
  end
end
