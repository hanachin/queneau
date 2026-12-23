# frozen_string_literal: true

require_relative 'test_helper'

class CommitHistoryTest < RepoTest
  def test_verify_walks_back_to_the_base_without_checking_the_base_itself
    project({ 'a.rb' => "p 0\n" }) do
      base = revise("p 1\n")
      middle = revise("p  1\n")
      tip = revise("p   1\n")
      File.write('a.rb', 'staged')
      git('add', 'a.rb')
      staged = git('write-tree')
      File.write('a.rb', 'unstaged')

      rows = cli('--verify', base)
      assert_equal rows, cli('--verify=cop', 'HEAD~2..HEAD', '-j2')
      assert_equal([[middle, tip], [base, middle]], rows.map { |r| r.values_at(:base, :commit) })
      rows.each do |row|
        assert_equal 'cop', row[:mode]
        assert_equal({ 'a.rb': 'prism_ast' }, row[:matched_by])
      end
      assert_equal [rows.first], cli('--verify')
      assert_equal [rows.first], cli('--verify', 'HEAD')
      assert_equal [rows.first], cli('--verify', 'HEAD~')
      combined = cli('--verify=all', base)
      assert_equal 1, combined.size
      assert_equal ['all', base, tip], combined.first.values_at(:mode, :base, :commit)
      assert_equal tip, git('rev-parse', 'HEAD')
      assert_equal staged, git('write-tree')
      assert_equal 'unstaged', File.read('a.rb')
    end
  end

  def test_all_compares_endpoints_while_cop_reports_the_first_bad_step_from_the_tip
    project({ 'a.rb' => "p 1\n" }) do
      base = git('rev-parse', 'HEAD')
      bad = revise("p 2\n")
      undo = revise("p  1\n")
      revise("p   1\n")
      assert_equal ['a.rb'], cli('--verify=all', 'HEAD~3').first[:paths]
      error = cli('--verify=cop', base, exit_code: 2)
      assert_includes error, "#{bad}..#{undo}"
      assert_includes error, 'verification failed for a.rb: ISeq'
      assert_equal error, cli('-j2', '--verify', 'HEAD~3..HEAD', exit_code: 2)
    end
  end

  def test_comparison_flags_apply_in_both_modes
    project({ 'a.rb' => "self.price\n" }) do
      base = git('rev-parse', 'HEAD')
      revise("price\n")
      revise("price\n\n")
      %w[--verify=cop --verify=all].each do |option|
        assert_includes cli(option, base, exit_code: 2), 'a.rb: ISeq'
        rows = cli(option, base, '--ignore=vcall', '--sources=iseq', '-j2')
        rows.each do |row|
          assert_equal false, row[:compare_vcall]
          assert_equal %w[iseq], row[:sources]
        end
      end
    end
  end

  def test_ranges_reject_merges_and_unrelated_or_empty_bases
    project({ 'a.rb' => "p 1\n" }) do
      base = git('rev-parse', 'HEAD')
      assert_includes cli('--verify', exit_code: 2), 'single parent'
      git('switch', '-qc', 'side')
      File.write('b.rb', "p 2\n")
      git('add', 'b.rb')
      git('commit', '-qm', 'side')
      git('switch', '-q', 'main')
      revise("p  1\n")
      %w[--verify --verify=all].each do |option|
        assert_includes cli(option, 'side', exit_code: 2), 'ancestor'
        assert_includes cli(option, 'HEAD..HEAD', exit_code: 2), 'empty'
      end
      git('merge', '-q', '--no-ff', '-m', 'merge', 'side')
      assert_includes cli('--verify', base, exit_code: 2), 'single parent'
      assert_includes cli('--verify=cop', 'side..main', exit_code: 2), 'ancestor'
    end
  end

  def test_commit_and_verify_are_always_mutually_exclusive
    project({ 'a.rb' => "p \"ok\"\n" }) do
      head = git('rev-parse', 'HEAD')
      %w[--commit --commit=cop --commit=all].product(%w[--verify --verify=cop --verify=all]) do |commit, verify|
        assert_includes cli(commit, verify, exit_code: 2), 'choose only one'
        assert_includes cli(verify, 'HEAD', commit, '--branch', 'blocked', exit_code: 2), 'choose only one'
      end
      assert_empty git('branch', '--list', 'blocked')
      assert_equal head, git('rev-parse', 'HEAD')
      assert_empty git('status', '--porcelain')
    end
  end

  def test_verification_options_and_ranges_must_be_unambiguous
    project({ 'a.rb' => "p 1\n" }) do
      revise("p  1\n")
      [%w[--verify=], %w[--verify=c], %w[--verify=both], %w[--verify=all --branch fix],
       %w[--verify HEAD..], %w[--verify ..HEAD], %w[--verify HEAD~...HEAD], %w[--verify HEAD HEAD],
       %w[--verify=all --only Style/StringLiterals], %w[--verify=cop --diff]].each do |args|
        cli(*args, exit_code: 2)
      end
    end
  end

  private

  def revise(contents)
    File.write('a.rb', contents)
    git('commit', '-qam', 'revision')
    git('rev-parse', 'HEAD')
  end
end
