# frozen_string_literal: true

require_relative 'test_helper'

class CommitBoundaryTest < RepoTest
  ORIGINAL = "p __LINE__\n"
  SHIFTED = "\np __LINE__\n"
  LITERAL = "\np 2\n"

  def test_chaining_can_fail_even_with_one_bytecode_source
    %w[iseq flow].each do |source|
      verifier = Queneau::Verifier.new(ORIGINAL, 'a.rb', sources: [source])
      shifted = Queneau::Verifier.new(SHIFTED, 'a.rb', sources: [source])
      assert_equal "prism_#{source}", verifier.compare(SHIFTED).matched_by
      assert_equal "prism_#{source}", shifted.compare(LITERAL).matched_by
      refute_nil verifier.difference(LITERAL)
    end
  end

  def test_a_squashed_change_must_pass_the_same_check_as_its_git_diff
    project({ 'a.rb' => ORIGINAL }) do
      base = git('rev-parse', 'HEAD')
      assert_equal 'prism_ast', compare(ORIGINAL, SHIFTED).matched_by
      assert_equal 'prism_iseq', compare(SHIFTED, LITERAL).matched_by
      assert_equal 'ISeq', compare(ORIGINAL, LITERAL).reason
      Queneau::VerificationPool.open(2) do |pool|
        %w[cop all].each do |mode|
          error = assert_raises(Queneau::Error) do
            run = git_run(mode, pool)
            run.open do
              if mode == 'all'
                stage(run, [ORIGINAL, SHIFTED])
                stage(run, [SHIFTED, LITERAL])
              else
                stage(run, [ORIGINAL, SHIFTED, LITERAL])
              end
            end
          end
          assert_includes error.message, "--commit=#{mode}"
          assert_includes error.message, 'verification failed for a.rb: ISeq'
          assert_equal base, git('rev-parse', 'HEAD')
          assert_equal ORIGINAL, File.read('a.rb')
          assert_empty git('status', '--porcelain')
        end
      end
    end
  end

  def test_distinct_commits_keep_their_own_verifiable_boundaries
    project({ 'a.rb' => ORIGINAL }) do
      Queneau::VerificationPool.open(1) do |pool|
        run = git_run('cop', pool)
        run.open do
          stage(run, [ORIGINAL, SHIFTED])
          stage(run, [SHIFTED, LITERAL])
        end
      end
      assert_equal 2, cli('--verify=cop', 'HEAD~2').size
      assert_includes cli('--verify=all', 'HEAD~2', exit_code: 2), 'verification failed'
    end
  end

  def test_signed_zero_changes_in_committed_files_fail_with_each_source
    project({ 'a.rb' => "def f = 0.0\n" }) do
      File.write('a.rb', "def f = -0.0\n")
      git('commit', '-am', 'Change the sign bit', '-q')
      %w[ast iseq flow ast,iseq,flow].each do |source|
        failure = cli('--verify', '-j2', "--sources=#{source}", exit_code: 2)
        assert_includes failure, 'verification failed for a.rb'
      end
    end
  end

  private

  def git_run(mode, pool)
    Queneau::GitRun.new({ commit: mode, verification: Queneau::Verifier.policy }, pool)
  end

  def compare(left, right)
    Queneau::Verifier.new(left, 'a.rb').compare(right)
  end

  def stage(run, versions)
    run.stage('a.rb' => versions)
    run.record('Example/Correction', 1, [])
  end
end
