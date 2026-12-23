# frozen_string_literal: true

require_relative 'test_helper'

class FixedPointTest < RepoTest
  # Closing the gap shifts __LINE__. Removing return also needs parse.y.
  SOURCE = "def answer\n  return 42\nend\n\n\np __LINE__\n"
  FIRST = SOURCE.sub("\n\n\n", "\n\n")
  BOTH = FIRST.sub('return ', '')
  PARSERS = %w[prism parse.y].freeze
  BOTH_PARSERS = "--parsers=#{PARSERS.join(',')}".freeze
  COPS = ['--only', 'Layout/EmptyLines,Style/RedundantReturn', BOTH_PARSERS].freeze

  NESTED = "def f\n  begin\n    result = (((42)))\n    result\n  end\nend\n"
  CLEAN = "def f\n  result = 42\n  result\nend\n"
  NESTED_COPS = [
    '--only',
    %w[Style/RedundantParentheses Style/RedundantBegin Layout/IndentationWidth Layout/IndentationConsistency
       Layout/TrailingWhitespace Layout/EmptyLinesAroundMethodBody].join(',')
  ].freeze

  def test_same_cop_repeats_within_one_step_then_all_cops_repeat_until_stable
    project({ 'a.rb' => NESTED }) do
      rows = cli(*NESTED_COPS, '--commit=cop', '--branch', 'each')
      parens = rows.select { |r| r[:event] == 'decision' && r[:cop] == 'Style/RedundantParentheses' }
      assert_equal 1, parens.size
      assert_equal 3, parens.first[:attempts]
      steps = rows.select { |r| r[:event] == 'step' }
      assert_equal([1, 1, 2, 2, 3, 3], steps.map { |r| r[:pass] })
      assert_equal 4, rows.last[:passes]
      assert_equal 6, rows.last[:commits]
      checked = cli('--verify', 'main..each')
      assert_equal(steps.reverse.map { |row| row[:commit] }, checked.map { |row| row[:commit] })
      checked.each { |row| assert_equal ['a.rb'], row[:paths] }
      assert_equal CLEAN.chomp, git('show', 'each:a.rb')
      assert_equal 0, cli(*NESTED_COPS, '--commit', '--branch', 'each').last[:steps]
      single = cli(*NESTED_COPS, '--commit=all', '--branch', 'single')
      assert_equal 1, single.last[:commits]
      assert_equal rows.last[:tree], single.last[:tree]
      assert_equal ['a.rb'], cli('--verify=all', 'main..single').first[:paths]
    end
  end

  def test_working_files_and_stdin_follow_the_last_accepted_edit
    project({ 'a.rb' => SOURCE, 'b.rb' => FIRST }) do
      preview = cli('-j1', *COPS, '--preview')
      assert_equal preview, cli(*COPS, '--preview', '-j2')
      assert_equal 2, preview.last[:passes]
      matches = preview.filter_map { |r| r[:matched_by] if r[:path] == 'a.rb' }
      assert_equal %w[prism_ast parsey_iseq], matches
      patch = cli(*COPS, '--diff')
      assert_equal patch, cli(*COPS, '--head', '--diff')
      assert_equal 2, patch.scan(/^-  return 42$/).size
      out = StringIO.new
      status = Queneau::CLI.run([*COPS, '--stdin', 'a.rb'], input: StringIO.new(SOURCE), out: out, err: StringIO.new)
      assert_equal 0, status
      assert_equal BOTH, out.string
      assert_equal SOURCE, File.read('a.rb')
      assert_equal 2, cli(*COPS, '-j2').last[:changed]
      assert_equal BOTH, File.read('a.rb')
      assert_equal BOTH, File.read('b.rb')
      assert_equal 0, cli(*COPS).last[:steps]
    end
  end

  def test_line_shifts_and_return_removal_verify_together_in_both_commit_modes
    project({ 'a.rb' => SOURCE }) do
      assert_nil Queneau::Verifier.new(FIRST, 'a.rb', parsers: PARSERS).difference(BOTH)
      assert_equal 'parsey_iseq', Queneau::Verifier.new(SOURCE, 'a.rb', parsers: PARSERS).compare(BOTH).matched_by
      each = cli(*COPS, '--commit=cop', '--branch', 'each')
      single = cli(*COPS, '--commit=all', '--branch', 'single', '-j2')
      assert_equal 2, each.last[:commits]
      assert_equal 1, single.last[:commits]
      assert_equal each.last[:tree], single.last[:tree]
      assert_equal FIRST.chomp, git('show', 'each~:a.rb')
      assert_equal BOTH.chomp, git('show', 'single:a.rb')
      checked = cli('--verify=cop', BOTH_PARSERS, 'main..each')
      assert_equal(%w[parsey_iseq prism_ast], checked.map { |row| row[:matched_by][:'a.rb'] })
      %w[each single].each do |branch|
        assert_equal 'parsey_iseq', cli('--verify=all', BOTH_PARSERS, "main..#{branch}").first[:matched_by][:'a.rb']
        error = cli('--verify=all', BOTH_PARSERS, "main..#{branch}", '--compare=line-numbers', exit_code: 2)
        assert_includes error, 'verification failed for a.rb: line-numbers'
      end
      assert_equal SOURCE, File.read('a.rb')
    end
  end

  def test_each_required_check_still_applies_to_every_step
    project({ 'a.rb' => SOURCE }) do
      cli(*COPS, '--sources=ast', '--commit', '--branch', 'ast')
      cli(*COPS, '--sources=iseq', '--compare=line-numbers', '--commit=all', '--branch', 'iseq')
      assert_equal FIRST.chomp, git('show', 'ast:a.rb')
      assert_equal SOURCE.sub('return ', '').chomp, git('show', 'iseq:a.rb')
      assert_equal 1, cli(*COPS, '--sources=iseq,ast', '--compare=line-numbers').last[:changed]
      assert_equal SOURCE.sub('return ', ''), File.read('a.rb')
      assert_equal 1, cli(*COPS, '--sources=iseq,ast').last[:changed]
      assert_equal BOTH, File.read('a.rb')
    end
  end

  def test_recheck_accepts_a_chain_within_one_cop_and_rejects_a_bad_intermediate_version
    project({ 'a.rb' => SOURCE }) do
      options = { commit: 'all', branch: 'single', paths: ['a.rb'], verification: Queneau::Verifier.policy(parsers: PARSERS) }
      pool = Queneau::VerificationPool.new
      run = Queneau::GitRun.new(options, pool)
      run.open do
        run.stage('a.rb' => [SOURCE, FIRST, BOTH])
        run.record('Test/Multiple', 1, [])
      end
      assert_equal BOTH.chomp, git('show', 'single:a.rb')

      options = options.merge(branch: 'invalid')
      [Queneau::GitRun.new(options, pool), Queneau::WorkingFiles.new(options, pool, nil)].each do |work|
        error = assert_raises(Queneau::Error) do
          work.open do
            work.targets(Queneau::Inspector.new([]))
            work.stage('a.rb' => [SOURCE, SOURCE.sub('42', '99'), FIRST])
          end
        end
        assert_includes error.message, 'verification failed for a.rb: ISeq'
      end
      assert_empty git('branch', '--list', 'invalid')
      assert_equal SOURCE, File.read('a.rb')
    end
  end

  def test_only_accepted_edits_advance_the_reference_after_a_batch_fails
    source = "def f\n  self.a\n  self.b(1)\nend\n\n\np __LINE__\n"
    project({ 'a.rb' => source }) do
      rows = cli('--only', 'Layout/EmptyLines,Style/RedundantSelf')
      held = rows.find { |r| r[:status] == 'held' }
      assert_equal 'ISeq', held[:reason]
      assert_equal 1, held[:pending]
      assert_equal source.sub("\n\n\n", "\n\n").sub('self.b', 'b'), File.read('a.rb')
      assert_equal 1, cli('--only', 'Style/RedundantSelf', '--ignore=vcall').last[:changed]
      assert_equal source.sub("\n\n\n", "\n\n").gsub('self.', ''), File.read('a.rb')
    end
  end

  def test_limits_apply_across_passes_before_writing_or_publishing
    project({ 'a.rb' => NESTED }) do
      args = [*NESTED_COPS, '--max-passes', '3']
      assert_includes cli(*args, exit_code: 2), 'max-passes'
      assert_equal NESTED, File.read('a.rb')
      assert_includes cli(*args, '--commit', '--branch', 'unfinished', exit_code: 2), 'max-passes'
      assert_empty git('branch', '--list', 'unfinished')
      assert_empty git('status', '--porcelain')
    end
  end
end
