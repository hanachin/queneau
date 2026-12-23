# frozen_string_literal: true

require_relative 'test_helper'

class ParallelTest < RepoTest
  include WorkerChecks

  ACCEPT = "if a and b\n  p \"ok\"\nend\n"
  ASSIGNMENT = "if x = a and b\n  p 2\nend\n"
  STRICT = %w[--compare=node-ids --only Style/AndOr,Style/StringLiterals].freeze

  def test_help_reports_the_default_job_count
    out = StringIO.new
    assert_equal 0, Queneau::CLI.run(%w[--help], out: out)
    jobs = Process.respond_to?(:fork) ? Etc.nprocessors : 1
    assert_match(/--jobs N .*\(default: #{jobs}\)/, out.string)
  end

  def test_decisions_patch_commits_and_verification_follow_serial_order
    files = { 'a.rb' => ACCEPT + ASSIGNMENT, 'b.rb' => ASSIGNMENT, 'lib/語.rb' => ACCEPT,
              'bad.rb' => "def (\n", 'c.rb' => ACCEPT * 2, 'z.rb' => "p 1\r\n" }
    project(files) do
      serial = cli('--head', '-j', '1', *STRICT)
      assert_equal serial, cli('--head', *STRICT)
      assert_equal serial, cli('--head', '--jobs', '3', *STRICT)
      assert_equal cli('-j1', *STRICT, '--diff'), cli('-j2', *STRICT, '--diff')
      decisions = serial.filter_map { |row| row[:status] if row[:cop] == 'Style/AndOr' }
      assert_equal %w[partial held matched matched held held], decisions
      assert_equal 2, serial.last[:skipped]

      rows = cli('--jobs', '3', '--commit', '--branch', 'parallel', *STRICT)
      assert_equal serial.last[:tree], rows.last[:tree]
      assert_equal 2, rows.last[:commits]
      assert_equal ['Fix Style/AndOr', 'Fix Style/StringLiterals'],
                   git('log', '--reverse', '--format=%s', 'main..parallel').lines(chomp: true)
      verify = %w[--compare=node-ids --verify main..parallel]
      assert_equal cli('-j1', *verify), cli('-j2', *verify)
      assert_equal 'main', git('branch', '--show-current')
      assert_empty git('status', '--porcelain')
    end
  end

  def test_ast_and_node_id_settings_reach_all_workers
    src = "p({ :limit => 10 })\n#{ASSIGNMENT}"
    project({ 'a.rb' => src, 'b.rb' => src }) do
      args = %w[--only Style/HashSyntax,Style/AndOr]
      [[], %w[--sources=ast], %w[--compare=node-ids], %w[--sources=ast,iseq --compare=node-ids]].each do |flags|
        serial = cli('--preview', '-j1', *args, *flags)
        assert_equal flags.include?('--sources=ast'), serial.first[:sources] == %w[ast]
        assert_equal flags.include?('--compare=node-ids'), serial.first[:compare_node_ids]
        assert_equal serial, cli('--preview', '-j2', *args, *flags)
      end

      rows = cli('-j2', *args, '--commit', '--branch', 'relaxed')
      assert_equal 2, rows.last[:commits]
      assert_equal %w[a.rb b.rb], cli('-j2', '--verify', 'main..relaxed~').first[:paths]
      assert_includes cli('-j2', '--compare=node-ids', '--verify', 'main..relaxed~', exit_code: 2), 'ISeq'
      assert_includes cli('-j2', '--sources=ast', '--parsers=prism', '--verify', 'main..relaxed', exit_code: 2), 'AST'
    end
  end

  def test_selection_failure_does_not_publish_a_branch_or_leave_a_worktree
    assert_empty active_workers
    project({ 'a.rb' => ACCEPT + ASSIGNMENT, 'b.rb' => ACCEPT }) do
      error = cli('-j2', *STRICT, '--max-attempts', '1', '--commit', '--branch', 'unfinished', exit_code: 2)
      assert_includes error, 'max-attempts'
      assert_empty git('branch', '--list', 'unfinished')
      assert_equal 1, git('worktree', 'list', '--porcelain').scan(/^worktree /).size
      assert_empty active_workers

      File.write('b.rb', "p 123\n")
      git('commit', '-qam', 'unequal')
      assert_includes cli('-j2', '--verify', 'HEAD', exit_code: 2), 'verification failed for b.rb'
      assert_empty active_workers
    end
  end

  def test_first_failed_path_is_independent_of_completion_order
    project({ 'a.rb' => "p 1\n", 'b.rb' => "p 1\n" }) do
      File.write('a.rb', "p 2\n")
      File.write('new.rb', "p 1\n")
      git('add', '.')
      git('commit', '-qm', 'changed literal and new file')
      serial = cli('-j1', '--verify', 'HEAD', exit_code: 2)
      assert_includes serial, 'verification failed for a.rb'
      assert_equal serial, cli('-j2', '--verify', 'HEAD', exit_code: 2)
    end
  end

  def test_jobs_must_be_a_positive_integer
    %w[0 -1 1.5].each do |invalid|
      assert_includes cli('--jobs', invalid, exit_code: 2), '--jobs'
    end
  end
end
