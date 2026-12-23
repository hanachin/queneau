# frozen_string_literal: true

require_relative 'test_helper'

class WorkingFilesTest < RepoTest
  QUOTES = %w[--only Style/StringLiterals].freeze
  SOURCE = "p \"ok\"\n"
  FIXED = "p 'ok'\n"

  def test_default_uses_live_files_and_config_but_never_stages_or_commits
    project({ 'a.rb' => SOURCE }) do
      base = git('rev-parse', 'HEAD')
      File.write('a.rb', "p 'staged'\n")
      git('add', 'a.rb')
      staged = git('write-tree')
      File.write('a.rb', "p 'current'\n")
      File.write('untracked.rb', "p 'new'\n")
      File.write('.rubocop.yml', "#{CONFIG}Style/StringLiterals:\n  EnforcedStyle: double_quotes\n")
      rows = cli
      assert_equal 'write', rows.first[:mode]
      assert_equal 2, rows.last[:changed]
      assert_equal 0, rows.last[:commits]
      assert_equal "p \"current\"\n", File.read('a.rb')
      assert_equal "p \"new\"\n", File.read('untracked.rb')
      assert_equal staged, git('write-tree')
      assert_equal base, git('rev-parse', 'HEAD')
      assert_equal 'main', git('branch', '--format=%(refname:short)')
      assert_equal 0, cli.last[:changed]
    end
  end

  def test_file_and_directory_arguments_honor_exclusions_and_preserve_modes
    project({ 'lib/a.rb' => SOURCE, 'skip.rb' => SOURCE, 'outside.rb' => SOURCE, 'task.rb' => SOURCE },
            config: "#{CONFIG}  Exclude:\n    - skip.rb\n") do
      File.chmod(0o755, 'task.rb')
      File.symlink('../outside.rb', 'lib/linked.rb')
      File.write('lib/skip.rb', "p \"no\" # rubocop:disable Style/StringLiterals\n")
      rows = cli('-j2', *QUOTES, 'lib', 'task.rb', 'skip.rb')
      assert_equal 2, rows.last[:changed]
      assert_equal FIXED, File.read('lib/a.rb')
      assert_equal FIXED, File.read('task.rb')
      assert_equal 0o755, File.stat('task.rb').mode & 0o777
      assert_equal SOURCE, File.read('skip.rb')
      assert_equal SOURCE, File.read('outside.rb')
      assert_path_exists 'lib/linked.rb'
      assert_includes File.read('lib/skip.rb'), '"no"'
      assert_includes cli('missing.rb', exit_code: 2), 'path not found'
    end
  end

  def test_preview_is_read_only_and_patch_applies_to_working_files
    project({ 'a.rb' => "p 'initial'\n" }) do
      File.write('a.rb', SOURCE)
      File.write('new file.rb', SOURCE)
      assert_equal 2, cli(*QUOTES, '--preview').last[:changed]
      patch = cli('-j1', *QUOTES, '--diff')
      assert_equal patch, cli('-j2', *QUOTES, '--diff')
      assert_includes patch, 'a/new file.rb'
      assert_empty cli(*QUOTES, '--head', '--diff')
      assert_equal SOURCE, File.read('a.rb')
      assert_equal SOURCE, File.read('new file.rb')
      _, err, status = Open3.capture3('git', 'apply', '--check', stdin_data: patch)
      assert status.success?, err
    end
  end

  def test_only_verified_text_changes_even_when_a_cop_would_change_file_permissions
    source = "#!/usr/bin/env ruby\n#{SOURCE}"
    fixed = "#!/usr/bin/env ruby\n#{FIXED}"
    args = %w[--only Lint/ScriptPermission,Style/StringLiterals]
    project({ 'script.rb' => source }) do
      File.chmod(0o644, 'script.rb')
      assert_equal 1, cli(*args, '--preview').last[:changed]
      assert_equal 0o644, File.stat('script.rb').mode & 0o777
      assert_includes cli(*args, '--diff'), 'script.rb'
      assert_equal fixed, filter(source, *args, '--stdin', 'script.rb')
      assert_equal source, File.read('script.rb')
      assert_equal 0o644, File.stat('script.rb').mode & 0o777
      assert_equal 1, cli(*args).last[:changed]
      assert_equal fixed, File.read('script.rb')
      assert_equal 0o644, File.stat('script.rb').mode & 0o777
    end
  end

  def test_no_git_repository_required
    Dir.mktmpdir do |dir|
      Dir.chdir(dir) do
        File.write('.rubocop.yml', CONFIG)
        File.write('a.rb', SOURCE)
        assert_equal 1, cli(*QUOTES).last[:changed]
        assert_equal FIXED, File.read('a.rb')
        refute_path_exists '.git'
      end
    end
  end

  def test_processing_failure_writes_nothing
    project({ 'a.rb' => SOURCE, 'b.rb' => SOURCE }) do
      assert_includes cli('-j2', *QUOTES, '--max-passes', '1', exit_code: 2), 'max-passes'
      assert_equal SOURCE, File.read('a.rb')
      assert_equal SOURCE, File.read('b.rb')
      File.link('b.rb', 'linked.rb')
      assert_includes cli(*QUOTES, exit_code: 2), 'hard link'
      assert_equal SOURCE, File.read('a.rb')
      assert_equal SOURCE, File.read('b.rb')
      assert_empty Dir.glob('.queneau-*')
    end
  end

  def test_concurrent_save_is_never_overwritten
    project({ 'a.rb' => SOURCE }) do
      options = { paths: ['a.rb'], verification: Queneau::Verifier::DEFAULTS }
      work = Queneau::WorkingFiles.new(options, Queneau::VerificationPool.new, nil)
      err = assert_raises(Queneau::Error) do
        work.open do
          work.targets(Queneau::Inspector.new([]))
          work.stage('a.rb' => [SOURCE, FIXED])
          File.write('a.rb', 'saved_by_editor')
        end
      end
      assert_includes err.message, 'changed during analysis'
      assert_equal 'saved_by_editor', File.read('a.rb')
    end
  end

  def test_stdin_uses_the_virtual_path_without_touching_disk
    config = "inherit_from: ../.rubocop.yml\nStyle/StringLiterals:\n  EnforcedStyle: double_quotes\n"
    project({ 'a.rb' => "p 1\n", 'lib/.rubocop.yml' => config },
            config: "#{CONFIG}  Exclude:\n    - excluded.rb\n") do
      assert_equal FIXED, filter(SOURCE, '--stdin', 'a.rb')
      assert_equal SOURCE, filter(FIXED, '--stdin', 'lib/missing.rb')
      assert_equal SOURCE, filter(SOURCE, '--stdin', 'excluded.rb')
      assert_equal FIXED, filter(SOURCE, '-')
      assert_equal "def (\n", filter("def (\n", '--stdin', 'a.rb')
      assert_equal '', filter('', '--stdin', 'a.rb')
      assert_equal "p 1\n", File.read('a.rb')
      refute_path_exists 'lib/missing.rb'
      assert_empty git('status', '--porcelain')
    end
  end

  def test_node_ids_are_opt_in_for_stdin_and_in_place_edits
    source = "if x = a and b\n  p 1\nend\n"
    fixed = "if (x = a) && b\n  p 1\nend\n"
    args = %w[--only Style/AndOr]
    project({ 'a.rb' => source }) do
      assert_equal fixed, filter(source, '--stdin', 'a.rb', *args)
      assert_equal source, filter(source, '--stdin', 'a.rb', *args, '--compare=node-ids')
      assert_equal 0, cli(*args, '--compare=node-ids').last[:changed]
      assert_equal source, File.read('a.rb')
      assert_equal 1, cli(*args).last[:changed]
      assert_equal fixed, File.read('a.rb')
    end
  end

  def test_warning_check_applies_to_stdin_and_in_place_edits
    source = "def run\n  42\n  log\nend\n"
    fixed = source.sub("  42\n", '')
    args = %w[--only Lint/Void]
    project({ 'a.rb' => source }) do
      assert_equal fixed, filter(source, '--stdin', 'a.rb', *args)
      assert_equal source, filter(source, '--stdin', 'a.rb', *args, '--compare=warnings')
      assert_equal 0, cli(*args, '--compare=warnings').last[:changed]
      assert_equal source, File.read('a.rb')
      assert_equal 1, cli(*args).last[:changed]
      assert_equal fixed, File.read('a.rb')
    end
  end

  def test_trace_events_are_opt_in_for_stdin_and_in_place_edits
    source = "if active?\n  run\nend\n"
    args = %w[--only Style/IfUnlessModifier]
    project({ 'a.rb' => source }) do
      assert_equal "run if active?\n", filter(source, '--stdin', 'a.rb', *args)
      assert_equal source, filter(source, '--stdin', 'a.rb', *args, '--compare=trace-events')
      assert_equal 0, cli(*args, '--sources=iseq', '--parsers=prism', '--compare=trace-events').last[:changed]
      assert_equal source, File.read('a.rb')
      assert_equal 1, cli(*args, '--sources=iseq').last[:changed]
      assert_equal "run if active?\n", File.read('a.rb')
    end
  end

  def test_empty_comments_that_shift_line_values_in_stdin
    source = "#\np __LINE__\n"
    args = %w[--stdin a.rb --only Layout/EmptyComment]
    project({ 'a.rb' => source }) do
      assert_equal "p __LINE__\n", filter(source, *args)
      assert_equal source, filter(source, *args, '--compare=empty-comments')
      assert_equal source, filter(source, *args, '--compare=line-numbers')
      assert_equal source, File.read('a.rb')
    end
  end

  def test_comment_whitespace_applies_to_stdin_and_in_place_edits
    source = "#note\np 1\n"
    fixed = "# note\np 1\n"
    args = %w[--only Layout/LeadingCommentSpace]
    project({ 'a.rb' => source }) do
      assert_equal fixed, filter(source, '--stdin', 'a.rb', *args)
      assert_equal source, filter(source, '--stdin', 'a.rb', *args, '--compare=comment-whitespace')
      assert_equal 0, cli(*args, '--compare=comment-whitespace').last[:changed]
      assert_equal source, File.read('a.rb')
      assert_equal 1, cli(*args).last[:changed]
      assert_equal fixed, File.read('a.rb')
    end
  end

  def test_cli_outputs_only_source_even_with_a_noisy_plugin
    project({ 'noisy.rb' => "puts 'hello from config'\n" }, config: "#{CONFIG}require: ./noisy.rb\n") do
      exe = File.expand_path('../exe/queneau', __dir__)
      out, err, status = Open3.capture3(RbConfig.ruby, exe, '--stdin', 'a.rb', *QUOTES, stdin_data: SOURCE)
      assert status.success?, err
      assert_equal FIXED, out
      assert_includes err, 'hello from config'
    end
  end

  private

  def filter(text, *flags)
    out = StringIO.new
    err = StringIO.new
    status = Queneau::CLI.run([*QUOTES, *flags], input: StringIO.new(text), out: out, err: err)
    assert_equal 0, status, err.string
    assert_equal 'complete', JSON.parse(err.string.lines.last)['event']
    out.string
  end
end
