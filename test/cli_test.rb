# frozen_string_literal: true

require_relative 'test_helper'

class CLITest < RepoTest
  EXAMPLE = "if a and b\n  p \"ok\"\nend\n"

  def test_auto_discovery_preview_branch_verification_and_rerun
    project({ 'yes x.rb' => EXAMPLE, 'skip.rb' => "p DATA.pos\n__END__\nfoo\n" }) do
      base = git('rev-parse', 'HEAD')
      File.write('yes x.rb', "p 2\n")
      git('add', 'yes x.rb')
      File.write('yes x.rb', "p 3\n")
      File.write('extra.rb', EXAMPLE)
      staged = git('write-tree')
      preview = cli('--head')
      assert_equal 1, preview.last[:skipped]
      assert_equal 0, preview.last[:commits]
      assert_equal 3, preview.last[:steps]
      assert_equal 'main', git('branch', '--format=%(refname:short)')
      diff = cli('--head', '--diff')
      assert_includes diff, "+p 'ok' if a && b"
      refute_includes diff, 'extra.rb'
      rows = cli('--commit', '--branch', 'verified')
      assert_equal preview.last[:tree], rows.last[:tree]
      assert_equal 3, rows.last[:commits]
      assert_equal 2, rows.last[:passes]
      assert_equal 1, rows.find { |r| r[:event] == 'step' && r[:cop] == 'Style/AndOr' }[:unsafe_files]
      assert_equal ['Fix Style/AndOr', 'Fix Style/IfUnlessModifier', 'Fix Style/StringLiterals'],
                   git('log', '--reverse', '--format=%s', 'main..verified').lines(chomp: true)
      assert_equal "if a && b\n  p \"ok\"\nend", git('show', 'verified~2:yes x.rb')
      assert_equal 'p "ok" if a && b', git('show', 'verified~:yes x.rb')
      assert_equal "p 'ok' if a && b", git('show', 'verified:yes x.rb')
      checked = cli('--verify', 'main..verified')
      assert_equal 3, checked.size
      checked.each { |row| assert_equal ['yes x.rb'], row[:paths] }
      assert_equal base, git('rev-parse', 'HEAD')
      assert_equal staged, git('write-tree')
      assert_equal "p 3\n", File.read('yes x.rb')
      assert_equal EXAMPLE, File.read('extra.rb')
      assert_equal 1, git('worktree', 'list', '--porcelain').scan(/^worktree /).size

      git('worktree', 'add', '-q', 'checked', 'verified')
      Dir.chdir('checked') do
        rerun = cli('--commit', '--branch', 'again')
        assert_equal 0, rerun.last[:steps]
        assert_nil rerun.last[:branch]
        assert_empty git('branch', '--list', 'again')
      end
    end
  end

  def test_config_and_inline_directives_are_respected
    files = { 'excluded.rb' => EXAMPLE, 'lib/off.rb' => EXAMPLE,
              'lib/.rubocop.yml' => "inherit_from: ../.rubocop.yml\nStyle/AndOr:\n  Enabled: false\n",
              'inline.rb' => "# rubocop:disable Style/AndOr\n#{EXAMPLE}" }
    cfg = "#{CONFIG}  Exclude:\n    - excluded.rb\nStyle/StringLiterals:\n  AutoCorrect: false\n"
    project(files, config: cfg) do
      result = cli('--only', 'Style/AndOr,Style/StringLiterals')
      assert_equal 2, result.last[:files]
      assert_equal 0, result.last[:steps], result.inspect
    end
  end

  def test_corrections_use_the_committed_rubocop_config
    config = "#{CONFIG}Style/StringLiterals:\n  EnforcedStyle: double_quotes\n"
    project({ 'example.rb' => "p 'ok'\n" }, config: config) do
      File.write('.rubocop.yml', CONFIG)
      git('add', '.rubocop.yml')
      diff = cli('--head', '--only', 'Style/StringLiterals', '--diff')
      assert_includes diff, '+p "ok"'
    end
  end

  def test_invalid_input_and_special_paths
    files = { 'syntax.rb' => 'def (', 'foo.rb' => "p 1\r\n", 'lib/語[1].rb' => EXAMPLE }
    project(files) do
      File.symlink('foo.rb', 'link.rb')
      git('add', 'link.rb')
      git('commit', '-qm', 'symlink')
      rows = cli('--only', 'Style/StringLiterals', '--commit', '--branch', 'quotes')
      assert_equal 2, rows.last[:skipped]
      assert_equal 1, rows.last[:commits]
      assert_equal ['lib/語[1].rb'], cli('--verify', 'main..quotes').first[:paths]
    end
  end

  def test_failure_does_not_publish_or_advance_a_branch
    project({ 'f.rb' => EXAMPLE }) do
      original = git('rev-parse', 'HEAD')
      assert_includes cli('--branch', 'main', exit_code: 2), '--branch requires --commit'
      assert_includes cli('--only', 'Style/WrongCop', exit_code: 2), 'unknown cop'
      assert_includes cli('--max-passes', '1', '--commit', '--branch', 'unfinished', exit_code: 2), 'max-passes'
      assert_empty git('branch', '--list', 'unfinished')
      assert_equal original, git('rev-parse', 'main')
      assert_equal 1, git('worktree', 'list', '--porcelain').scan(/^worktree /).size
    end
  end

  def test_rejects_unexpected_staged_files_and_mode_changes
    project({ 'one.rb' => EXAMPLE, 'two.rb' => EXAMPLE }) do
      repo = Queneau::Repository.open
      File.write('two.rb', 'p 3')
      git('add', 'two.rb')
      before = repo.tree('HEAD')
      edit = { 'one.rb' => [EXAMPLE, EXAMPLE.sub('and', '&&')] }
      error = assert_raises(Queneau::Error) { repo.stage(before, edit) }
      assert_includes error.message, 'staged content'
      git('commit', '-qm', 'program change')
      assert_includes cli('--verify', 'HEAD', exit_code: 2), 'verification failed'
      git('update-index', '--chmod=+x', 'one.rb')
      git('commit', '-qm', 'mode change')
      assert_includes cli('--verify', 'HEAD', exit_code: 2), 'unexpected change'
    end
  end

  def test_position_only_edits_are_accepted_and_verified_again_from_git
    src = "x=1 # note\n\n\ny=2 # note\n"
    project({ 'f.rb' => src }) do
      rows = cli('--commit', '--branch', 'layout', '--only', 'Layout/EmptyLines,Layout/SpaceAroundOperators')
      assert_equal 2, rows.last[:commits]
      assert_equal "x = 1 # note\n\ny = 2 # note", git('show', 'layout:f.rb')
      assert_equal([%w[f.rb], %w[f.rb]], cli('--verify', 'main..layout').map { |row| row[:paths] })
      assert_equal src, File.read('f.rb')
    end
  end

  def test_verify_can_require_line_values_without_requiring_all_source_positions
    project({ 'f.rb' => "p 1\np __LINE__\n" }) do
      File.write('f.rb', "p 1\n\np __LINE__\n")
      git('commit', '-qam', 'change the reported line')
      assert_equal 'prism_ast', cli('--verify', 'HEAD').first[:matched_by][:'f.rb']
      assert_equal ['f.rb'], cli('--sources=ast', '--verify', 'HEAD').first[:paths]
      assert_includes cli('--sources=ast', '--compare=line-numbers', '--verify', 'HEAD', exit_code: 2), 'line-numbers'
      assert_includes cli('--sources=iseq', '--compare=line-numbers', '--verify', 'HEAD', exit_code: 2), 'line-numbers'
      File.write('f.rb', "\np 1\np __LINE__\n")
      git('commit', '-qam', 'move only the first call')
      assert_equal ['f.rb'], cli('--sources=iseq', '--compare=line-numbers', '--verify', 'HEAD').first[:paths]
    end
  end

  def test_ast_can_be_required_for_each_command
    src = "def defaults\n  { :limit => 10 }\nend\n"
    project({ 'f.rb' => src }) do
      strict = cli('--head', '--sources=ast', '--parsers=prism', '--only', 'Style/HashSyntax')
      assert_equal %w[ast], strict.first[:sources]
      assert_equal 'AST', strict.find { |r| r[:event] == 'decision' }[:reason]
      assert_equal 0, strict.last[:steps]

      args = %w[--only Style/HashSyntax]
      assert_equal cli('--head', '--sources=iseq', *args), cli('--head', '--no-ast', *args)
      assert_includes cli(*args, '--diff'), '+  { limit: 10 }'
      rows = cli(*args, '--commit', '--branch', 'labels')
      assert_equal %w[ast iseq], rows.first[:sources]
      assert_equal 1, rows.last[:commits]
      assert_includes git('log', '-1', '--format=%B', 'labels'), 'Comparison-Sources: ast,iseq'
      assert_equal %w[ast iseq], cli('--verify', 'main..labels').first[:sources]
      assert_includes cli('--sources=ast', '--parsers=prism', '--verify', 'main..labels', exit_code: 2), 'AST'
      assert_equal src, File.read('f.rb')
    end
  end

  def test_node_id_comparison_is_opt_in_for_each_command
    src = "if x = a and b\n  p 1\nend\n"
    project({ 'f.rb' => src }) do
      args = %w[--only Style/AndOr]
      strict = cli('--head', *args, '--compare=node-ids')
      assert_equal true, strict.first[:compare_node_ids]
      assert_equal %w[iseq], strict.first[:sources]
      assert_equal 'ISeq', strict.find { |r| r[:event] == 'decision' }[:reason]
      assert_equal 0, strict.last[:steps]
      preview = cli('--head', *args)
      assert_equal false, preview.first[:compare_node_ids]
      rows = cli(*args, '--commit', '--branch', 'parens')
      assert_equal preview.last[:tree], rows.last[:tree]
      assert_equal false, rows.first[:compare_node_ids]
      assert_equal 1, rows.last[:commits]
      assert_includes git('log', '-1', '--format=%B', 'parens'), 'Node-ID-Comparison: disabled'
      assert_equal "if (x = a) && b\n  p 1\nend", git('show', 'parens:f.rb')
      assert_equal false, cli('--verify', 'main..parens').first[:compare_node_ids]
      assert_includes cli('--compare=node-ids', '--verify', 'main..parens', exit_code: 2), 'ISeq'
      assert_includes cli('--sources=ast', '--parsers=prism', '--verify', 'main..parens', exit_code: 2), 'AST'
    end
  end

  def test_node_ids_are_recorded_for_combined_commits_and_explicit_verification
    project({ 'f.rb' => EXAMPLE }) do
      rows = cli('--compare=node-ids', '--commit=all', '--only', 'Style/AndOr,Style/StringLiterals')
      assert_equal 1, rows.last[:commits]
      assert_includes git('log', '-1', '--format=%B'), 'Node-ID-Comparison: enabled'
      assert_equal true, cli('--compare=node-ids', '--verify', 'HEAD').first[:compare_node_ids]
      assert_equal false, cli('--verify', 'HEAD').first[:compare_node_ids]
    end
  end

  def test_default_verification_still_rejects_changes_to_instruction_operands_in_git
    project({ 'f.rb' => "p 1\n" }) do
      File.write('f.rb', "p 2\n")
      git('commit', '-qam', 'change a literal')
      assert_includes cli('--verify', 'HEAD', exit_code: 2), 'ISeq'
    end
  end

  def test_limits_fail_closed
    project({ 'f.rb' => "#{EXAMPLE}if x = a and b\n  p 2\nend\n" }) do
      err = cli('--compare=node-ids', '--commit', '--branch', 'limited', '--max-attempts', '1',
                '--only', 'Style/AndOr', exit_code: 2)
      assert_includes err, 'max-attempts'
      assert_empty git('branch', '--list', 'limited')
    end
  end

  def test_shebang_script_and_an_ignored_non_ruby_executable
    project({ 'bin/task' => "#!/usr/bin/env ruby\n#{EXAMPLE}", 'bin/shell' => "#!/bin/sh\n#{EXAMPLE}" }) do
      rows = cli('--commit', '--branch', 'scripts', '--only', 'Style/AndOr')
      assert_equal 1, rows.last[:files]
      assert_equal ['bin/task'], cli('--verify', 'main..scripts').first[:paths]
    end
  end

  def test_one_cop_groups_files_and_preserves_executable_mode
    project({ 'a.rb' => EXAMPLE, 'b.rb' => EXAMPLE }) do
      File.chmod(0o755, 'a.rb')
      git('add', 'a.rb')
      git('commit', '-qm', 'make executable')
      rows = cli('--commit', '--branch', 'and-or', '--only', 'Style/AndOr')
      assert_equal 1, rows.last[:commits]
      assert_equal %w[a.rb b.rb], cli('--verify', 'main..and-or').first[:paths]
      assert_match(/\A100755/, git('ls-tree', 'and-or', 'a.rb'))
    end
  end

  def test_a_hook_cannot_publish_a_different_tree
    project({ 'f.rb' => EXAMPLE }) do
      hooks = File.join(Dir.pwd, '.git', 'hooks-test')
      Dir.mkdir(hooks)
      git('config', 'core.hooksPath', hooks)
      hook = File.join(hooks, 'pre-commit')
      File.write(hook, "#!/bin/sh\necho 'p 99' > f.rb\ngit add f.rb\n")
      File.chmod(0o755, hook)
      error = cli('--commit', '--branch', 'hooked', '--only', 'Style/AndOr', exit_code: 2)
      assert_includes error, 'commit differs'
      assert_empty git('branch', '--list', 'hooked')
      assert_equal EXAMPLE, File.read('f.rb')
    end
  end

  def test_two_cops_recreating_the_original_tree_do_not_publish_a_branch
    plugin = <<~RUBY
      module RuboCop
        module Cop
          module Zzz
            class QuoteCycle < Base
              extend AutoCorrector
              def on_str(node)
                return unless node.source == "'cycle'"
                add_offense(node, message: 'Use double quotes') do |corrector|
                  corrector.replace(node, '"cycle"')
                end
              end
            end
          end
        end
      end
    RUBY
    config = "#{CONFIG}require: ./cycle_cop.rb\nZzz/QuoteCycle:\n  Enabled: true\n"
    project({ 'cycle_cop.rb' => plugin, 'a.rb' => "p \"cycle\"\n" }, config: config) do
      error = cli('--only', 'Style/StringLiterals,Zzz/QuoteCycle', '--commit', '--branch', 'cycle', exit_code: 2)
      assert_includes error, 'tree cycle'
      assert_empty git('branch', '--list', 'cycle')
    end
  end
end
