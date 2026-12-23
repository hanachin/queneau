# frozen_string_literal: true

module Queneau
  # Resolve the destination before analysis. An existing branch supplies its
  # own code and configuration. A new branch starts at the caller's HEAD.
  class CommitTarget
    attr_reader :name, :base

    def initialize(repo, branch)
      @repo = repo
      current = current_branch
      @name = branch || current
      raise Error, 'detached HEAD: specify --commit --branch NAME' if branch.nil? && current.empty?

      canonical = @repo.git('check-ref-format', '--branch', @name).chomp
      raise Error, 'use a literal branch name' unless canonical == @name

      @ref = "refs/heads/#{@name}"
      @current = current == @name
      @expected = branch_tip
      @base = @expected || @repo.resolve('HEAD')
    end

    def publish(tip)
      raise Error, "branch changed during analysis: #{@name}" unless branch_tip == @expected

      if @current
        fast_forward(tip)
      else
        # An empty expected value requires the branch to still be absent.
        @repo.git('update-ref', '--no-deref', '-m', 'Queneau corrections', @ref, tip, @expected.to_s)
      end
    end

    private

    def current_branch
      @repo.git('branch', '--no-color', '--show-current').chomp
    end

    def branch_tip
      # for-each-ref also matches descendants. Only accept the exact local ref.
      format = '--format=%(refname)%00%(objectname)%00%(symref)%00%(worktreepath)'
      line = @repo.git('for-each-ref', format, @ref).lines.find { |row| row.start_with?("#{@ref}\0") }
      return unless line

      _, oid, symbolic, worktree = line.chomp.split("\0", -1)
      raise Error, "symbolic branch: #{@name}" unless symbolic.empty?
      raise Error, "branch checked out in another worktree: #{@name}" unless @current || worktree.empty?

      oid
    end

    def fast_forward(tip)
      unless current_branch == @name && @repo.resolve('HEAD') == @base
        raise Error, 'current branch changed during analysis'
      end

      check_local_edits!(tip)
      # Let Git synchronize the index and working files without creating a
      # merge commit or stashing the user's work, regardless of merge config.
      @repo.git('merge', '--quiet', '--ff-only', '--no-squash', '--no-autostash', '--no-overwrite-ignore', tip)
    end

    def check_local_edits!(tip)
      changes = @repo.git('diff', '--name-only', '--no-renames', '-z', @base, tip, '--').split("\0").to_set
      status = @repo.git('status', '--porcelain=v1', '--no-renames', '--untracked-files=no', '-z')
      status.split("\0").each do |record|
        path = record.byteslice(3..)
        raise Error, "local changes in #{path}; use --commit --branch NAME" if changes.include?(path)
      end
    end
  end
end
