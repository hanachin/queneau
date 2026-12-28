# frozen_string_literal: true

module Queneau
  # Work on the chosen commit in isolation. Publish only after the entire run and
  # any hooks have finished and the resulting Git objects have been checked.
  class GitRun
    attr_reader :state

    def initialize(options, pool)
      @repo = Repository.open
      @target = CommitTarget.new(@repo, options[:branch]) if options[:commit]
      @single = options[:commit] == 'all'
      @diff = options[:diff]
      @verification = options.fetch(:verification)
      @pool = pool
      @commits = 0
      @cops = Set.new
      @unsafe = Set.new
    end

    def open
      @base = @tip = @target ? @target.base : @repo.resolve('HEAD')
      @repo.isolated(@base) do |work|
        @work = work
        @initial = @state = work.tree(@base)
        @pool.types&.workspace&.git(@work, @state)
        work.check_worktree!(@state)
        yield
        commit_all if @single && @initial != @state
        work.check_worktree!(@state)
      end
      @pool.finish!
      @target.publish(@tip) if @commits.positive?
      @repo.patch(@base, @state) if @diff
    end

    def origin
      { base: @base, mode: @target ? 'branch' : 'preview' }
    end

    def targets(inspector)
      inspector.targets(tracked: @work.tracked)
    end

    def read(path)
      @work.read(path)
    end

    def stage(edits)
      @state = @work.stage(@state, edits, pool: @pool, **@verification)
      @pool.types&.workspace&.git(@work, @state)
      # A single edit already checked the two stored blobs. Several edits
      # can agree in pairs without agreeing across the commit boundary.
      verify_commit if @target && !@single && edits.values.any? { |versions| versions.size > 2 }
    end

    def record(cop, files, unsafe)
      commit = nil
      if @single
        @cops << cop
        @unsafe.merge(unsafe)
      elsif @target
        commit = commit_tree("Fix #{cop}", files, unsafe.size)
      end
      { tree: @state, commit: commit, **(@pool.explainer&.take || {}) }
    end

    def summary
      result = { tree: @state, branch: @commits.positive? ? @target.name : nil, commits: @commits }
      result[:commit] = @tip if @single && @commits.positive?
      result.merge!(@pool.explainer.take) if result[:commit] && @pool.explainer
      result
    end

    private

    def verify_commit
      @work.verify_trees(@tip, @state, pool: @pool, **@verification)
    rescue Explanation::Rejected => e
      mode = @single ? 'all' : 'cop'
      raise Explanation::Rejected.new("combined changes fail verification for --commit=#{mode}: #{e.message}",
                                      **e.row, mode: mode, base: @tip, tree: @state)
    rescue Error => e
      raise Error, "combined changes fail verification for --commit=#{@single ? 'all' : 'cop'}: #{e.message}"
    end

    def commit_all
      paths = verify_commit
      title = "Fix RuboCop offenses\n\nCops: #{@cops.to_a.join(', ')}"
      commit_tree(title, paths.size, paths.count { |path| @unsafe.include?(path) })
    end

    def commit_tree(title, files, unsafe_files)
      @tip = @work.commit(@tip, @state, commit_message(title, files, unsafe_files))
      @work.check_worktree!(@state)
      @commits += 1
      @tip
    end

    def commit_message(title, files, unsafe_files)
      message = <<~MSG
        #{title}

        Queneau: #{VERSION}
        RuboCop: #{RuboCop::Version::STRING} -A
        Ruby: #{RUBY_DESCRIPTION}
        Verified-Files: #{files}
        Unsafe-Files: #{unsafe_files}
        Comparison-Sources: #{@verification.fetch(:sources).join(',')}
        Comparison-Parsers: #{@verification.fetch(:parsers).join(',')}
        Node-ID-Comparison: #{@verification.fetch(:compare_node_ids) ? 'enabled' : 'disabled'}
        Trace-Event-Comparison: #{@verification.fetch(:compare_trace_events) ? 'enabled' : 'disabled'}
        VCALL-Comparison: #{@verification.fetch(:compare_vcall) ? 'enabled' : 'disabled'}
        Comment-Whitespace: #{@verification.fetch(:compare_comment_whitespace) ? 'exact' : 'trimmed'}
        Empty-Comment-Comparison: #{@verification.fetch(:compare_empty_comments) ? 'enabled' : 'disabled'}
        Line-Number-Comparison: #{@verification.fetch(:compare_line_numbers) ? 'enabled' : 'disabled'}
        Local-Variable-Name-Comparison: #{@verification.fetch(:compare_local_variable_names) ? 'enabled' : 'disabled'}
        Warning-Comparison: #{@verification.fetch(:compare_warnings) ? 'enabled' : 'disabled'}
        Verification-Scope: each accepted edit and the commit diff
        Verification: comments#{', warnings' if @verification[:compare_warnings]} and #{verification_rule}
      MSG
      message + checker_trailer
    end

    def checker_trailer
      trailer = @pool.mode[:lean] ? "Flow-Checker: Lean (ibf-v1)\n" : ''
      assumptions = @pool.mode[:assume]
      trailer += "Assumptions: #{assumptions.join(',')}\n" if assumptions
      trailer += "Type-Grants: #{@pool.mode[:trust].join(',')}\n" if @pool.mode[:trust]&.any?
      trailer
    end

    def verification_rule
      matches = @verification.fetch(:sources).product(@verification.fetch(:parsers))
      rules = matches.map { |source, parser| "#{parser} #{source}" }
      rules << 'Lean under the listed assumptions' if @pool.mode[:assume]
      rules << 'Lean under the scoped type grants' if @pool.mode[:trust]&.any?
      "(#{rules.join(' or ')})"
    end
  end
end
