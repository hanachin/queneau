# frozen_string_literal: true

require_relative 'pristine'

module CopAudit
  # A cop commit may combine several accepted versions. The all-mode
  # transcript retains those versions even if its final check fails.
  class DeclaredSteps
    def initialize(dir)
      @dir = dir
      @repo = Queneau::Repository.new(File.join(dir, 'cop/work'))
      @cop = rows('cop', 'create')
      @all = rows('all', 'create')
      @start = @cop.first.fetch(:base)
      @tip = @repo.resolve('HEAD')
    end

    attr_reader :repo, :start, :tip

    def checked
      check_runs
      parents = steps(@cop)
      verify_parents(parents)
      selected = steps(@all)
      selected.zip(parents) do |versions, commit|
        raise 'different file versions' unless ends(versions) == ends(commit)
      end
      [selected, parents]
    end

    def settings
      @cop.first.except(:event, :mode, :base, :ruby, :prism, :rubocop, :autocorrect)
    end

    def combined(proofs)
      tree = @repo.tree(@tip)
      raise 'wrong cop tree' unless tree == @cop.last.fetch(:tree)

      all = Queneau::Repository.new(File.join(@dir, 'all/work'))
      if proofs.values.all? { |values| values.first[:status] == 'matched' }
        verify_all(all, tree, proofs)
        'verified'
      else
        verify_refusal(all, tree, proofs)
        'held'
      end
    end

    private

    def check_runs
      raise 'expected a completed cop run' unless @cop.last[:event] == 'complete' && @cop.last[:commits].positive?
      raise 'different settings' unless @cop.first == @all.first && @cop.first[:assume]&.any?
      raise 'different decisions' unless decisions(@cop) == decisions(@all)
    end

    def rows(mode, name)
      File.foreach(File.join(@dir, mode, "#{name}.jsonl")).map { |line| JSON.parse(line, symbolize_names: true) }
    end

    def decisions(log)
      log.reject { |r| r[:event] == 'complete' }.map do |row|
        row[:event] == 'step' ? row.except(:commit, :explanation) : row
      end
    end

    def steps(log)
      log.select { |row| row[:event] == 'step' }
    end

    def ends(step)
      step.fetch(:explanation).transform_values do |values|
        raise 'unmatched edit' unless values.all? { |v| v.fetch(:status) == 'matched' }
        raise 'broken chain' unless values.each_cons(2).all? { |a, b| a.fetch(:after) == b.fetch(:before) }

        [values.first.fetch(:before), values.last.fetch(:after)]
      end
    end

    def verify_parents(steps)
      parents = @repo.git('log', '--reverse', '--format=%P %H %T', "#{@start}..#{@tip}").lines.map(&:split)
      reports = rows('cop', 'verify').reverse
      raise 'incomplete history' unless [reports.size, parents.size, @cop.last[:commits]].uniq == [steps.size]

      parent = @start
      steps.zip(parents, reports).each do |step, entry, report|
        child = step.fetch(:commit)
        raise 'wrong commit' unless [parent, child, step.fetch(:tree)] == entry

        verify(report, 'cop', parent, child, step.fetch(:explanation))
        parent = child
      end
    end

    def verify(report, mode, base, commit, proofs)
      fields = settings.merge(event: 'verified', mode: mode, base: base, commit: commit)
      found = proofs.transform_values { |v| v.fetch(0).fetch(:matched_by) }
      expected = fields.merge(paths: proofs.keys.map(&:to_s).sort, matched_by: found, explanation: proofs)
      raise 'wrong verification' unless report.merge(paths: report.fetch(:paths).sort) == expected
    end

    def verify_all(all, tree, proofs)
      head = all.resolve('HEAD')
      raise 'different tree or parent' unless all.tree(head) == tree && all.resolve('HEAD^') == @start
      raise 'wrong combined proof' unless @all.last.fetch(:explanation) == proofs && @all.last.fetch(:commit) == head

      [%w[cop direct all], %w[all verify all], %w[all parents cop]].each do |dir, name, mode|
        result = rows(dir, name)
        raise 'missing endpoint' unless result.one?

        verify(result.first, mode, @start, dir == 'cop' ? @tip : head, proofs)
      end
    end

    def failure(mode, name, fields)
      line = File.open(File.join(@dir, mode, "#{name}.err"), &:readline)
      row = JSON.parse(line, symbolize_names: true)
      expected = fields.merge(event: 'verification_failed', mode: 'all', base: @start)
      raise 'wrong refusal' unless row.except(:explanation) == expected

      row.fetch(:explanation)
    end

    def verify_refusal(all, tree, proofs)
      raise 'unexpected publication' unless all.resolve('HEAD') == @start && all.git('status', '--porcelain').empty?

      first = proofs.find { |_, values| values.first[:status] == 'held' }
      raise 'unexpected non-match' unless first

      expected = [first].to_h
      raise 'different verify refusal' unless failure('cop', 'direct', commit: @tip) == expected
      raise 'different create refusal' unless failure('all', 'create', tree: tree) == expected
    end
  end

  # The CLI reports the first rejection. Check every changed file again
  # from Git blobs, without importing any proof from the creation log.
  class DeclaredHistory
    def initialize(dir, checker, laws)
      @history = DeclaredSteps.new(dir)
      @checker = File.realpath(checker)
      @laws = Queneau::Lean::Assumptions.parse(File.readlines(laws, chomp: true).join(','))
    end

    def run
      steps, parents = @history.checked
      proofs, prefixes = endpoints(parents)
      outcome = @history.combined(proofs)
      counts = steps.group_by { |step| step.fetch(:pass) }.transform_values do |items|
        grouped = items.flat_map { |step| step.fetch(:explanation).values }
        { steps: items.size, files: grouped.size, versions: grouped.sum(&:length) }
      end
      { base: @history.start, tip: @history.tip, tree: @history.repo.tree(@history.tip),
        counts: counts, all: outcome, explanation: proofs, prefixes: prefixes }
    end

    # A different checker may accept a file previously held at the tip.
    # Revisit the same prefixes. The old proofs only validate the input
    # history and select paths. No old decision enters the verifier.
    def recheck(baseline)
      _, parents = @history.checked
      refs = { base: @history.start, tip: @history.tip, tree: @history.repo.tree(@history.tip) }
      raise 'wrong history' unless baseline.slice(*refs.keys) == refs

      old = baseline.fetch(:explanation)
      raise 'wrong outcome' unless @history.combined(old) == baseline.fetch(:all)

      tracked = old.select { |_, rows| rows.fetch(0).fetch(:status) == 'held' }.keys
      proofs, prefixes = endpoints(parents, tracked)
      raise 'different inputs' unless digests(old) == digests(proofs)

      refs.merge(explanation: proofs, prefixes: prefixes)
    end

    private

    def digests(proofs)
      proofs.transform_values { |rows| rows.fetch(0).fetch_values(:before, :after) }
    end

    def endpoints(parents, tracked = [])
      Queneau::VerificationPool.open(1, lean: @checker, assume: @laws, explain: true) do |pool|
        audit = Assumptions.new(pool, pool, lean: @checker)
        expected = audit.policy.merge(lean: true, assume: @laws)
        raise 'different policy' unless @history.settings == expected

        files(parents, tracked) do |pair|
          proof = audit.decision(pool, pair) { |row| break row }
          JSON.parse(JSON.generate(proof), symbolize_names: true)
        end
      end
    end

    def changed_paths
      @history.repo.git('diff', '--no-renames', '--name-only', '-z', @history.start, @history.tip, '--').split("\0")
    end

    def files(parents, tracked, &verify)
      prefixes = {}
      proofs = changed_paths.to_h do |path|
        start = blob(@history.start, path)
        pair = SourceBenchmark::Pair.new(path, start, blob(@history.tip, path), nil)
        proof = verify.call(pair)
        if proof.fetch(:status) == 'held' || tracked.include?(path.to_sym)
          prefixes[path] = prefixes_for(parents, path, start, &verify)
          raise 'wrong last prefix' unless prefixes[path].last.fetch_values(:after, :status) ==
                                           proof.fetch_values(:after, :status)
        end
        [path.to_sym, [proof]]
      end
      [proofs, prefixes]
    end

    def blob(ref, path)
      @history.repo.git('cat-file', 'blob', "#{ref}:#{path}")
    end

    # The initial blob stays fixed even if an earlier prefix already failed.
    def prefixes_for(parents, path, start)
      parents.each_with_index.filter_map do |step, index|
        parent = step.fetch(:explanation)[path.to_sym]&.fetch(0)
        next unless parent

        pair = SourceBenchmark::Pair.new(path, start, blob(step.fetch(:commit), path), nil)
        result = yield pair
        raise 'wrong prefix' unless result.fetch(:after) == parent.fetch(:after)

        result.slice(:after, :status, :matched_by, :reason).merge(
          step: index + 1, cop: step.fetch(:cop), parent: parent.fetch(:matched_by)
        )
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  recheck = ARGV.shift if ARGV.first == '--recheck'
  abort 'Usage: ruby declared_history.rb [--recheck] HISTORIES CHECKER ASSUMPTIONS' unless ARGV.size == 3
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  audit = CopAudit::DeclaredHistory.new(*ARGV)
  if recheck
    baseline = JSON.parse(File.read(File.join(ARGV.first, 'endpoints.json')), symbolize_names: true)
    puts JSON.generate(audit.recheck(baseline))
  else
    puts JSON.generate(audit.run)
  end
end
