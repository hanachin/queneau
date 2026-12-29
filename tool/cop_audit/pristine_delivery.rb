# frozen_string_literal: true

require_relative 'pristine_history'

module CopAudit
  # Connect the decisions in a direct run to both histories. A step can
  # contain several selected versions, but each commit has just two ends.
  class PristineDelivery
    def initialize(mri, run, histories)
      @history = PristineHistory.new(mri).summarize(run)
      raise 'expected convergence' unless stable?

      @mri = mri
      @run = run
      @histories = histories
      @direct = rows(run, '1')
      @settings = @direct.first.except(:event, :mode, :ruby, :rubocop, :prism, :autocorrect)
    end

    def check
      cop, all = %w[cop all].map { |mode| inspect_history(mode) }
      raise 'different trees or proofs' unless cop.slice(:tree, :ends, :steps) == all.slice(:tree, :ends, :steps)

      check_files(cop.fetch(:ends))
      counts(cop, all)
    end

    private

    def counts(cop, all)
      passes = @history.fetch(:rounds).first.fetch(:passes).values
      { steps: passes.sum { |row| row[:steps] }, file_steps: passes.sum { |row| row[:files] },
        versions: passes.sum { |row| row[:versions] }, tree: cop[:tree],
        commits: [cop[:commits], all[:commits]], verified_by: cop[:ends].values.map { |v| v.first[:matched_by] }.tally }
    end

    def stable?
      @history.values_at(:mode, :state) == %w[lean stable] && @history[:rounds].size == 2 &&
        @history[:rounds].last.fetch(:passes).empty?
    end

    def rows(dir, name)
      File.foreach(File.join(dir, "#{name}.jsonl")).map { |line| JSON.parse(line, symbolize_names: true) }
    end

    def bounds(versions)
      [versions.first.fetch(:before), versions.last.fetch(:after)]
    end

    def selected(events, cop)
      events[1...-1].map do |row|
        next row unless row.fetch(:event) == 'step'

        step = row.except(:commit, :tree)
        step[:explanation] = step.fetch(:explanation).transform_values { |v| bounds(v) } if cop
        step
      end
    end

    def selection(log, mode)
      raise 'incomplete run' unless log.last.fetch(:event) == 'complete'
      raise 'different settings' unless log.first.except(:base, :mode) == @direct.first.except(:mode)
      raise 'different selection' unless selected(log, mode == 'cop') == selected(@direct, mode == 'cop')

      log.select { |row| row.fetch(:event) == 'step' }
    end

    def inspect_history(mode)
      dir = File.join(@histories, mode)
      log = rows(dir, 'create')
      start = log.first.fetch(:base)
      steps = selection(log, mode)
      commits = mode == 'cop' ? steps : [log.last]
      raise 'missing commit' unless log.last.fetch(:commits) == commits.size && commits.any?

      check_git(dir, start, commits)
      ends = check_proofs(dir, mode, start, commits)
      { tree: log.last.fetch(:tree), commits: commits.size, ends: ends, steps: steps.map { |s| s.fetch(:tree) } }
    end

    def check_git(dir, start, commits)
      work = File.join(dir, 'work')
      text, error, status = Open3.capture3('git', '-C', work, 'log', '--reverse', '--format=%P %H %T', "#{start}..HEAD")
      raise error unless status.success?

      expected = commits.map do |row|
        line = [start, *row.fetch_values(:commit, :tree)]
        start = row.fetch(:commit)
        line
      end
      raise 'different git history' unless text.lines.map(&:split) == expected
    end

    def check_proofs(dir, mode, start, commits)
      verified = rows(dir, 'verify').reverse
      raise 'missing parent' unless verified.size == commits.size

      parent = start
      commits.zip(verified) do |step, report|
        verify(report, mode, parent, step.fetch(:commit))
        raise 'different proof' unless report.fetch(:explanation) == step.fetch(:explanation)

        parent = step.fetch(:commit)
      end
      other = rows(dir, mode == 'cop' ? 'direct' : 'parents')
      raise 'missing endpoint' unless other.one?

      verify(other.first, mode == 'cop' ? 'all' : 'cop', start, parent)
      other.first.fetch(:explanation)
    end

    def verify(row, mode, base, head)
      expected = @settings.merge(event: 'verified', mode: mode, base: base, commit: head)
      raise 'different verification' unless row.except(:explanation, :paths, :matched_by) == expected

      proofs = row.fetch(:explanation)
      raise 'missing path' unless proofs.keys.map(&:to_s).sort == row.fetch(:paths).sort
      raise 'indirect proof' unless proofs.values.all? { |v| v.one? && v.first.fetch(:status) == 'matched' }

      sources = proofs.transform_values { |v| v.first.fetch(:matched_by) }
      raise 'different source' unless sources == row.fetch(:matched_by)
    end

    def check_files(proofs)
      pairs = Dir.glob('lib/*.rb', base: @mri).to_h do |path|
        before = Digest::SHA256.file(File.join(@mri, path)).hexdigest
        after = Digest::SHA256.file(File.join(@run, '1', File.basename(path))).hexdigest
        [path.to_sym, [before, after]]
      end
      changed = pairs.reject { |_, (left, right)| left == right }
      raise 'different endpoints' unless proofs.transform_values { |v| bounds(v) } == changed
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby pristine_delivery.rb MRI_SOURCE EXPLAINED_RUN HISTORIES' unless ARGV.size == 3
  puts JSON.generate(CopAudit::PristineDelivery.new(*ARGV).check)
end
