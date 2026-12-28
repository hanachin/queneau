# frozen_string_literal: true

module Queneau
  # Rebuild the cop-to-path index after each pass. A later cop can expose
  # another correction for a cop that has already run.
  class Runner
    def initialize(work, options, pool:, &report)
      @work = work
      @pool = pool
      @options = options
      @report = report
      @verification = options.fetch(:verification)
      @skipped = Set.new
      @steps = 0
    end

    def run
      output = @work.open do
        @report.call(event: 'start', **@work.origin, ruby: RUBY_DESCRIPTION, prism: Ruby::Prism::VERSION,
                     rubocop: RuboCop::Version::STRING, autocorrect: '-A', **@verification, **@pool.mode)
        inspector = Inspector.new(@options.fetch(:only))
        @paths = @work.targets(inspector)
        @seen = Set[@work.state]
        InspectionWorker.open(inspector, [@options[:jobs], @paths.size].min) do |inspectors|
          @inspectors = inspectors
          converge
        end
      end
      @report.call(event: 'complete', files: @paths.size, skipped: @skipped.size, steps: @steps,
                   passes: @pass, **@work.summary, **@pool.stats)
      output
    end

    private

    def converge
      @pass = 0
      loop do
        @pass += 1
        previous = @steps
        discover.sort.each { |cop, paths| apply(cop, paths) }
        break if previous == @steps
        raise Error, "exceeded --max-passes #{@pass}" if @pass >= @options.fetch(:max_passes)
      end
    end

    def discover
      plan = Hash.new { |hash, cop| hash[cop] = [] }
      results = @pool.map(@paths.reject { |path| @skipped.include?(path) }) do |path, worker, index|
        text = @work.read(path)
        worker.parse(text, path)
        [path, @inspectors.fetch(index).discover(path, text)]
      rescue Unsupported => e
        [path, nil, e.message]
      end
      results.each do |path, cops, reason|
        if cops
          cops.each { |cop| plan[cop] << path }
        else
          skip(path, reason)
        end
      end
      plan
    end

    def skip(path, reason)
      @skipped << path
      trace = Explanation.skipped(reason) if @pool.explainer
      @report.call(event: 'skipped', path: path, reason: reason, **Explanation.fields(trace))
    end

    def selections(cop, paths)
      @pool.map(paths.lazy) do |path, worker, index|
        selector = Selector.new(@inspectors.fetch(index), @options.fetch(:max_attempts),
                                explain: @pool.explainer, **@verification)
        [path, selector.select(path, @work.read(path), cop, worker: worker)]
      end
    end

    def select_edits(cop, paths)
      edits = {}
      unsafe_files = []
      selections(cop, paths).each do |path, result|
        next if result.status == 'unchanged'

        @report.call(event: 'decision', pass: @pass, cop: cop, path: path, status: result.status,
                     unsafe: result.unsafe, pending: result.pending, attempts: result.attempts,
                     reason: result.reason, matched_by: result.matched_by, **Explanation.fields(result.explanation))
        next unless result.text

        edits[path] = result.versions
        unsafe_files << path if result.unsafe
      end
      [edits, unsafe_files]
    end

    def apply(cop, paths)
      edits, unsafe_files = select_edits(cop, paths)
      return if edits.empty?

      @work.stage(edits)
      raise Error, "tree cycle after #{cop}" unless @seen.add?(@work.state)

      details = @work.record(cop, edits.size, unsafe_files)
      @steps += 1
      @report.call(event: 'step', pass: @pass, cop: cop, files: edits.size, unsafe_files: unsafe_files.size, **details)
    end
  end
end
