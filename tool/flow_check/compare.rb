# frozen_string_literal: true

require_relative '../cop_audit/benchmark_sources'

# Replay real edits through the same verifier and Ractor bridge as --lean.
# Fail on any disagreement, even if total acceptance counts are equal.
module FlowCheck
  # Compare each policy on the same ordered input pairs.
  class Compare
    def initialize(pairs)
      @pairs = pairs
      options = Queneau::ComparisonOptions.new
      parser = OptionParser.new
      options.register(parser)
      parser.parse(['--lean'])
      @policy = options.policy
    end

    def run(jobs)
      baseline = measure(jobs, {}, nil)
      exact = measure(jobs, @policy.merge(sources: %w[iseq]), nil)
      ruby = measure(jobs, @policy, nil)
      lean = measure(jobs, @policy, true)
      raise 'Lean and Ruby disagree' unless ruby == lean

      puts JSON.generate(gained: (lean - baseline).size, lost: (baseline - lean).size,
                         beyond_exact: (lean - exact).size)
    end

    # Require guard-only and ordered checking to accept the same pairs.
    def guard_matrix(jobs)
      reports = first_matches(jobs)
      direct = measure(jobs, @policy.merge(sources: %w[guards]), true)
      raise 'Guard policies disagree' unless direct == reports.each_index.select { |i| reports[i] }

      [true, false].each do |safe|
        indices = reports.each_index.select { |i| @pairs[i].safe == safe }
        hits = indices.select { |i| reports[i] == 'prism_guards' }
        puts JSON.generate(safe: safe, total: indices.size, matched_by: reports.values_at(*indices).compact.tally,
                           additional_pairs: hits.map(&:succ))
      end
    end

    # Compare the exact path independently for every metadata setting.
    def exact_matrix(jobs)
      [false, true].repeated_permutation(2) do |nodes, events|
        settings = { compare_node_ids: nodes, compare_trace_events: events }
        policy = @policy.merge(settings, sources: %w[iseq])
        expected, actual = [nil, true].map do |lean|
          Queneau::VerificationPool.open(jobs, lean: lean) { |pool| compare(pool, policy) }
        end
        differences = expected.each_index.reject { |i| expected[i] == actual[i] }
        puts JSON.generate(**settings, total: actual.size, accepted: actual.count(nil), differences: differences.size)
        raise "different verdict for pair #{differences.first + 1}" unless differences.empty?
      end
    end

    private

    def first_matches(jobs)
      policy = @policy.merge(sources: %w[iseq flow guards])
      Queneau::VerificationPool.open(jobs, lean: true) do |pool|
        pool.map(@pairs) do |pair, worker|
          worker.verifier(pair.before, pair.path, **policy).compare(pair.after).matched_by
        rescue Queneau::Unsupported
          nil
        end
      end
    end

    def compare(pool, policy)
      pool.map(@pairs) do |pair, worker|
        worker.verifier(pair.before, pair.path, **policy).compare(pair.after).reason
      rescue Queneau::Unsupported
        'unsupported'
      end
    end

    def measure(jobs, policy, lean)
      start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      Queneau::VerificationPool.open(jobs, lean: lean) do |pool|
        results = compare(pool, policy)
        pool.finish!
        elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - start
        matches = results.each_index.select { |i| results[i].nil? }
        puts JSON.generate(seconds: elapsed.round(3), total: @pairs.size, sources: policy[:sources],
                           accepted: matches.size, safe: matches.map { |i| @pairs[i].safe }.tally,
                           **pool.stats)
        matches
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  matrix = ARGV.delete('--matrix')
  guards = ARGV.delete('--guards')
  abort 'Usage: ruby compare.rb [--matrix | --guards] FILE.jsonl [...]' if ARGV.empty? || (matrix && guards)
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  comparison = FlowCheck::Compare.new(CopAudit::SourceBenchmark.read(ARGV))
  jobs = Integer(ENV.fetch('JOBS', '1'))
  if guards
    comparison.guard_matrix(jobs)
  elsif matrix
    comparison.exact_matrix(jobs)
  else
    comparison.run(jobs)
  end
end
