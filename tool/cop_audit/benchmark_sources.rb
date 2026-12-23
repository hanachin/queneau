# frozen_string_literal: true

require_relative '../../lib/queneau'

module CopAudit
  # Benchmark the production verifier on identical, preloaded source pairs.
  # Retain outcomes per pair to catch order-dependent changes in acceptance.
  class SourceBenchmark
    Pair = Data.define(:path, :before, :after, :safe)

    def self.read(files)
      seen = Set.new
      files.flat_map do |file|
        File.foreach(file).filter_map do |line|
          row = JSON.parse(line, symbolize_names: true)
          versions = row[:versions] || row.fetch(:versions_b64).map { |v| v.unpack1('m0').force_encoding('UTF-8') }
          pair = Pair.new(row.fetch(:path, 'example.rb'), versions.first, versions.last, row[:safe])
          pair if row[:path] || seen.add?([row.fetch(:cop), pair])
        end
      end
    end

    def initialize(pairs)
      raise ArgumentError, 'no input pairs' if pairs.empty?

      @pairs = pairs
      @matches = {}
    end

    def run(rounds: 3, seed: 12_345)
      random = Random.new(seed)
      configurations = orders(Queneau::Verifier::SOURCES).product(orders(Queneau::Verifier::PARSERS))
      configurations.each { |sources, parsers| compare(@pairs.first(8), sources, parsers) }
      rounds.times do |round|
        configurations.shuffle(random: random).each do |sources, parsers|
          yield measure(round + 1, sources, parsers)
        end
      end
      verify_order!
    end

    private

    def orders(names)
      (1..names.size).flat_map { |size| names.permutation(size).to_a }
    end

    def compare(pairs, sources, parsers)
      pairs.map do |pair|
        verifier = Queneau::Verifier.new(pair.before, pair.path, sources: sources, parsers: parsers)
        verifier.compare(pair.after).matched_by
      rescue Queneau::Unsupported
        nil
      end
    end

    def measure(round, sources, parsers)
      GC.start
      start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      results = compare(@pairs, sources, parsers)
      elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - start

      previous = @matches[[sources, parsers]] ||= results
      raise 'inconsistent results between rounds' unless previous == results

      { round: round, sources: sources, parsers: parsers, seconds: elapsed, total: @pairs.size,
        accepted: results.compact.size, matches: results.compact.tally,
        safe: accepted_count(results, true), unsafe: accepted_count(results, false) }
    end

    def accepted_count(results, safe)
      results.each_index.count { |index| results[index] && @pairs[index].safe == safe }
    end

    def verify_order!
      @matches.each do |(sources, parsers), actual|
        singles = sources.product(parsers).map { |source, parser| @matches.fetch([[source], [parser]]) }
        actual.each_with_index do |match, index|
          expected = singles.find { |results| results[index] }&.at(index)
          next if match == expected

          raise "unexpected match for pair #{index + 1} with #{sources} and #{parsers}"
        end
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby benchmark_sources.rb FILE.jsonl [...]' if ARGV.empty?
  $VERBOSE = nil
  $stdout.sync = true
  Queneau::Bytecode.check!
  benchmark = CopAudit::SourceBenchmark.new(CopAudit::SourceBenchmark.read(ARGV))
  benchmark.run { |row| puts JSON.generate(row) }
end
