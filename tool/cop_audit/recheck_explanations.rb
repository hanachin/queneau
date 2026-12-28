# frozen_string_literal: true

require_relative 'assumptions'

module CopAudit
  # Replay the sufficient subsets reported by assumptions.rb --lean --explain.
  # The reports select examples. Only a new comparison can establish a match.
  class RecheckExplanations
    def initialize(binary)
      @binary = binary
      @groups = Hash.new { |hash, args| hash[args] = [] }
    end

    def read(input, report)
      File.open(report) do |results|
        SourceBenchmark.each_pair([input]) do |pair, example|
          row = JSON.parse(results.readline, symbolize_names: true)
          keys = %i[id cop line]
          raise 'report row does not match input' unless row.values_at(*keys) == example.values_at(*keys)

          add(pair, row) if row[:before] != row[:after] && row[:after].start_with?('prism_')
        end
        raise 'extra report rows' unless results.eof?
      end
    end

    def run
      @groups.each { |args, entries| recheck(args, entries) }
      { sets: @groups.size, comparisons: @groups.values.sum(&:size) }
    end

    private

    def add(pair, row)
      expected = Queneau::Lean::Inputs.identify(pair.path, pair.before, pair.after)
      step = row.fetch(:explanation).fetch(:after)
      unless step[:status] == 'matched' && step[:matched_by] == row[:after] &&
             step.values_at(:before, :after) == [expected.before, expected.after]
        raise 'wrong comparison in explanation'
      end

      proof = step.fetch(:proof)
      raise 'missing conditional explanation' unless proof[:kind] == 'conditional' && proof.fetch(:assume).any?

      @groups[proof[:assume]] << [pair, row[:after], row[:id]]
    end

    def recheck(args, entries)
      comparison = Queneau::ComparisonOptions.new
      parser = OptionParser.new
      comparison.register(parser)
      parser.parse(['--lean', '--sources=iseq,flow,guards', "--assume=#{args.join(',')}"])
      policy = comparison.policy
      Queneau::VerificationPool.open(1, lean: @binary, assume: comparison.assume) do |pool|
        pool.map(entries) do |(pair, match, id), worker|
          verdict = worker.verifier(pair.before, pair.path, **policy).compare(pair.after)
          next if verdict.matched_by == match

          raise "#{id}: expected #{match}, got #{verdict.matched_by || verdict.reason} with #{args.inspect}"
        end
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  $VERBOSE = nil
  checker = ARGV.shift
  abort 'Usage: recheck_explanations.rb CHECKER INPUT REPORT [INPUT REPORT ...]' if ARGV.empty? || ARGV.size.odd?
  audit = CopAudit::RecheckExplanations.new(checker)
  ARGV.each_slice(2) { |paths| audit.read(*paths) }
  puts JSON.generate(audit.run)
end
