# frozen_string_literal: true

require_relative 'benchmark_sources'

module CopAudit
  # Recheck the same edits under each policy. Compute gains and losses per
  # pair before counting: the same total can hide different accepted edits.
  class Policies
    FLOW = { sources: %w[ast iseq flow] }.freeze
    NAMES = { compare_local_variable_names: true }.freeze
    LINES = { compare_line_numbers: true }.freeze
    ALL = Queneau::ComparisonOptions::CHECKS.to_h { |key| [:"compare_#{key.tr('-', '_')}", true] }.freeze
    POLICIES = {
      default: {}, ast: { sources: %w[ast] }, iseq: { sources: %w[iseq] }, flow_added: FLOW,
      names: NAMES, lines: LINES, names_lines: NAMES.merge(LINES), names_lines_flow: NAMES.merge(LINES, FLOW),
      all_checks: ALL, ignore_vcall: { compare_vcall: false }
    }.freeze

    def initialize(pairs)
      raise ArgumentError, 'no input pairs' if pairs.empty?

      @pairs = pairs
    end

    def run
      baseline = matches({})
      POLICIES.map do |name, options|
        current = name == :default ? baseline : matches(options)
        { policy: name, options: options, total: @pairs.size, accepted: current.size,
          safe: current.count { |i| @pairs[i].safe == true }, unsafe: current.count { |i| @pairs[i].safe == false },
          added: (current - baseline).size, removed: (baseline - current).size }
      end
    end

    def matches(options)
      @pairs.each_index.select do |i|
        pair = @pairs[i]
        Queneau::Verifier.new(pair.before, pair.path, **options).compare(pair.after).matched_by
      rescue Queneau::Unsupported
        false
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby policies.rb FILE.jsonl [...]' if ARGV.empty?
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  pairs = CopAudit::SourceBenchmark.read(ARGV)
  CopAudit::Policies.new(pairs).run.each { |row| puts JSON.generate(row) }
end
