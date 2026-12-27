# frozen_string_literal: true

require_relative 'checker'
require_relative '../cop_audit/benchmark_sources'
require_relative '../cop_audit/bisimulation'

module FlowCheck
  # Both __LINE__ projections and every other gate use the gem's exact path.
  class Verifier < Queneau::Verifier
    def initialize(source, path, audit, **)
      @audit = audit
      super(source, path, sources: %w[ast iseq flow], **)
    end

    private

    def bytecode_comparison(candidate, parser)
      super(candidate, parser, flow: @audit)
    end
  end

  # Check every positive strong witness and count disagreement as an error.
  class Audit
    Strong = Queneau::Bytecode::Bisimulation
    Weak = CopAudit::Bisimulation::Weak

    def initialize(checker, mutate: false, output: nil)
      @checker = checker
      @mutate = mutate
      @output = output
      @stats = Hash.new(0)
    end

    def run(pairs)
      results = pairs.map do |pair|
        result = Verifier.new(pair.before, pair.path, self).compare(pair.after)
        result.matched_by || 'held'
      rescue Queneau::Unsupported
        'unsupported'
      end
      { inputs: pairs.size, decisions: results.tally, comparisons: @stats }
    end

    def match?(before, after)
      return true if before == after

      graphs = Queneau::Bytecode::ControlFlow.decode(before, after)
      return false unless graphs.is_a?(Hash)
      raise 'missing changed ISeq' if graphs.empty?

      witness = Strong.certify(graphs)
      unless witness
        reject_weak(before, after, graphs)
        return false
      end

      request = Checker.request(before, after, graphs, witness)
      raise 'Lean rejected a strong witness' unless @checker.valid?(request)

      @output&.puts(JSON.generate(request))
      @stats[:strong] += 1
      @stats[:iseqs] += graphs.size
      @stats[:pairs] += witness.sum { |_, pairs| pairs.size }
      remove_pairs(request) if @mutate
      true
    end

    private

    # A witness found only by the experimental weak search must never
    # validate against the original graphs with all jumps still present.
    def reject_weak(before, after, graphs)
      witness = Weak.certify(graphs)
      return unless witness

      request = Checker.request(before, after, graphs, witness)
      raise 'Lean accepted a weak-only witness' if @checker.valid?(request)

      @stats[:weak_rejected] += 1
    end

    def remove_pairs(request)
      witness = request.last
      witness.each_with_index do |(index, pairs), row|
        pairs.each_index do |i|
          incomplete = pairs.dup
          incomplete.delete_at(i)
          changed = witness.dup
          changed[row] = [index, incomplete]
          raise 'Lean accepted an incomplete witness' if @checker.valid?([*request.first(3), changed])

          @stats[:deletions_rejected] += 1
        end
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  flags = {}
  parser = OptionParser.new do |cli|
    cli.banner = 'Usage: ruby audit.rb [--mutate] [--witnesses=FILE] FILE.jsonl [...]'
    cli.on('--mutate', 'Delete each pair in turn and require rejection') { flags[:mutate] = true }
    cli.on('--witnesses=FILE', 'Write accepted requests for kernel replay') { |f| flags[:path] = f }
  end
  parser.parse!(ARGV)
  abort parser.to_s if ARGV.empty?
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  pairs = CopAudit::SourceBenchmark.read(ARGV)
  result = FlowCheck::Checker.open do |checker|
    run = ->(output) { FlowCheck::Audit.new(checker, mutate: flags[:mutate], output: output).run(pairs) }
    flags[:path] ? File.open(flags[:path], 'wx', 0o600, &run) : run.call(nil)
  end
  puts JSON.generate(result)
end
