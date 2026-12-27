# frozen_string_literal: true

require_relative 'replay'
require_relative 'benchmark_sources'

module CopAudit
  # Replay with one fixed config so -a and -A are measured independently of
  # the metadata and local overrides of the example that supplied the input.
  class ModePairs < Replay
    def replay(row)
      super
    rescue RuboCop::OptionArgumentError, RuboCop::Warning => e
      { cop: row[:cop], error: e.message }
    end

    private

    def compare(source, corrected)
      [source, corrected] unless source == corrected
    end
  end

  # Compare the same versions under two production policies. Keep every
  # outcome so a lost match cannot disappear into an aggregate delta.
  class Assumptions
    def self.run(files, output, lean: nil, replay: nil, assume: %w[string-conversion])
      self.open(lean: lean, assume: assume) do |audit|
        replay ? audit.modes(files, output, replay) : audit.pairs(files, output)
      end
    end

    def self.open(lean:, assume:)
      Queneau::VerificationPool.open(1, lean: lean) do |baseline|
        Queneau::VerificationPool.open(1, lean: lean, assume: assume) do |assumed|
          yield new(baseline, assumed, lean: lean)
        end
      end
    end

    def initialize(baseline, assumed, lean:)
      @baseline = baseline
      @assumed = assumed
      options = Queneau::ComparisonOptions.new
      parser = OptionParser.new
      options.register(parser)
      parser.parse(%w[--lean --sources=iseq,flow,guards]) if lean
      @policy = options.policy
    end

    def pairs(files, output)
      SourceBenchmark.each_pair(files) do |pair, row|
        output.puts JSON.generate(row.slice(:id, :cop, :line).merge(safe: pair.safe, **compare(pair)))
      end
    end

    def modes(files, output, path)
      each_mode(files, path) { |row, _| output.puts JSON.generate(row) }
    end

    def each_mode(files, path)
      audit = ModePairs.new(path)
      files.each do |file|
        File.foreach(file) do |line|
          row = audit.replay(JSON.parse(line, symbolize_names: true))
          next unless row

          versions = row.slice(:safe_mode, :all_mode)
          row[:safe_mode] = evaluate(row[:safe_mode], path) if row[:safe_mode]
          if row[:all_mode]
            row[:all_mode] = row[:same_output] ? row[:safe_mode] : evaluate(row[:all_mode], path)
          end
          yield row, versions
        end
      end
    end

    private

    def evaluate(versions, path)
      compare(SourceBenchmark::Pair.new(path, *versions, nil))
    end

    def compare(pair)
      before = decision(@baseline, pair)
      after = decision(@assumed, pair)
      raise "lost match: #{before}" if before.start_with?('prism_') && before != after

      { before: before, after: after }
    end

    public

    # Use the same cop and config as the original run, with exactly the
    # declarations referenced by its proof. A single investigation can
    # produce a different result from the fully corrected source.
    def select(pool, pair, cop)
      @inspector ||= Queneau::Inspector.new([])
      selector = Queneau::Selector.new(@inspector, 4096, **@policy)
      pool.map([pair]) do |item, worker|
        result = selector.select(item.path, item.before, cop, worker: worker)
        { reproduced: result.text == item.after, status: result.status,
          attempts: result.attempts, accepted: result.versions.size - 1 }
      end.first
    end

    def decision(pool, pair)
      pool.map([pair]) do |item, worker|
        result = worker.verifier(item.before, item.path, **@policy).compare(item.after)
        result.matched_by || result.reason
      rescue Queneau::Unsupported, SyntaxError
        'unsupported'
      end.first
    end
  end
end

if $PROGRAM_NAME == __FILE__
  options = {}
  parser = OptionParser.new do |cli|
    cli.banner = 'Usage: ruby assumptions.rb [--lean] [--assume LIST] [--replay PATH] FILE.jsonl [...]'
    cli.on('--lean') { options[:lean] = true }
    cli.on('--assume LIST') { |list| options[:assume] = Queneau::Lean::Assumptions.parse(list) }
    cli.on('--replay PATH') { |path| options[:replay] = path }
  end
  parser.parse!(ARGV)
  abort parser.to_s if ARGV.empty?
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  CopAudit::Assumptions.run(ARGV, $stdout, **options)
end
