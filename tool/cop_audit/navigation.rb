# frozen_string_literal: true

require_relative 'assumptions'
require_relative '../flow_check/experiments/site_inventory'
require_relative '../flow_check/mri/navigation'

module CopAudit
  # Match the fixed MRI samples byte for byte against a fresh replay.
  # Only compile the extracted inputs. Never evaluate them.
  class NavigationAudit
    def initialize(path, files)
      @path = path
      @files = files
    end

    def pairs
      replay = ModePairs.new(@path)
      @files.flat_map do |file|
        File.foreach(file).filter_map do |line|
          row = JSON.parse(line, symbolize_names: true)
          replay.replay(row)&.fetch(:all_mode, nil) if row.fetch(:cop) == 'Style/SafeNavigation'
        end
      end
    end

    def run(assume)
      kinds = Navigation.pairs.to_h { |kind, *pair| [pair, kind] }
      inputs = pairs
      missing = (kinds.keys - inputs).size
      { inputs: inputs.size, matched: kinds.size - missing, missing: missing,
        outcomes: classify(assume, kinds, inputs) }
    end

    private

    def classify(assume, kinds, inputs)
      by_kind = Hash.new { |h, k| h[k] = Hash.new(0) }
      Queneau::VerificationPool.open(1, lean: SiteInventory::CHECKER, assume: assume) do |pool|
        audit = Assumptions.new(pool, pool, lean: SiteInventory::CHECKER)
        inputs.each do |texts|
          kind = kinds.fetch(texts, :other)
          pair = SourceBenchmark::Pair.new(@path, *texts, nil)
          by_kind[kind][audit.decision(pool, pair)] += 1
        end
      end
      by_kind
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby navigation.rb LIST PATH FILE.jsonl [...]' unless ARGV.length >= 3
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  assumptions = Queneau::Lean::Assumptions.parse(ARGV.shift)
  report = CopAudit::NavigationAudit.new(ARGV.shift, ARGV).run(assumptions)
  puts JSON.pretty_generate(report)
end
