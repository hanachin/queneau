# frozen_string_literal: true

require_relative 'named_trials'
require_relative '../flow_check/experiments/site_inventory'

module CopAudit
  # Diagnostic for singleton edits. A retained numeric producer and
  # exception lookup can precede the changed PC range. For repeated reads
  # keep both inputs, including the one absent in the corrected version.
  class NamedReads
    REPEATED = Queneau::Lean::Assumptions::MODES.fetch('repeated-read')

    def initialize(site)
      @site = site
      @names = site.fetch(:requires).grep(/:/)
      raise 'no named inputs' if @names.empty?
    end

    def both(operands)
      raise 'expected both versions' unless operands.size == 2

      operands.zip(%i[before after]).map do |side, key|
        uses = @names.to_h do |term|
          reads = select(side.fetch(:reads), key, term)
          expected = key == :before && @site[:rule] == REPEATED && term.start_with?('non-false:local:') ? 2 : 1
          raise "unresolved #{term} on #{key}" unless reads.size == expected

          [term, reads]
        end
        side.except(:reads).merge(uses: uses)
      end
    end

    private

    def select(reads, key, term)
      start, stop = @site.fetch(key)
      numeric = @site[:numeric_source]
      start = numeric.fetch(:pc) if numeric && !numeric[:reversed]
      start = @site.dig(:exception_source, :lookup_pc) if @site[:exception_source]
      type, _, name = term.partition(':')
      names = type == 'global-alias' ? name.split(/:(?=\$)/) : [name.delete_prefix('local:')]
      reads.select { |op| (start...stop).cover?(op.fetch(:pc)) && names.include?(op.fetch(:name)) }
    end
  end

  # A second decoding of the complete pair in the development reporter.
  # Do not infer anything from line numbers, or select a different site
  # with the same spelling. Only single-site corrections are in this audit.
  class NamedSources
    def initialize(input, basic, named)
      @trials = NamedTrials.new(SiteInventory::CHECKER, input, basic, named)
      @reports = Hash.new { |batches, laws| batches[laws] = [] }
    end

    def run(&)
      records = []
      @trials.run do |item, pair|
        records << item
        request(pair, item.fetch(:selected), @trials.full)
        item.fetch(:trials).each do |trial|
          request(pair, trial, @trials.full - trial.fetch(:removed)) if trial[:status] == 'matched'
        end
      end
      @reports.each { |laws, requests| decode(laws, requests) }
      records.each(&)
    end

    private

    def request(pair, result, laws)
      @reports[laws] << [pair, result, result.slice(:matched_by)]
    end

    def decode(laws, requests)
      SiteInventory.inspect_pairs(laws, operands: true) do |batch|
        requests.each do |pair, _, report|
          batch.add(pair.path, report) { |side| side.zero? ? pair.before : pair.after }
        end
      end

      requests.each do |_, result, report|
        proof = result.fetch(:proof)
        sites = proof.fetch(:sites)
        raise 'expected one changed interval' unless sites.size == 1

        body = checked_body(report, sites.first)
        result[:operands] = NamedReads.new(sites.first).both(body.fetch(:operands))
      end
    end

    def checked_body(report, site)
      bodies = report.fetch(:bodies)
      matches = bodies.select { |body| body.fetch(:index) == site.fetch(:record) }
      copy = site.except(:record, :omission).merge(rule: SiteInventory::KINDS.fetch(site.fetch(:rule)))
      raise 'different inventory' unless matches.size == 1 && bodies.flat_map { |b| b.fetch(:on_each_visit) } == [copy]

      matches.first
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby named_sources.rb INPUT BASIC_RECORD NAMED_RECORD' unless ARGV.size == 3
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  CopAudit::NamedSources.new(*ARGV).run { |row| puts JSON.generate(row) }
end
