# frozen_string_literal: true

require_relative 'assumptions'
require_relative '../flow_check/experiments/site_inventory'

module CopAudit
  # Record one witness per distinct correction. Share the result when
  # -a and -A produced the same bytes. Recheck smaller sets through the
  # normal Ruby and Lean code path, not by editing the proof report.
  class EntryReport
    MODES = %i[safe_mode all_mode].freeze
    EXHAUSTIVE = 8
    VARIANTS = { 'truthy' => %w[non-false non-nil], 'pure' => %w[unobserved-repeat],
                 'utf8' => %w[string] }.freeze

    def initialize(assume)
      @assume = assume.uniq
      @summary = MODES.to_h { |mode| [mode, { pairs: 0, baseline: 0, accepted: 0 }] }
      @cases = []
    end

    def run(files, path)
      Assumptions.open(lean: SiteInventory::CHECKER, assume: @assume) do |audit|
        audit.each_mode(files, path) { |row, versions| collect(row, versions) }
        inventory
        recheck(audit)
      end
      result
    end

    private

    def collect(row, versions)
      changes = MODES.select { |mode| row[mode] && added?(mode, row.fetch(mode)) }
      changes.group_by { |mode| versions.fetch(mode) }.each do |texts, modes|
        pair = SourceBenchmark::Pair.new(row.fetch(:path), *texts, nil)
        result = row.slice(:id, :cop, :line, :number)
        @cases << result.merge(modes: modes, pair: pair, matched_by: row.fetch(modes.first).fetch(:after))
      end
    end

    def added?(mode, decision)
      counts = @summary.fetch(mode)
      counts[:pairs] += 1
      before = decision.fetch(:before).start_with?('prism_')
      after = decision.fetch(:after).start_with?('prism_')
      counts[:baseline] += 1 if before
      counts[:accepted] += 1 if after
      after && !before
    end

    def inventory
      SiteInventory.inspect_pairs(@assume) do |batch|
        @cases.each do |item|
          pair = item.fetch(:pair)
          batch.add(pair.path, item) { |side| side.zero? ? pair.before : pair.after }
        end
      end
    end

    def requirements(item)
      names = item.fetch(:bodies).flat_map do |body|
        (body.fetch(:on_each_visit) + body.fetch(:frame_conditions, [])).flat_map { |site| site.fetch(:requires) }
      end
      extra = names - @assume
      raise "undeclared dependencies: #{extra.uniq.inspect}" if extra.any?

      @assume & names
    end

    # The empty set is the unsuccessful baseline. Never count invalid
    # combinations (e.g. number:x without numeric-predicates) as failures.
    def trials(item)
      laws = item[:dependencies] = requirements(item)
      item[:trials] = []
      item[:exhaustive] = laws.size <= EXHAUSTIVE
      first = item[:exhaustive] ? 1 : laws.size - 1
      first.upto(laws.size) do |count|
        laws.combination(count) do |subset|
          if valid?(subset)
            yield subset
          else
            item[:trials] << { assume: subset, invalid: true }
          end
        end
      end
    end

    def valid?(subset)
      Queneau::Lean::Assumptions.validate(subset)
      true
    rescue Queneau::Error
      false
    end

    # Change one declaration at a time. A successful replay is evidence
    # for the new witness only. It does not prove a general implication.
    def alternatives(laws)
      laws.each_with_index do |law, index|
        kind, _, name = law.partition(':')
        VARIANTS.fetch(kind, []).each do |alternative|
          replacement = "#{alternative}:#{name}"
          next if laws.include?(replacement) || !Queneau::Lean::Assumptions.named?(replacement)

          other = laws.dup
          other[index] = replacement
          yield other if valid?(other)
        end
      end
    end

    def trial_groups
      groups = Hash.new { |h, k| h[k] = [] }
      @cases.each do |item|
        next unless item[:bodies]

        trials(item) { |subset| groups[subset] << item }
        alternatives(item[:dependencies]) { |other| groups[other] << item }
      end
      groups
    end

    def recheck(audit)
      trial_groups.each do |subset, cases|
        Queneau::VerificationPool.open(1, lean: SiteInventory::CHECKER, assume: subset) do |pool|
          cases.each do |item|
            pair = item.fetch(:pair)
            item[:selection] = audit.select(pool, pair, item[:cop]) if subset == item[:dependencies]
            decision = audit.decision(pool, pair)
            item[:trials] << { assume: subset, decision: decision }
          end
        end
      end
    end

    def summarize(item)
      item.delete(:pair)
      return unless item[:trials]

      accepted = item[:trials].filter_map do |trial|
        trial[:assume] if trial[:decision]&.start_with?('prism_')
      end
      item[:sufficient] = accepted.include?(item[:dependencies])
      accepted.delete(item[:dependencies])
      item[:smaller], item[:alternatives] = accepted.partition { |subset| (subset - item[:dependencies]).empty? }
    end

    def counts_for(changes)
      { added: changes.size,
        with_entries: changes.count { |item| item[:file_entry] },
        reproduced: changes.count { |item| item.dig(:selection, :reproduced) },
        sufficient: changes.count { |item| item[:sufficient] },
        smaller_sufficient: changes.count { |item| item[:smaller]&.any? },
        with_alternative: changes.count { |item| item[:alternatives]&.any? } }
    end

    def result
      @cases.each { |item| summarize(item) }
      @summary.each do |mode, counts|
        changes = @cases.select { |item| item[:modes].include?(mode) }
        counts.merge!(counts_for(changes))
      end
      { assume: @assume, summary: @summary, changes: @cases }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby entry_report.rb ASSUMPTIONS VIRTUAL_PATH FILE.jsonl [...]' if ARGV.size < 3
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  args = Queneau::Lean::Assumptions.parse(ARGV.shift)
  path = ARGV.shift
  puts JSON.generate(CopAudit::EntryReport.new(args).run(ARGV, path))
end
