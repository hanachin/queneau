# frozen_string_literal: true

require_relative 'matrix'

module CopAudit
  # Include registered autocorrectors with no source pairs, and extensions
  # observed in the input even when they are absent from this bundle.
  class Report
    def initialize(rows)
      @by_cop = rows.group_by { |row| row.fetch(:cop) }
    end

    def write(output)
      registered = RuboCop::Cop::Registry.all.select(&:support_autocorrect?).map(&:cop_name)
      (registered | @by_cop.keys).sort.each do |cop|
        rows = @by_cop.fetch(cop, [])
        output.puts JSON.generate(cop: cop, **counts(rows))
      end
    end

    private

    def counts(rows)
      accepted = rows.select { |row| row[:status] == 'accepted' }
      safe = accepted.count { |row| row.fetch(:safe) }
      { total: rows.size, accepted: accepted.size, safe_accepted: safe, unsafe_accepted: accepted.size - safe,
        held: rows.count { |row| row[:status] == 'held' },
        unsupported: rows.count { |row| row[:status] == 'unsupported' },
        categories: rows.map { |row| row.fetch(:category) }.tally,
        blocked_by: accepted.flat_map { |row| row.fetch(:blocked) }.tally,
        alternatives: alternatives(rows) }
    end

    def alternatives(rows)
      %i[vcall unoptimized without_comments desugared].to_h { |key| [key, rows.count { |row| row[key] }] }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  rows = File.foreach(ARGV.fetch(0)).map { |line| JSON.parse(line, symbolize_names: true) }
  CopAudit::Report.new(rows).write($stdout)
end
