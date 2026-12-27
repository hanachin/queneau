# frozen_string_literal: true

require_relative '../../lib/queneau'

# Reconstruct individual corrections from an unchanged --preview run. One
# decision can cover many offenses with different reasons for rejection.
module CopAudit
  # The log must be produced with the current contents and configuration.
  class Remaining
    def initialize
      @inspector = Queneau::Inspector.new([])
      @paths = @inspector.targets.to_set
    end

    def extract(log, output, batch: false)
      records = File.readlines(log).map { |line| JSON.parse(line, symbolize_names: true) }
      unless records.first&.values_at(:event, :mode) == %w[start preview] &&
             records.last&.values_at(:event, :changed, :steps) == ['complete', 0, 0]
        raise ArgumentError, 'expected a complete --preview with zero changes'
      end

      records.each do |row|
        write_offenses(row, output, batch) if row[:event] == 'decision'
      end
    end

    private

    def corrections(row)
      path, cop = row.values_at(:path, :cop)
      raise ArgumentError, "not a target: #{path}" unless @paths.include?(path)

      source = File.read(path)
      corrected, fixes = @inspector.send(:investigate, path, source, [cop])
      unless fixes.length == row.fetch(:pending) && fixes.all? { |fix| fix.cop_name == cop }
        raise ArgumentError, "different corrections for #{cop} in #{path}"
      end

      [source, corrected, fixes]
    end

    def write_offenses(row, output, batch)
      path, cop = row.values_at(:path, :cop)
      source, corrected, fixes = corrections(row)
      if batch
        raise ArgumentError, "missing batch for #{cop} in #{path}" unless corrected

        return output.puts JSON.generate(path: path, cop: cop, safe: fixes.all?(&:correction_safe),
                                         count: fixes.size, versions: [source, corrected])
      end

      fixes.each_with_index do |fix, i|
        output.puts JSON.generate(id: path, number: i + 1, path: path, cop: cop, safe: fix.correction_safe,
                                  line: fix.line, column: fix.column + 1, versions: [source, fix.corrector.rewrite])
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  batch = ARGV.delete('--batch')
  abort 'Usage: ruby remaining.rb [--batch] PREVIEW.jsonl' unless ARGV.one?
  CopAudit::Remaining.new.extract(ARGV.first, $stdout, batch: batch)
end
