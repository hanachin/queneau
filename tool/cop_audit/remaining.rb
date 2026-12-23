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

    def extract(log, output)
      records = File.readlines(log).map { |line| JSON.parse(line, symbolize_names: true) }
      unless records.first&.values_at(:event, :mode) == %w[start preview] &&
             records.last&.values_at(:event, :changed, :steps) == ['complete', 0, 0]
        raise ArgumentError, 'expected a complete --preview with zero changes'
      end

      records.each do |row|
        write_offenses(row, output) if row[:event] == 'decision'
      end
    end

    private

    def write_offenses(row, output)
      path, cop = row.values_at(:path, :cop)
      raise ArgumentError, "not a target: #{path}" unless @paths.include?(path)

      source = File.read(path)
      _, fixes = @inspector.send(:investigate, path, source, [cop])
      unless fixes.length == row.fetch(:pending) && fixes.all? { |fix| fix.cop_name == cop }
        raise ArgumentError, "different corrections for #{cop} in #{path}"
      end

      fixes.each_with_index do |fix, i|
        output.puts JSON.generate(id: path, number: i + 1, path: path, cop: cop, safe: fix.correction_safe,
                                  line: fix.line, column: fix.column + 1, versions: [source, fix.corrector.rewrite])
      end
    end
  end
end

CopAudit::Remaining.new.extract(ARGV.fetch(0), $stdout) if $PROGRAM_NAME == __FILE__
