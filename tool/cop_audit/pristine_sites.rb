# frozen_string_literal: true

require_relative 'pristine_pairs'

module CopAudit
  # Track only the changes newly accepted on the original files. Because
  # several earlier edits can shift a later PC, keep original PCs and
  # compare the new instructions relative to the start of their span.
  class PristineSites
    GEMS = '8a856ece31dab94e262ea4d31cb03df7b504405994b8822799b3c29f0659240a'

    def initialize(baseline, current, gems: false)
      @manifest = gems ? GEMS : PristinePairs::MANIFEST
      before, after = [baseline, current].map { |path| inputs(path) }
      @gains = after.filter_map { |id, row| gain(row) if added?(before.fetch(id), row) }
      raise 'ambiguous sites' unless @gains.map(&:last).uniq.size == @gains.size
    end

    def compare(path)
      report = JSON.parse(File.read(path), symbolize_names: true)
      raise 'expected --verify=all' unless report.fetch_values(:event, :mode) == %w[verified all]

      verified = sites(report.fetch(:explanation))
      present, missing = @gains.partition { |_, key| verified[key] == 1 }
      { candidates: @gains.size, found: present.map { |row, _| row.fetch(:cop) }.tally,
        missing: missing.map { |row, _| row.fetch(:id) } }
    end

    private

    def added?(old, row)
      raise "different input #{row[:id]}" unless old.except(:lean) == row.except(:lean)
      return false if old.fetch(:lean) == row.fetch(:lean)
      return true if old[:lean][:status] == 'held' && row[:lean][:status] == 'matched'

      raise "unexpected delta #{row[:id]}"
    end

    def sites(explanation)
      explanation.flat_map do |file, versions|
        raise 'expected single direct proof' unless versions.one? && versions.first.fetch(:status) == 'matched'

        keys(file.to_s, versions.first)
      end.tally
    end

    def inputs(path)
      records = {}
      fingerprint = File.foreach(path).map do |line|
        row = JSON.parse(line, symbolize_names: true)
        id = row.fetch(:id)
        raise "duplicate input #{id}" if records.key?(id)

        records[id] = @manifest == GEMS ? gem_input(row) : row
        JSON.generate(row.fetch_values(:id, :before, :after))
      end
      digest = Digest::SHA256.hexdigest("#{fingerprint.sort.join("\n")}\n")
      raise 'different inputs' unless digest == @manifest

      records
    end

    def gem_input(row)
      input = row.slice(:path, :id, :line, :location, :cop, :safe, :before, :after)
      input.merge(lean: row.except(*input.keys).merge(row.slice(:before, :after)))
    end

    def gain(row)
      proof = row.fetch(:lean)
      raise 'different versions' unless proof.fetch_values(:before, :after) == row.fetch_values(:before, :after)

      sites = keys(row.fetch(:path), proof)
      raise "expected one new site #{row[:id]}" unless sites.one?

      [row, sites.first]
    end

    def keys(file, version)
      proof = version.fetch(:proof)
      return [] unless proof.fetch(:kind) == 'internal' && proof[:source] == 'guards'

      proof.fetch(:paths).map do |span|
        [file, version.fetch(:before), normalize(span)]
      end
    end

    def normalize(span)
      origin = span.fetch(:pcAfter)
      result = span.except(:pcAfter)
      result[:afterOps] = span.fetch(:afterOps).map { |op| op.merge(pc: op.fetch(:pc) - origin) }
      if (store = span[:nextWrite])
        result[:nextWrite] = store.merge(pcAfter: store.fetch(:pcAfter) - origin)
      end
      result
    end
  end
end

if $PROGRAM_NAME == __FILE__
  gems = ARGV.first == '--gems'
  ARGV.shift if gems
  abort 'Usage: ruby pristine_sites.rb [--gems] BASE_PAIRS CURRENT_PAIRS VERIFY_ALL' unless ARGV.size == 3
  audit = CopAudit::PristineSites.new(*ARGV.first(2), gems: gems)
  result = audit.compare(ARGV.last)
  puts JSON.generate(result)
  exit 1 unless result.fetch(:missing).empty?
end
