# frozen_string_literal: true

require_relative 'bisimulation'

module CopAudit
  # Record which subsets suffice for each input, without changing the CLI
  # verifier. Both a batch and its individual edits can be measured.
  class FlowAudit
    def initialize(bisimulation: false)
      @bisimulation = bisimulation
      @seen = Set.new
    end

    def read(files, output)
      files.each do |file|
        File.foreach(file).with_index(1) do |line, index|
          row = analyze(JSON.parse(line, symbolize_names: true))
          output.puts JSON.generate(row.merge(file: File.basename(file), row: index)) if row
        end
      end
    end

    def analyze(row)
      versions = row[:versions] || row.fetch(:versions_b64).map { |v| v.unpack1('m0').force_encoding('UTF-8') }
      return unless row[:path] || @seen.add?([row.fetch(:cop), row.fetch(:safe), versions.first, versions.last])

      path = row.fetch(:path, 'example.rb')
      result = row.slice(:path, :cop, :safe, :line, :column, :id, :count)
      result.merge!(compare(versions.first, versions.last, path))
      result[:steps] = versions.each_cons(2).map { |a, b| compare(a, b, path) } if versions.size > 2
      result
    end

    def compare(before, after, path)
      normal = Queneau::Verifier.new(before, path).compare(after)
      return { baseline: normal.matched_by || normal.reason } unless normal.reason == 'ISeq'

      images = [before, after].map { |source| ControlFlow.capture(source, path) }
      result = ControlFlow.compare(*images)
      result[:bisimulation] = Bisimulation.compare(*images) if @bisimulation
      result.merge(baseline: normal.reason)
    rescue Queneau::Unsupported, SyntaxError
      { baseline: 'unsupported' }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  bisimulation = ARGV.delete('--bisimulation')
  abort 'Usage: ruby flow_audit.rb [--bisimulation] FILE.jsonl [...]' if ARGV.empty?
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  CopAudit::FlowAudit.new(bisimulation: bisimulation).read(ARGV, $stdout)
end
