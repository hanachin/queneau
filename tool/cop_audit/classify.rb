# frozen_string_literal: true

require_relative 'matrix'

# Developer tools for comparing real offenses and upstream correction fixtures.
module CopAudit
  # Keep provenance and only the changed lines in exported reports.
  class Classifier
    def initialize
      @seen = Set.new
    end

    def classify(row)
      versions = row.delete(:versions) || row.delete(:versions_b64).map { |v| v.unpack1('m0').force_encoding('UTF-8') }
      before = versions.first
      after = versions.last
      path = row.fetch(:path, 'example.rb')
      return if duplicate?(row, before, after)

      if @before != before || @path != path
        @before = before
        @path = path
        @matrix = Matrix.new(before, path)
      end
      analysis = @matrix.analyze(after)
      row.merge(analysis, category: category(analysis), steps: @matrix.chain(versions), **excerpt(before, after))
    end

    private

    def category(result)
      return result[:status] unless result[:status] == 'held'
      return 'comments' if result[:reason] == 'comments'
      return 'vcall' if result[:vcall]
      return 'unoptimized' if result[:unoptimized]

      result[:differences].fetch(0, :metadata).to_s
    end

    # A real offense has its own location. Shared specs may test the same pair
    # many times or under multiple parser engines and target Ruby versions.
    def duplicate?(row, before, after)
      return false if row[:path]

      !@seen.add?([row.fetch(:cop), row.fetch(:safe), before, after])
    end

    def excerpt(before, after)
      left = before.scrub.lines
      right = after.scrub.lines
      start = 0
      start += 1 while start < left.size && left[start] == right[start]
      while left.size > start && right.size > start && left.last == right.last
        left.pop
        right.pop
      end
      { at: start + 1, before: left.drop(start).join, after: right.drop(start).join }
    end
  end

  def self.classify(files, output)
    classifier = Classifier.new
    files.each do |file|
      File.foreach(file).with_index(1) do |line, index|
        row = classifier.classify(JSON.parse(line, symbolize_names: true))
        output.puts JSON.generate(row.merge(file: File.basename(file), row: index)) if row
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby classify.rb FILE.jsonl [...]' if ARGV.empty?
  $VERBOSE = nil
  Queneau::Bytecode.check!
  CopAudit.classify(ARGV, $stdout)
end
