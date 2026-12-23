# frozen_string_literal: true

require_relative 'matrix'

# Follow an audit report back to the exact input pair for each recompile.
module CopAudit
  # Recheck rejected pairs under a single changed compiler option at a time.
  # Keep the other defaults, including the source's frozen string directive.
  class Optimizations
    def initialize(path, source)
      @verifiers = {}
      CompileVariant::OPTIONS.each_key do |key|
        next unless RubyVM::InstructionSequence.compile_option.fetch(key)

        @verifiers[key] = verifier(path, source, { key => false })
      end
    end

    def matches(candidate)
      @verifiers.transform_values { |v| v.compare(candidate).matched_by }.compact
    end

    private

    def verifier(path, source, options)
      CompileVariant.new(source, path, compiler_options: options, sources: %w[iseq])
    end
  end

  def self.versions_for(row, directory, sources)
    file = File.join(directory, File.basename(row.fetch(:file)))
    records = sources[file] ||= File.readlines(file)
    fixture = JSON.parse(records.fetch(row.fetch(:row) - 1))
    key = fixture.values_at('id', 'cop', 'number')
    raise ArgumentError, 'fixture does not match report' unless key == row.values_at(:id, :cop, :number)

    fixture.fetch('versions')
  end

  def self.optimizations(report, directory, output)
    sources = {}
    previous = nil
    check = nil
    File.foreach(report) do |line|
      row = JSON.parse(line, symbolize_names: true)
      next unless row[:reason] == 'ISeq'

      versions = versions_for(row, directory, sources)
      pair = [row.fetch(:path, 'example.rb'), versions.first]
      check = Optimizations.new(*pair) unless previous == pair
      previous = pair
      matches = check.matches(versions.last)
      output.puts JSON.generate(row.merge(optimizations: matches)) unless matches.empty?
    end
  end
end

if $PROGRAM_NAME == __FILE__
  $VERBOSE = nil
  CopAudit.optimizations(ARGV.fetch(0), ARGV.fetch(1), $stdout)
end
