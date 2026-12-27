# frozen_string_literal: true

require_relative '../../lib/queneau'

module CopAudit
  # Replay one cop at a time under a fixed project configuration. A spec
  # can override both the style and the safety of the correction it tests.
  class Replay
    def initialize(path)
      @path = path
      @store = RuboCop::ConfigStore.new
      @store.for_file(File.expand_path(path))
      @seen = Set.new
    end

    def run(files, output)
      files.each do |file|
        File.foreach(file).with_index(1) do |line, index|
          row = replay(JSON.parse(line, symbolize_names: true))
          output.puts JSON.generate(row.merge(file: File.basename(file), row: index)) if row
        end
      end
    end

    def replay(row)
      cop = row.fetch(:cop)
      source = row[:versions]&.first || row.fetch(:versions_b64).first.unpack1('m0').force_encoding('UTF-8')
      return unless @seen.add?([cop, source])

      info = row.slice(:id, :cop, :number, :line).merge(path: @path)
      Queneau::Verifier.parse(source, @path)
      safe = correct(cop, '-a', source)
      all = correct(cop, '-A', source)
      info.merge(safe_mode: compare(source, safe), all_mode: compare(source, all), same_output: safe == all)
    rescue Queneau::Unsupported => e
      info.merge(unsupported: e.message)
    end

    private

    def correct(cop, mode, source)
      options, = RuboCop::Options.new.parse([mode, '--no-parallel', '--cache', 'false', '--only', cop])
      # Runner writes the final revision back to :stdin. Each mode starts
      # from its own copy and never opens the virtual path for writing.
      options.merge!(stdin: source.dup, formatters: [], raise_error: true)
      runner = RuboCop::Runner.new(options, @store)
      runner.run([@path])
      raise "RuboCop failed for #{cop}: #{runner.errors.join}" unless runner.errors.empty? && !runner.aborting?

      options.fetch(:stdin)
    end

    def compare(source, corrected)
      return 'unchanged' if source == corrected

      verifier = Queneau::Verifier.new(source, @path, sources: %w[ast iseq flow])
      result = verifier.compare(corrected)
      result.matched_by || result.reason
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby replay.rb VIRTUAL_PATH FILE.jsonl [...]' if ARGV.size < 2
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  CopAudit::Replay.new(ARGV.shift).run(ARGV, $stdout)
end
