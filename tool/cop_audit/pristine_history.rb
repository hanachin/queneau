# frozen_string_literal: true

require_relative 'pristine_pairs'

module CopAudit
  # Follow the exact byte strings from the distribution to the final files.
  # An accepted file version can contain several edits or a whole cop.
  class PristineHistory
    def initialize(mri)
      @files = Dir.glob('lib/*.rb', base: mri).sort.to_h { |p| [p, File.read(File.join(mri, p))] }
      raise 'wrong distribution' unless Pristine.fingerprint(@files) == Pristine::LIBRARY
    end

    def summarize(dir)
      result = parse(File.join(dir, 'result.json'))
      @current = @files.transform_values { |text| digest(text) }
      @mode = result.fetch(:mode)
      rounds = 1.upto(result.fetch(:last)).map { |n| inspect_round(File.join(dir, n.to_s)) }
      result.slice(:mode, :state).merge(rounds: rounds)
    end

    private

    def digest(text)
      Digest::SHA256.hexdigest(text)
    end

    def parse(path)
      JSON.parse(File.read(path), symbolize_names: true)
    end

    def inspect_round(prefix)
      meta = parse("#{prefix}.summary")
      rows = File.foreach("#{prefix}.jsonl").map { |line| JSON.parse(line, symbolize_names: true) }
      counts = if %w[safe all].include?(@mode)
                 iterations(rows)
               else
                 steps(rows)
               end
      verify(prefix, meta)
      meta.slice(:round, :tree, :seconds, :report).merge(counts)
    end

    def verify(prefix, meta)
      files = @files.to_h do |path, _|
        text = File.read(File.join(prefix, File.basename(path)))
        raise "wrong final version of #{path}" unless digest(text) == @current.fetch(path)

        [path, text]
      end
      raise 'tree differs' unless Pristine.fingerprint(files) == meta.fetch(:tree)
    end

    def update(path, row)
      raise "wrong input for #{path}" unless @current.fetch(path) == row.fetch(:before)

      @current[path] = row.fetch(:after)
    end

    def iterations(rows)
      by_path = rows.group_by { |row| row.fetch(:path) }
      raise 'wrong RuboCop targets' unless by_path.keys.sort == @files.keys

      rows.each { |row| update(row.fetch(:path), row) }
      { iterations: count(by_path), common: count(by_path.except(*PristinePairs::EXCLUDED)) }
    end

    def count(paths)
      first = paths.values.sum { |list| list.first.fetch(:corrected) }
      rest = paths.values.sum { |list| list.drop(1).sum { |item| item.fetch(:corrected) } }
      { first: first, later: rest }
    end

    def steps(rows)
      steps = rows.select { |row| row[:event] == 'step' }
      raise 'missing Queneau steps' unless steps.size == rows.last.fetch(:steps)

      counts = steps.group_by { |row| row.fetch(:pass) }.transform_values do |values|
        { steps: values.size, files: values.sum { |row| row.fetch(:files) }, versions: values.sum { |row| apply(row) } }
      end
      { passes: counts }
    end

    def apply(row)
      versions = row.fetch(:explanation)
      raise 'missing Queneau files' unless versions.size == row.fetch(:files)

      versions.sum do |path, edits|
        edits.each do |change|
          raise 'unmatched step' unless change.fetch(:status) == 'matched'

          update(path.to_s, change)
        end
        edits.size
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby pristine_history.rb MRI_SOURCE RUN...' unless ARGV.size >= 2
  audit = CopAudit::PristineHistory.new(ARGV.shift)
  ARGV.each { |dir| puts JSON.generate(audit.summarize(dir)) }
end
