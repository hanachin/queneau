# frozen_string_literal: true

require 'zlib'
require_relative 'pristine'

module CopAudit
  # Stream the full inputs instead of losing the corrected source in a
  # manifest. IDs count offenses, a second key counts distinct edits.
  class PristinePairs
    MANIFEST = 'ff94c819b8120c5965f448f57ab8f6c439634d3fa7db4c7d152320a419cfef91'
    EXCLUDED = %w[lib/erb.rb lib/mkmf.rb lib/securerandom.rb].freeze

    def initialize(project)
      @project = project
      @manifest = {}
      @paths = Set.new
    end

    def extract(path)
      @project.worktree do
        File.open(path, 'wbx') do |file|
          Zlib::GzipWriter.wrap(file, Zlib::BEST_SPEED) do |stream|
            InitialOffenses.new.each do |row|
              record(row)
              stream.puts JSON.generate(row)
            end
          end
        end
      end
      finish
    end

    def check(path)
      @project.comparisons do |compare|
        Zlib::GzipReader.open(path) do |stream|
          stream.each_line do |line|
            row = JSON.parse(line, symbolize_names: true)
            before, after = record(row)
            verdicts = compare.call(row.fetch(:path), *row.fetch(:versions))
            validate(verdicts, before, after)
            yield row.except(:versions).merge(before: before, after: after, **verdicts)
          end
        end
      end
      finish
    end

    private

    def record(row)
      id, path, versions = row.fetch_values(:id, :path, :versions)
      raise "duplicate ID: #{id}" if @manifest.key?(id)
      unless versions.size == 2 && versions.first == @project.files.fetch(path) && versions.last != versions.first
        raise "wrong versions for #{id}"
      end

      @paths.add(path)
      @manifest[id] = versions.map { |text| Digest::SHA256.hexdigest(text) }
    end

    def validate(verdicts, before, after)
      verdicts.each_value do |result|
        next if result.fetch(:status) == 'skipped'
        next if result.fetch_values(:before, :after) == [before, after]

        raise 'wrong inputs in explanation'
      end
    end

    def finish
      keys = @manifest.map { |id, pair| JSON.generate([id, *pair]) }.sort
      hash = Digest::SHA256.hexdigest("#{keys.join("\n")}\n")
      raise 'different correction inputs' unless hash == MANIFEST && @manifest.size == 3177
      raise 'wrong distribution files' unless @project.files.keys - @paths.to_a == EXCLUDED

      { manifest: hash, offenses: @manifest.size, pairs: @manifest.values.uniq.size, paths: @paths.size }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby pristine_pairs.rb extract|check MRI_SOURCE CHECKER INPUT.jsonl.gz' unless ARGV.size == 4
  mode, mri, checker, path = ARGV
  $VERBOSE = nil
  $stdout.sync = true
  pairs = CopAudit::PristinePairs.new(CopAudit::Pristine.new(mri, checker))
  result = case mode
           when 'extract' then pairs.extract(File.expand_path(path))
           when 'check' then pairs.check(path) { |row| puts JSON.generate(row) }
           else abort 'Expected extract or check'
           end
  JSON.dump(result, $stderr) << "\n"
end
