# frozen_string_literal: true

require_relative 'pristine_pairs'
require_relative 'file_survey'
require_relative 'question_sites'

module CopAudit
  # Retry only the questions the checker actually generated. Keep the
  # complete project in place for both overlays. No grant is issued.
  class PristineQuestions
    NAVIGATION = 'ba9bf17699f5c8e8a98fede84aecde26e7d29a445c279abf1851ce550f183f4f'

    def initialize(project, locations: false)
      @project = project
      @locations = locations
      @options = Queneau::ComparisonOptions.new
      parser = OptionParser.new
      @options.register(parser)
      parser.parse(%w[--lean --sources=iseq,flow,guards --types=rbs,spinel,typeprof])
    end

    def distribution(report, inputs, &)
      required = questions(report, PristinePairs::MANIFEST, :lean)
      @project.worktree do
        query do |pool|
          Zlib::GzipReader.open(inputs) do |stream|
            stream.each_line do |line|
              row = JSON.parse(line, symbolize_names: true)
              expected = required.delete(row.fetch(:id))
              retry_pair(pool, row, expected, row.fetch(:path), &) if expected
            end
          end
        end
      end
      raise 'missing questions' unless required.empty?
    end

    def navigation(report, roots, &)
      selected = questions(report, NAVIGATION)
      groups = selected.values.group_by { |row| row[:path].split('/').first }
      groups.each do |name, rows|
        dir = roots.map { |root| File.join(root, name) }.find { |path| File.directory?(path) }
        raise "missing distribution #{name}" unless dir

        candidates = navigation_edits(rows, dir)
        Dir.chdir(dir) do
          query do |pool|
            rows.each do |expected|
              path = expected[:path].delete_prefix("#{name}/")
              retry_pair(pool, candidates.fetch(expected[:id]), expected, path, &)
            end
          end
        end
      end
    end

    private

    def questions(report, fingerprint, key = nil)
      rows = File.foreach(report).map { |line| JSON.parse(line).transform_keys(&:to_sym) }
      manifest = rows.map { |row| JSON.generate(row.fetch_values(:id, :before, :after)) }.sort
      raise 'different inputs' unless Digest::SHA256.hexdigest("#{manifest.join("\n")}\n") == fingerprint

      rows.filter_map do |row|
        proof = key ? row.fetch(key)['proof'] : row[:proof]
        conditions = proof&.fetch('conditions', nil)
        [row[:id], row.merge(conditions: conditions)] if conditions
      end.to_h
    end

    def navigation_edits(rows, dir)
      versions = {}
      Dir.mktmpdir do |tmp|
        Dir.chdir(tmp) do
          File.write('.rubocop.yml', FileSurvey::CONFIG)
          inspector = InitialOffenses.new(only: rows.map { |row| row[:cop] }.uniq)
          rows.map { |row| row[:path] }.uniq.each do |path|
            source = File.read(File.join(dir, path.split('/', 2).last))
            inspector.each_source(path, source) { |row| versions[row[:id]] = row }
          end
        end
      end
      versions
    end

    def query(&)
      Queneau::VerificationPool.open(1, lean: @project.checker, types: @options.types, &)
    end

    def versions(row, expected, path)
      sources = row.fetch(:versions)
      hashes = sources.map { |text| Digest::SHA256.hexdigest(text) }
      raise 'different versions' unless hashes == expected.fetch_values(:before, :after)
      raise 'different base file' unless File.read(path) == sources.first

      sources
    end

    def retry_pair(pool, row, expected, path)
      left, right = versions(row, expected, path)
      starts = pool.stats.fetch(:type_processes)
      evidence = answer(pool, left, right, path)
      raise 'different question' unless evidence.fetch(:conditions) == expected.fetch(:conditions)

      started = pool.stats.fetch(:type_processes) - starts
      result = expected.slice(:id, :before, :after).merge(starts: started, evidence: evidence)
      result[:locations] = QuestionSites.describe(path, [left, right], evidence.fetch(:conditions)) if @locations
      yield result
    end

    def answer(pool, left, right, path)
      result = pool.map([left]) { |text, w| w.verifier(text, path, **@options.policy).compare(right) }.first
      raise 'lost question' unless result.reason && result.evidence&.fetch(:status) == 'pending'

      result.evidence
    end
  end
end

if $PROGRAM_NAME == __FILE__
  usage = 'Usage: ruby pristine_questions.rb [--locations] MRI CHECKER (distribution REPORT INPUTS.gz | ' \
          'navigation REPORT ROOTS...)'
  locations = ARGV.delete('--locations')
  abort usage unless ARGV.size >= 5
  mri, checker, mode, report, *paths = ARGV
  audit = CopAudit::PristineQuestions.new(CopAudit::Pristine.new(mri, checker), locations: locations)
  write = ->(row) { puts JSON.generate(row) }
  case mode
  when 'distribution' then audit.distribution(report, paths.fetch(0), &write)
  when 'navigation' then audit.navigation(report, paths.map { |p| File.realpath(p) }, &write)
  else abort usage
  end
end
