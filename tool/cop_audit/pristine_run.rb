# frozen_string_literal: true

require_relative 'distribution_tests'
require_relative 'pristine_pairs'

module CopAudit
  # Retain each invocation. RuboCop's corrected offenses, Queneau's selected
  # steps and the difference between two final trees have different units.
  class PristineRun
    MODES = %w[original safe all default lean].freeze

    def initialize(project, mode, output, jobs: 1, explain: true)
      raise "unknown policy #{mode}" unless MODES.include?(mode)

      @project = project
      @mode = mode
      @suite = DistributionTests.new(project)
      @out = File.expand_path(output)
      Dir.mkdir(@out)
      @args = ["-j#{jobs}"]
      @args << '--explain' if explain
    end

    def run
      @project.worktree do
        last, end_state = repeat
        result = { mode: @mode, last: last, state: end_state, tests: tests }
        File.write(File.join(@out, 'result.json'), JSON.pretty_generate(result))
        puts JSON.generate(result)
      end
    end

    private

    def repeat
      return [0, 'original'] if @mode == 'original'

      previous = Pristine::LIBRARY
      seen = Set[previous]
      1.upto(10) do |round|
        current = record(round)
        return [round, 'stable'] if current == previous
        return [round, 'cycle'] unless seen.add?(current)

        previous = current
      end
      raise 'no fixed point in ten invocations'
    end

    def record(round)
      prefix = File.join(@out, round.to_s)
      start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      report = invoke(prefix)
      seconds = Process.clock_gettime(Process::CLOCK_MONOTONIC) - start
      files = current_files
      hash = Pristine.fingerprint(files)
      FileUtils.cp_r('lib', prefix)
      changed = files.keys.reject { |path| files[path] == @project.files.fetch(path) }
      summary = { round: round, tree: hash, seconds: seconds, changed_from_distribution: changed, report: report }
      puts JSON.generate(summary)
      File.write("#{prefix}.summary", JSON.pretty_generate(summary))
      hash
    end

    def current_files
      raise 'unexpected files' unless Dir.glob('lib/*.rb') == @project.files.keys

      @project.files.keys.to_h { |path| [path, File.read(path)] }
    end

    def invoke(prefix)
      return corrections(prefix) if %w[safe all].include?(@mode)

      rows = @project.queneau(@mode == 'lean', *@args)
      File.open("#{prefix}.jsonl", 'w') { |io| rows.each { |row| io.puts JSON.generate(row) } }
      excluded = rows.filter_map { |row| row.fetch(:path) if row[:event] == 'skipped' }.sort
      raise 'different exclusions' unless excluded == PristinePairs::EXCLUDED

      rows.last
    end

    def corrections(prefix)
      reports = @project.rubocop(@mode == 'safe' ? '-a' : '-A', iterations: true)
      raise 'different RuboCop targets' unless reports.keys.sort == @project.files.keys

      FileUtils.mv('iterations.jsonl', "#{prefix}.jsonl")
      File.write("#{prefix}.json", JSON.generate(reports))
      corrections = reports.transform_values { |offenses| offenses.count { |item| item.fetch(:corrected) } }
      common = corrections.except(*PristinePairs::EXCLUDED)
      { corrected: corrections.values.sum, common: common.values.sum }
    end

    def tests
      files = current_files
      suite = @suite.suite(files)
      result = { suite: suite, pp: @suite.pp_tests(files.fetch(DistributionTests::PP)),
                 basic: @suite.pp_tests(files.fetch(DistributionTests::PP), only: true),
                 registration: @suite.registration(files.fetch(DistributionTests::OPT)) }
      result[:separate] = @suite.separate(files) if suite[:stage] != 'tests'
      result
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby pristine_run.rb MRI_SOURCE CHECKER POLICY OUTPUT [JOBS [plain]]' unless (4..6).cover?(ARGV.size)
  mri, checker, mode, out, jobs, plain = ARGV
  $stdout.sync = true
  sample = CopAudit::Pristine.new(mri, checker)
  CopAudit::PristineRun.new(sample, mode, out, jobs: Integer(jobs || '1'), explain: plain != 'plain').run
end
