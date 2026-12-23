# frozen_string_literal: true

require_relative '../../lib/queneau'

module CopAudit
  # One CLI run on a private copy of MRI's top-level lib/*.rb files.
  class ConvergenceBenchmark
    EXECUTABLE = File.expand_path('../../exe/queneau', __dir__)
    SETTINGS = "  TargetRubyVersion: 4.1\n  NewCops: disable\n"
    DEFAULT_CONFIG = "AllCops:\n#{SETTINGS}".freeze

    def self.all_config
      config = "AllCops:\n  DisabledByDefault: true\n#{SETTINGS}"
      RuboCop::Cop::Registry.all.select(&:support_autocorrect?).map(&:cop_name).sort.each do |name|
        config << "#{name}:\n"
        config << "  AutocorrectNotice: \"Copyright 2026 Benchmark fixture\"\n" if name == 'Style/Copyright'
        config << "  Enabled: true\n"
      end
      config
    end

    def initialize(mri, output, mode, sources, parsers)
      @files = Dir.glob('lib/*.rb', base: mri).map { |path| File.join(mri, path) }
      raise ArgumentError, 'no lib/*.rb files' if @files.empty?
      raise ArgumentError, 'expected all or default' unless %w[all default].include?(mode)

      @output = File.expand_path(output)
      @mode = mode
      @sources = sources
      @parsers = parsers
    end

    def run
      Dir.mkdir(@output)
      work = File.join(@output, 'work')
      FileUtils.mkdir_p(File.join(work, 'lib'))
      FileUtils.cp(@files, File.join(work, 'lib'))
      File.write(File.join(work, '.rubocop.yml'), @mode == 'all' ? self.class.all_config : DEFAULT_CONFIG)
      seconds = execute(work)
      results.merge(config: @mode, sources: @sources, parsers: @parsers, seconds: seconds,
                    sha256: fingerprint(work))
    end

    private

    def execute(work)
      args = ['bundle', 'exec', EXECUTABLE, '-j1', "--sources=#{@sources}", "--parsers=#{@parsers}"]
      env = { 'BUNDLE_GEMFILE' => File.expand_path('../../Gemfile', __dir__) }
      options = { chdir: work, out: File.join(@output, 'events.jsonl'), err: File.join(@output, 'stderr.log') }
      start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      success = system(env, *args, **options)
      elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - start
      raise "Queneau did not finish, see #{options[:err]}" unless success

      elapsed
    end

    def results
      rows = File.foreach(File.join(@output, 'events.jsonl')).map { |line| JSON.parse(line, symbolize_names: true) }
      final = rows.last
      raise 'missing completion event' unless final && final[:event] == 'complete'

      decisions = rows.select { |row| row[:event] == 'decision' }
      pending = decisions.select { |row| row[:pass] == final[:passes] }.sum { |row| row[:pending] }
      final.merge(attempts: decisions.sum { |row| row[:attempts] }, pending: pending,
                  accepted: decisions.count { |row| row[:status] != 'held' })
    end

    def fingerprint(work)
      hashes = Dir.glob('lib/*.rb', base: work).sort.to_h do |path|
        [File.basename(path), Digest::SHA256.file(File.join(work, path)).hexdigest]
      end
      Digest::SHA256.hexdigest(JSON.generate(hashes))
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby benchmark_convergence.rb MRI_DIR OUTPUT_DIR all|default SOURCES PARSERS' unless ARGV.size == 5
  puts JSON.generate(CopAudit::ConvergenceBenchmark.new(*ARGV).run)
end
