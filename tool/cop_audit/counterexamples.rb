# frozen_string_literal: true

require 'stringio'
require_relative '../../lib/queneau'

module CopAudit
  # Execute only the reviewed fixtures, in fresh Ruby processes. This is
  # separate from the Queneau verifier, which never runs the target files.
  class Observation
    RUBY = RbConfig.ruby
    TRACE = <<~RUBY
      lines = []
      trace = TracePoint.new(:line) { |e| lines << e.lineno if e.path.end_with?('example.rb') }
      trace.enable { load './example.rb' }
      p lines
    RUBY
    COVERAGE = <<~RUBY
      Coverage.start(branches: true)
      load './example.rb'
      p Coverage.result.values.first[:branches]
    RUBY

    def initialize(id)
      @id = id
    end

    def observe(text, version)
      File.write('example.rb', text)
      case @id
      when 'trace' then command(RUBY, '-e', TRACE)
      when 'coverage' then command(RUBY, '-rcoverage', '-e', COVERAGE)
      when 'splat' then Ruby::Prism.parse(text).comments.map { |comment| comment.location.slice }
      when 'rdoc' then documentation?(version)
      else command(RUBY, 'example.rb')
      end
    end

    private

    def documentation?(dir)
      command(RUBY, '-S', 'rdoc', '-q', '--no-search-index', '-o', dir, 'example.rb')
      File.exist?(File.join(dir, 'Example.html'))
    end

    def command(*)
      output, error, status = Open3.capture3({ 'RUBYOPT' => nil }, *)
      exception = error[/\(([A-Z][\w:]*Error)\)/, 1]
      raise "observation failed for #{@id}: #{error}" unless status.success? || exception

      { output: output.lines(chomp: true), exception: exception }.compact
    end
  end

  # Recreate the one-cop edits and run the actual CLI. A partial match
  # must not be counted as acceptance of the complete RuboCop correction.
  class Counterexamples
    FIXTURES = File.expand_path('../../test/fixtures/autocorrection', __dir__).freeze
    CONFIG = "AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n"
    CASES = 'core'
    EXPECTED = 'observations'

    def self.rows(name)
      File.foreach(File.join(FIXTURES, "#{name}.jsonl")).map { |line| JSON.parse(line, symbolize_names: true) }
    end

    def self.each(binary:, observe: false, check_explanations: false)
      inputs = rows(self::CASES)
      cases = inputs.to_h { |row| [row.fetch(:id), row] }
      raise 'missing or duplicate cases' if cases.empty? || cases.size != inputs.size

      rows(self::EXPECTED).each do |info|
        row = cases.delete(info.fetch(:id)) || raise("unknown or duplicate id: #{info[:id]}")
        Dir.mktmpdir('queneau-case-') do |dir|
          Dir.chdir(dir) { yield new(binary, row.merge(info), check_explanations: check_explanations).run(observe) }
        end
      end
      raise "missing observations: #{cases.keys}" unless cases.empty?
    end

    def initialize(binary, row, check_explanations: false)
      @lean = ["--lean=#{binary}", '--sources=iseq,flow,guards']
      @check_explanations = check_explanations
      @row = row
      @cop = row.fetch(:cop)
      @file = row.fetch(:path)
      @source, @corrected = row.fetch(:versions)
    end

    def run(observe)
      FileUtils.mkdir_p(File.dirname(@file))
      File.write('.rubocop.yml', self.class::CONFIG + @row.fetch(:extra, ''))
      check_corrections

      result = modes
      raise "#{@row[:id]} expected #{@row[:expected]}, got #{result}" unless result == @row.fetch(:expected)

      result[:observations] = observations if observe
      @row.slice(:id, :cop).merge(result)
    end

    private

    def modes
      result = { default: check([]), lean: check(@lean) }
      result[:declared] = check(@lean + ["--assume=#{@row[:assume]}"]) if @row[:assume]
      result[:control] = check([@row[:control]]) if @row[:control]
      result
    end

    def check_corrections
      correct('-a')
    end

    def correct(flag)
      RuboCop::PathUtil.reset_pwd
      File.write(@file, @source)
      args = [flag, '--only', @cop, '--no-parallel', '--format', 'json', '--out', 'report.json',
              '--cache', 'false', @file]
      status = RuboCop::CLI.new.run(args)
      expected = @row.fetch(:safe) || flag == '-A'
      unless [0, 1].include?(status) && corrections_match?(expected)
        raise "unexpected #{flag} corrections for #{@row[:id]}"
      end

      raise "RuboCop output changed for #{@row[:id]}" unless File.read(@file) == (expected ? @corrected : @source)
    end

    def corrections_match?(expected)
      offenses = JSON.parse(File.read('report.json')).fetch('files').fetch(0).fetch('offenses')
      edits = offenses.select { |offense| offense.fetch('corrected') }
      edits.any? == expected && edits.all? do |edit|
        edit['cop_name'] == @cop && edit.dig('correction', 'safe') == @row.fetch(:safe)
      end
    end

    def check(flags)
      plain, result = execute(flags)
      if @check_explanations
        detailed, = execute([*flags, '--explain'])
        check_reports(plain, detailed)
        unless plain == execute(flags, 2).first && detailed == execute([*flags, '--explain'], 2).first
          raise "worker count changed the report for #{@row[:id]}"
        end
      end
      result
    end

    def check_reports(plain, detailed)
      unless detailed.map { |row| row.except(:explanation) } == plain
        raise "explanation changed the report for #{@row[:id]}"
      end

      detailed.each do |row|
        next unless %w[decision skipped].include?(row[:event])

        steps = row.fetch(:explanation)
        next if steps.any? && steps.none? { |step| step.fetch(:proof).fetch(:kind) == 'unavailable' }

        raise "missing explanation for #{@row[:id]}"
      end
    end

    def execute(flags, jobs = 1)
      File.write(@file, @source)
      log = StringIO.new
      status = Queneau::CLI.run(['-j', jobs.to_s, '--only', @cop, *flags, @file], out: log, err: log)
      raise "#{@row[:id]} #{flags}: #{log.string}" unless status.zero?

      events = log.string.lines.map { |line| JSON.parse(line, symbolize_names: true) }
      [events, decision(events)]
    end

    def decision(events)
      row = events.find { |event| %w[decision skipped].include?(event[:event]) }
      status = row.fetch(:status, 'skipped')
      expected = { 'matched' => @corrected, 'held' => @source, 'skipped' => @source }.fetch(status)
      raise "unexpected output for #{@row[:id]}" unless File.read(@file) == expected

      { status: status, by: row[:matched_by] || row.fetch(:reason),
        engine: events.last.fetch(:lean_checks, 0).positive? ? 'lean' : 'ruby' }
    end

    def observations
      observer = Observation.new(@row[:id])
      before = observer.observe(@source, 'before')
      after = observer.observe(@corrected, 'after')
      if before == after || [before, after] != @row.fetch(:observations)
        raise "unexpected observations for #{@row[:id]}: #{[before, after]}"
      end

      [before, after]
    end
  end
end

if $PROGRAM_NAME == __FILE__
  observe = ARGV.delete('--observe')
  check = ARGV.delete('--check-explanations')
  abort 'usage: counterexamples.rb [--observe] [--check-explanations] FLOW_CHECK' unless ARGV.size == 1

  $stdout.sync = true
  CopAudit::Counterexamples.each(binary: File.expand_path(ARGV.first), observe: observe,
                                 check_explanations: check) do |record|
    puts JSON.generate(record)
  end
end
