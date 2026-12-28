# frozen_string_literal: true

require 'stringio'
require_relative 'mixed_evidence'

module CopAudit
  # The CLI can select individual locations after a whole-file comparison
  # failed. A commit still requires a direct proof for the selected endpoint.
  class MixedHistory
    PATH = TypeEvidence::PATH

    def initialize(checker, policy)
      @policy = policy
      @flags = ["--lean=#{File.expand_path(checker)}", '--sources=iseq,flow,guards', '--explain', '-j1']
      MixedEvidence::POLICIES.fetch(policy).each { |grant| @flags << "--trust=#{grant}" }
      @cop = "--only=#{BlockEvidence::CALL}"
    end

    def run
      MixedEvidence::CASES.each do |id, (source, calls, signature)|
        Dir.mktmpdir('queneau-history-') do |root|
          Dir.chdir(root) do
            RuboCop::PathUtil.reset_pwd
            prepare(source, calls, signature)
            puts JSON.generate(measure(id, source))
          end
        end
      end
    end

    private

    def prepare(source, calls, signature)
      File.write('.rubocop.yml', TypeEvidence::CONFIG)
      File.write(PATH, source)
      File.write('calls.rb', calls)
      Dir.mkdir('sig')
      File.write('sig/session.rbs', signature)
      git('init', '-q', '-b', 'main')
      git('config', 'user.name', 'Fixture')
      git('config', 'user.email', 'fixture@example.invalid')
      git('config', 'commit.gpgsign', 'false')
      git('config', 'core.hooksPath', '.git/local-hooks')
      git('add', '.rubocop.yml', PATH, 'calls.rb', 'sig/session.rbs')
      git('commit', '-qm', 'start')
    end

    def git(*)
      text, error, status = Open3.capture3('git', *)
      raise error unless status.success?

      text
    end

    def invoke(*args, input: '')
      out = StringIO.new
      err = StringIO.new
      code = Queneau::CLI.run([*@flags, *args], out: out, err: err, input: StringIO.new(input))
      [code, out.string, err.string]
    end

    def measure(id, source)
      base = git('rev-parse', 'HEAD').chomp
      code, text, log = invoke(@cop, '--stdin', PATH, input: source)
      raise log unless code.zero?

      selected = changes(source, text)
      commits = %w[cop all].to_h { |mode| [mode, commit(mode, base, source, text)] }
      raise 'checkout changed' unless git('status', '--porcelain').empty? && git('rev-parse', 'HEAD').chomp == base

      { id: id, policy: @policy, input: git('rev-parse', 'HEAD^{tree}').chomp,
        selected: selected, decisions: decisions(log), commits: commits }
    end

    def decisions(log)
      rows = events(log).select { |row| row[:event] == 'decision' }
      raise 'missing decision' if rows.empty?

      rows.map { |row| row.values_at(:status, :pending) }
    end

    def changes(source, output)
      raise 'unexpected line count' unless source.lines.size == output.lines.size

      source.lines.zip(output.lines).each_with_index.filter_map do |(before, after), i|
        next if before == after
        raise 'unexpected edit' unless after == before.sub('&.', '.')

        i + 1
      end
    end

    def commit(mode, base, source, text)
      branch = "trial-#{mode}"
      code, out, err = invoke(@cop, "--commit=#{mode}", '--branch', branch)
      if code == 2 && err.include?("combined changes fail verification for --commit=#{mode}")
        raise 'unexpected branch' unless git('branch', '--list', branch).empty?

        return 'held'
      end
      raise err unless code.zero?

      records = events(out)
      if source == text
        raise 'unexpected commit' unless records.last[:commits].zero? && git('branch', '--list', branch).empty?

        return 'unchanged'
      end

      raise 'commit disagrees with stdin' unless records.last[:commits] == 1 && git('show', "#{branch}:#{PATH}") == text

      verify(mode, "#{base}..#{branch}", records)
    end

    def verify(mode, range, records)
      code, out, err = invoke("--verify=#{mode}", range)
      raise err unless code.zero?

      expected = records.find { |row| row[:event] == (mode == 'cop' ? 'step' : 'complete') }
      actual = events(out)
      raise 'different proof' unless actual.one? && actual.first.fetch(:explanation) == expected.fetch(:explanation)

      actual.first.fetch(:matched_by).fetch(PATH.to_sym)
    end

    def events(log)
      log.lines.map { |line| JSON.parse(line, symbolize_names: true) }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  usage = "Usage: ruby #{$PROGRAM_NAME} CHECKER none|pair|extra"
  abort usage unless ARGV.size == 2 && CopAudit::MixedEvidence::POLICIES.key?(ARGV.last)

  $stdout.sync = true
  CopAudit::MixedHistory.new(*ARGV).run
end
