# frozen_string_literal: true

require 'stringio'
require_relative '../../lib/queneau'

module CopAudit
  # Rerun one of the fixed standard-library histories after withholding
  # each reported premise. Keep dependent declarations out of that trial.
  class Withhold
    CHECKER = File.expand_path('../flow_check/.lake/build/bin/flow-check', __dir__).freeze
    DECLARATIONS = File.readlines(File.join(__dir__, 'stdlib-assumptions.txt'), chomp: true).freeze

    def initialize(directory, mode)
      raise 'expected all or cop' unless %w[all cop].include?(mode)

      @path = File.join(directory, "details-#{mode}")
      rows = read_history(mode)
      @range = "#{rows.last.fetch('base')}..#{rows.first.fetch('commit')}"
      @flags = ["--lean=#{CHECKER}", '--sources=iseq,flow,guards', '-j1', "--verify=#{mode}"]
      used = rows.flat_map { |row| claims(row) }.uniq
      raise 'unknown or missing assumptions' if used.empty? || (used - DECLARATIONS).any?

      @used = DECLARATIONS & used
    end

    def run
      Dir.chdir(@path) do
        yield compare(nil)
        @used.each { |name| yield compare(name) }
      end
    end

    private

    def read_history(mode)
      rows = File.readlines("#{@path}.verify").map { |line| JSON.parse(line) }
      valid = rows.all? do |r|
        r['event'] == 'verified' && r['mode'] == mode && r['assume'] == DECLARATIONS &&
          r.values_at('base', 'commit').all? { |id| /\A[0-9a-f]{40}\z/.match?(id) }
      end
      raise 'expected the check_history.sh verification log' if rows.empty? || !valid

      rows
    end

    def claims(row)
      row.fetch('explanation').values.flatten.flat_map do |step|
        proof = step.fetch('proof')
        raise 'incomplete explanation' if proof.fetch('kind') == 'unavailable'

        proof.fetch('assume', [])
      end
    end

    def prerequisite(entry)
      name = entry.partition(':').first
      return 'unobserved-branch-polls' if name == 'nil-result'

      Queneau::Lean::Assumptions::REQUIRES[name]
    end

    def compare(name)
      selected = name ? @used.reject { |entry| entry == name || prerequisite(entry) == name } : @used
      Queneau::Lean::Assumptions.validate(selected)
      out = StringIO.new
      err = StringIO.new
      status = Queneau::CLI.run([*@flags, "--assume=#{selected.join(',')}", @range], out: out, err: err)
      unless status.zero? || (name && status == 2 && err.string.include?('verification failed for'))
        raise "unexpected verification result: #{err.string}"
      end

      { target: name, removed: @used - selected, status: status, failed: err.string.chomp }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: withhold.rb HISTORY_DIRECTORY all|cop' unless ARGV.size == 2
  $stdout.sync = true
  CopAudit::Withhold.new(*ARGV).run { |result| puts JSON.generate(result) }
end
