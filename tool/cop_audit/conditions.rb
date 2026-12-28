# frozen_string_literal: true

require_relative '../../lib/queneau'

module CopAudit
  # Run all source checks before asking about an unresolved pair. Never
  # execute the examples or answer a question on behalf of the user.
  class Conditions
    POLICY = { sources: %w[iseq flow guards].freeze, compare_local_variable_names: true,
               compare_line_numbers: true }.freeze

    def initialize(checker)
      @checker = checker
    end

    def review(path, before, after)
      input = Queneau::Lean::Inputs.identify(path, before, after)
      base = { inputs: input.to_h }
      packet = Queneau::Lean::Candidate.new(before, path, **POLICY).compare(after)
      return base.merge(status: 'blocked', reason: packet.reason) if packet.is_a?(Queneau::Verifier::Result)

      result = @checker.compare(packet)
      return base.merge(matched(packet, result)) unless result.reason

      reply = @checker.conditions(packet, input)
      base.merge(status: reply.fetch('status'), reason: result.reason, origin: 'ibf',
                 unresolved: reply.fetch('conditions', []))
    rescue Queneau::Unsupported => e
      base.merge(status: 'unsupported', reason: e.message)
    end

    def matched(packet, result)
      outcome = { status: 'matched', matched_by: result.matched_by }
      outcome[:facts] = @checker.guard_paths(packet) if result.matched_by == 'prism_guards'
      outcome
    end

    def self.run(binary, stream: $stdin, out: $stdout)
      checker = Queneau::Lean::Checker.new(binary)
      audit = new(checker)
      stream.each_line do |line|
        row = JSON.parse(line)
        row.fetch('versions').each_cons(2).with_index do |(before, after), index|
          result = audit.review(row.fetch('path'), before, after)
          out.puts JSON.generate(result.merge(id: row['id'], step: index))
        end
      end
      checker.finish!
    ensure
      checker&.close
    end
  end
end

CopAudit::Conditions.run(ARGV.fetch(0)) if $PROGRAM_NAME == __FILE__
