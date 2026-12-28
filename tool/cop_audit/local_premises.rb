# frozen_string_literal: true

require_relative 'assumptions'

module CopAudit
  # Replay the two individual corrections independently of the later
  # navigation simplification and the rest of the changes to these files.
  class LocalPremises
    EXAMPLES = {
      'lib/optparse.rb:Style/SafeNavigation:4' => ['not_style', 49, [333, 335]],
      'lib/time.rb:Style/SafeNavigation:0' => ['now', 11, [335, 337]]
    }.freeze

    def initialize(binary)
      @binary = binary
    end

    def run(inputs)
      found = {}
      SourceBenchmark.each_pair([inputs]) do |pair, row|
        id = row.fetch(:id)
        next unless EXAMPLES.key?(id)
        raise "duplicate #{id}" if found.key?(id)

        found[id] = compare(pair, *EXAMPLES.fetch(id))
        yield found[id].merge(id: id)
      end
      raise 'missing corrections' unless found.keys.sort == EXAMPLES.keys.sort
    end

    private

    def verify(pair, laws)
      Queneau::Lean::Assumptions.validate(laws)
      Queneau::VerificationPool.open(1, lean: @binary, assume: laws, explain: true) do |pool|
        audit = Assumptions.new(pool, pool, lean: @binary)
        audit.decision(pool, pair) { |step| return step }
      end
      raise 'missing explanation'
    end

    def check_site(result, laws, record, span)
      proof = result.fetch(:proof)
      raise 'missing conditional proof' unless result[:matched_by] == 'prism_combined'
      raise 'different premises' unless proof[:assume].sort == laws.sort

      site = proof.fetch(:sites).find { |s| s.fetch('requires').include?(laws.first) }
      raise 'wrong instruction range' unless site&.values_at('record', 'before', 'after') == [record, span, span]
    end

    def compare(pair, local, record, span)
      laws = ["non-false:local:#{local}", 'unobserved-branch-polls']
      laws << 'unobserved-forward-jumps' if local == 'not_style'
      result = verify(pair, laws)
      check_site(result, laws, record, span)
      laws.each do |law|
        held = verify(pair, laws - [law])
        raise "unexpected decision without #{law}" unless held[:reason] == 'ISeq'
      end
      result
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby local_premises.rb FLOW_CHECK INPUTS' unless ARGV.size == 2
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  CopAudit::LocalPremises.new(ARGV.first).run(ARGV.last) { |row| puts JSON.generate(row) }
end
