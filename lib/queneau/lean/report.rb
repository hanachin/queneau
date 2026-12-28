# frozen_string_literal: true

module Queneau
  module Lean
    # Explain already selected pairs. Optional questions use an independent
    # checker so an interrupted explanation cannot consume a proof ticket,
    # change search order, affect counters, or change a verification result.
    class Report
      HEADER = { parser: 'prism', engine: 'lean' }.freeze
      BUILTINS = %w[string-conversion exception-construction numeric-predicates string-concatenation
                    program-name-alias hash-key-alias literal-interpolation array-index endless-slice
                    boolean-negation nil-comparison integer-order].freeze
      CACHE_SIZE = 64

      def initialize(binary, assume)
        @binary = binary
        @assume = assume
        @cache = {}
      end

      def describe(inputs, evidence, before, after)
        proof = case evidence
                when Pending then pending(inputs, evidence, before, after)
                when RejectedProjection then rejected_projection(evidence)
                when Hash then scoped(evidence)
                when Array then matched(evidence)
                end
        HEADER.merge(proof)
      rescue Error, IOError, SystemCallError => e
        close
        HEADER.merge(kind: 'unavailable', reason: e.message)
      end

      def close
        @reader&.close
        @reader = nil
      end

      private

      def reader
        @reader ||= Checker.new(@binary, assume: @assume)
      end

      def rejected_projection(pair)
        attempt = pair.second || pair.first
        unless attempt.reason
          return { kind: 'unresolved', status: 'different-rules',
                   projections: { before: pair.first.matched_by, after: pair.second.matched_by } }
        end

        { kind: 'unresolved', status: 'projection', lines: pair.second ? 'after' : 'before',
          difference: reader.difference(attempt.evidence) }.compact
      end

      def pending(inputs, packet, before, after)
        unless packet.flags&.anybits?(3)
          answer = reader.conditions(packet, inputs)
          if answer['status'] == 'pending'
            return { kind: 'unresolved', status: 'pending', conditions: answer['conditions'],
                     internal: answer['internal'] }.compact
          end
          # Only strict Lean comparisons use the two original inputs
          # directly. A fallback can be a projection of __LINE__.
          if packet.flags && (example = reader.hypothesis(inputs.path, before, after))
            return { kind: 'unresolved', status: 'pending', hypothesis: example }
          end
        end

        status = answer ? 'unsupported' : 'restricted'
        { kind: 'unresolved', status: status, difference: reader.difference(packet) }.compact
      end

      def scoped(evidence)
        kind = evidence[:status] == 'conditional' ? 'scoped' : 'unresolved'
        rows = evidence[:conditions]&.map do |condition|
          origin = condition.dig(:grant, :origin)
          next condition unless origin

          condition.merge(source: origin == 'rbs' ? 'signature' : 'inference')
        end
        evidence.merge(kind: kind, conditions: rows).compact
      end

      def matched(proofs)
        proof = proofs.first
        return { kind: 'comparison', source: 'iseq' } if proof.changed.zero?

        source = Checker::KINDS.fetch(proof.flags)
        return { kind: 'internal', source: source, **paths(proof) } if proof.flags < Checker::STRING_CONVERSION

        # No source, binary strings, type reports or pending tickets enter
        # this bounded, pool-local cache. The main check always runs afresh.
        key = proofs.map(&:key)
        @cache.shift if @cache.length >= CACHE_SIZE
        @cache[key] ||= conditional(proofs, source)
      end

      def conditional(proofs, source)
        args = reader.sufficient(proofs)
        details = proofs.map { |proof| details_for(proof, args) }
        evidence = if details.one?
                     details.first
                   else
                     { projections: %w[before after].zip(details).map { |lines, row| row.merge(lines: lines) } }
                   end
        { kind: 'conditional', source: source, assume: args, contracts: args.map { |arg| contract(arg) }, **evidence }
      end

      def details_for(proof, args)
        return paths(proof) unless proof.site_mode?

        rows = reader.sites(proof, args)
        rows ? { sites: rows } : { details: 'unavailable' }
      end

      def paths(proof)
        return {} unless [8, Assumptions::PRESERVED_STACK].include?(proof.flags)

        facts = reader.guard_paths(proof, preserve: proof.flags == Assumptions::PRESERVED_STACK)
        facts ? { paths: facts } : { details: 'unavailable' }
      end

      def contract(arg)
        name = arg.partition(':').first
        origin = BUILTINS.include?(name) ? 'builtin' : 'user'
        description = { name: arg, origin: origin }
        description[:requires] = %w[completes reference state polls] if name == 'unobserved-repeat'
        description
      end
    end
  end
end
