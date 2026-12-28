# frozen_string_literal: true

module Queneau
  module Lean
    # Pass the original IBF, including every offset, literal and byte of
    # padding. No Ruby bytecode parser or graph search participates here.
    Binary = Data.define(:bytes, :stamp) do
      def self.compile(source, path, **options)
        iseq = RubyVM::InstructionSequence.compile_prism(source, path, path, 1, options)
        new(iseq.to_binary.freeze, iseq.source_hash)
      end
    end

    Pending = Data.define(:before, :after, :flags, :sources)
    Shifted = Data.define(:original_at_new_lines, :candidate_at_old_lines, :sources)
    RejectedProjection = Data.define(:first, :second)

    # Verifier still handles source-level requirements such as comments
    # and __LINE__. Only Lean decides whether the compiled images match.
    class Candidate < Verifier
      def initialize(...)
        super
        unless @policy[:parsers] == %w[prism] && (@policy[:sources] - %w[iseq flow guards]).empty? &&
               @policy.values_at(:compare_line_numbers, :compare_local_variable_names, :compare_vcall).all?
          raise Error, 'invalid Lean comparison policy'
        end

        @flags = 0
        @flags |= 1 if @policy[:compare_node_ids]
        @flags |= 2 if @policy[:compare_trace_events]
        # Both graph checks include exact equality. Use the first one
        # requested, with guards as a fallback only if flow came first.
        graph = @policy[:sources].find { |source| source != 'iseq' }
        @flags |= 4 if graph == 'flow'
        @flags |= 8 if graph == 'guards'
      end

      private

      def first_match(_other, lines)
        @before ||= Binary.compile(original_lines.source, @path)
        Pending.new(@before, Binary.compile(lines.source, @path), @flags, @policy[:sources])
      end
    end

    # Without --lean, keep the ordinary verifier's exact order and policy.
    # Only failed source comparisons can reach the conditional proof.
    class Fallback < Verifier
      private

      def first_match(other, lines)
        result = super
        return result unless result.reason

        lines ||= SourceLines.new(other)
        return result unless original_lines.numbers.size == lines.numbers.size

        @original_names ||= SyntaxTree.local_names(@original.value)
        return result unless @original_names == SyntaxTree.local_names(other.value)

        pending(lines)
      end

      def pending(lines)
        if original_lines.shifted?(lines)
          return Shifted.new(original_lines.with_numbers(lines.numbers), lines.with_numbers(original_lines.numbers),
                             @policy[:sources])
        end

        @before ||= Binary.compile(original_lines.source, @path)
        Pending.new(@before, Binary.compile(lines.source, @path), nil, @policy[:sources])
      end
    end

    # Workers never own a subprocess or a pipe. The main Ractor checks every
    # packet before returning a usable match to the selector or Git verifier.
    class Worker
      def initialize(worker, checker, strict:, types: nil)
        @verifier_class = strict ? Candidate : Fallback
        @worker = worker
        @checker = checker
        @types = types
      end

      def parse(...)
        @worker.parse(...)
      end

      def verifier(text, path, **)
        @path = path
        @source = text
        @generic = nil
        @candidate = @worker.verifier(text, path, verifier_class: @verifier_class, **)
        self
      end

      def compare(text)
        result = @candidate.compare(text)
        return result if result.is_a?(Verifier::Result)
        return shifted(result, text) if result.is_a?(Shifted)

        decision = @checker.compare(result) do
          @generic ||= Binary.compile(@source, @path, specialized_instruction: false)
          [@generic, Binary.compile(text, @path, specialized_instruction: false)]
        end
        return decision unless decision.reason && @types && result.flags.nobits?(3)

        @types.compare(result, @path, @source, text, decision)
      rescue Error => e
        raise Error, "#{@path}: #{e.message}"
      end

      def difference(text)
        compare(text).reason
      end

      private

      # As in Bytecode::Comparison, use both real line-number sequences.
      # The specialized and generic images must come from the same pair.
      def shifted(pair, text)
        first = projected(@source, pair.candidate_at_old_lines, pair.sources)
        return rejected_projection(first) if first.reason

        second = projected(pair.original_at_new_lines, text, pair.sources)
        return rejected_projection(first, second) if second.reason || second.matched_by != first.matched_by
        return second unless first.evidence

        second.with(evidence: first.evidence + second.evidence)
      rescue SyntaxError
        Verifier::Result.new('compilation failed', nil)
      end

      def rejected_projection(first, second = nil)
        result = second || first
        result = Verifier::Result.new('ISeq', nil) unless result.reason
        return result unless first.evidence

        result.with(evidence: RejectedProjection.new(first, second))
      end

      def projected(left, right, sources)
        packet = Pending.new(Binary.compile(left, @path), Binary.compile(right, @path), nil, sources)
        @checker.compare(packet) do
          [left, right].map { |source| Binary.compile(source, @path, specialized_instruction: false) }
        end
      end
    end
  end
end
