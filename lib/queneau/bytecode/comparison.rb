# frozen_string_literal: true

module Queneau
  module Bytecode
    # One parser, one candidate. Exact and graph comparisons share the same
    # images, including both projections of shifted __LINE__ expressions.
    class Comparison
      def initialize(original, candidate, flow: Bisimulation, &compile)
        @original = original
        @candidate = candidate
        @flow = flow
        @compile = compile
        @shifted = original.shifted?(candidate)
      end

      def match?(source)
        return false if @failed
        return false unless matches?(source, *first)

        !@shifted || matches?(source, *second)
      rescue SyntaxError
        # An unavailable compilation cannot supply either kind of evidence.
        @failed = true
        false
      end

      private

      def first
        @first ||= [
          @compile.call(@original.source),
          @compile.call(@shifted ? @candidate.with_numbers(@original.numbers) : @candidate.source)
        ]
      end

      def second
        @second ||= [
          @compile.call(@original.with_numbers(@candidate.numbers)),
          @compile.call(@candidate.source)
        ]
      end

      def matches?(source, before, after)
        case source
        when 'iseq' then before == after
        when 'flow' then @flow.match?(before, after)
        else raise Error, "unknown bytecode comparison: #{source}"
        end
      end
    end
  end
end
