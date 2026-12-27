# frozen_string_literal: true

module Queneau
  module Bytecode
    # Strong bisimulation: all reachable operations must agree, including
    # jump instructions. The witness is local to one comparison and is
    # checked before the caller sees a match.
    class Bisimulation
      def self.match?(before, after)
        graphs = ControlFlow.decode(before, after)
        graphs.is_a?(Hash) && !certify(graphs).nil?
      end

      def self.certify(graphs)
        proof = graphs.map do |index, (left, right)|
          pairs = new(left, right).relation
          return nil unless pairs

          [index, pairs]
        end
        raise Error, 'invalid control-flow witness' unless valid?(graphs, proof)

        proof
      end

      def self.valid?(graphs, proof)
        return false unless graphs.is_a?(Hash) && proof.is_a?(Array) && proof.size == graphs.size

        graphs.zip(proof).all? do |(index, pair), row|
          row.is_a?(Array) && row.size == 2 && index.eql?(row.first) && new(*pair).valid?(row.last)
        end
      end

      def initialize(left, right)
        @left = left
        @right = right
      end

      # Explore pairs from the entry. Seen pairs close loops. One position
      # may correspond to several positions in the other graph.
      def relation
        pending = [[0, 0]]
        seen = Set.new
        until pending.empty?
          pair = pending.pop
          next unless seen.add?(pair)

          label, edges = observation(@left, pair.first)
          other, successors = observation(@right, pair.last)
          return unless label && label == other && edges.size == successors.size

          pending.concat(edges.zip(successors))
        end
        seen.to_a
      end

      # Check entry and closure against the original graphs. Do not rely
      # on the traversal, its order, or the generator's observations.
      def valid?(pairs)
        return false unless pairs.is_a?(Array)

        relation = pairs.to_set
        relation.include?([0, 0]) && relation.all? do |pair|
          pair.is_a?(Array) && pair.size == 2 && closed?(pair, relation)
        end
      end

      private

      def observation(graph, position)
        graph.fetch(position)
      end

      def closed?(pair, relation)
        label, edges = @left[pair.first]
        other, successors = @right[pair.last]
        return false unless label && label == other && edges.size == successors.size

        edges.each_index.all? { |i| relation.include?([edges[i], successors[i]]) }
      end
    end
  end
end
