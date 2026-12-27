# frozen_string_literal: true

require_relative 'control_flow'

module CopAudit
  # Exploratory comparison on both sides. The Lean decision separately
  # checks each extra forward jump under an explicit interrupt contract.
  module Bisimulation
    Strong = Queneau::Bytecode::Bisimulation

    # Compare truth-value successors and follow event-free jumps.
    class Weak < Strong
      private

      def observation(graph, position)
        seen = Set.new
        while seen.add?(position)
          label, edges = graph.fetch(position)
          return [['branchif', label.last], edges.reverse] if label.first == 'branchunless'
          return [label, edges] unless label == ['jump', 0]

          position = edges.first
        end
        nil # A silent cycle cannot witness progress to an observable step.
      end

      def closed?(pair, relation)
        label, edges = step(@left, pair.first)
        other, successors = step(@right, pair.last)
        return false unless label && other && edges.size == successors.size

        if label != other
          return false unless opposites?(label, other)

          successors = successors.reverse
        end
        edges.each_index.all? { |i| relation.include?([edges[i], successors[i]]) }
      end

      def opposites?(left, right)
        left.last == right.last && [left.first, right.first].sort == %w[branchif branchunless]
      end

      def step(graph, position)
        graph.size.times do
          node = graph[position]
          return node unless node && node.first == ['jump', 0]

          position = node.last.first
        end
        nil
      end
    end

    MODES = { strong: Strong, weak: Weak }.freeze

    def self.compare(before, after)
      graphs = ControlFlow.decode(before, after, cycles: true)
      return { stopped_at: graphs } if graphs.is_a?(Symbol)

      MODES.each do |mode, algorithm|
        proof = algorithm.certify(graphs)
        return { mode: mode, proof: proof } if proof
      end
      { stopped_at: :graph }
    end

    def self.valid?(graphs, mode, proof)
      MODES.key?(mode) && MODES.fetch(mode).valid?(graphs, proof)
    end
  end
end
