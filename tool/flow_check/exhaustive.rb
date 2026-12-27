# frozen_string_literal: true

require_relative 'checker'
require_relative '../../lib/queneau'

module FlowCheck
  # Enumerate every possible relation containing the entry pair, independently
  # of how Ruby searches for a witness. The graphs include loops and forks.
  class Exhaustive
    POSITIONS = [0, 1].freeze
    PAIRS = POSITIONS.product(POSITIONS).freeze
    RELATIONS = (0...8).map do |mask|
      [PAIRS.first, *PAIRS.drop(1).select.with_index { |_, i| mask[i] == 1 }]
    end.freeze

    def initialize(checker)
      @checker = checker
      @stats = Hash.new(0)
    end

    def run
      nodes = [[['leave', 0], []]]
      %w[putnil putself jump].product(POSITIONS) { |name, dst| nodes << [[name, 0], [dst]] }
      %w[branchif branchunless].product(PAIRS) { |name, edges| nodes << [[name, 0], edges] }
      graphs = nodes.product(nodes).map { |a, b| { 0 => a, 1 => b } }
      graphs.product(graphs) { |left, right| compare(left, right) }
      @stats
    end

    private

    def compare(left, right)
      pair = Queneau::Bytecode::Bisimulation.new(left, right)
      rows = [[0, [left.to_a, right.to_a]]]
      valid = RELATIONS.count do |relation|
        verdict = @checker.valid?([1, [0], rows, [[0, relation]]])
        raise "checker disagreement: #{[left, right, relation]}" unless verdict == pair.valid?(relation)

        verdict
      end
      raise "search disagreement: #{[left, right]}" unless valid.positive? == !pair.relation.nil?

      @stats[:graphs_compared] += 1
      @stats[:matching_graphs] += 1 if valid.positive?
      @stats[:relations] += RELATIONS.length
      @stats[:accepted_relations] += valid
    end
  end
end

if $PROGRAM_NAME == __FILE__
  results = FlowCheck::Checker.open { |checker| FlowCheck::Exhaustive.new(checker).run }
  puts JSON.generate(results)
end
