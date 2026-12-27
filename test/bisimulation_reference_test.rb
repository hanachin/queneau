# frozen_string_literal: true

require_relative 'test_helper'
require_relative '../tool/cop_audit/bisimulation'

# Independent finite reference. Start with every possible pair of positions
# and remove pairs that cannot match, until no more can be removed.
class BisimulationReferenceTest < Minitest::Test
  POSITIONS = [0, 1].freeze
  PAIRS = POSITIONS.product(POSITIONS).freeze

  def test_all_pairs_of_two_node_graphs
    graphs = nodes.product(nodes).map { |first, second| { 0 => first, 1 => second } }
    assert_equal 225, graphs.size
    %i[strong weak].each do |mode|
      expected = mode == :weak ? graphs.map { |g| visible(g) } : graphs
      graphs.each_with_index do |left, i|
        graphs.each_with_index do |right, j|
          relation = CopAudit::Bisimulation::MODES.fetch(mode).new(left, right).relation
          assert_equal equivalent?(expected[i], expected[j]), !relation.nil? do
            [mode, left, right].inspect
          end
          next unless relation

          assert CopAudit::Bisimulation::MODES.fetch(mode).new(left, right).valid?(relation)
        end
      end
    end
  end

  private

  # Abstract graphs test the transition algorithm independently of MRI's
  # stack and bytecode layout. No graph here is loaded into the VM.
  def nodes
    result = [[['leave', 0], []]]
    %w[putnil putself jump].product(POSITIONS) { |name, dst| result << [[name, 0], [dst]] }
    %w[branchif branchunless].product(PAIRS) { |name, edges| result << [[name, 0], edges] }
    result
  end

  def visible(graph)
    graph.transform_values do |node|
      2.times { node = graph.fetch(node.last.first) if node.first.first == 'jump' }
      label, edges = node
      case label.first
      when 'jump' then nil # Both states form a silent loop or lead to one.
      when 'branchunless' then [:truth, [edges.last, edges.first]]
      when 'branchif' then [:truth, edges]
      else node
      end
    end
  end

  def equivalent?(left, right)
    pairs = PAIRS
    loop do
      remaining = pairs.select do |pos, dst|
        first = left.fetch(pos)
        second = right.fetch(dst)
        next false unless first && second && first.first == second.first

        (first.last.zip(second.last) - pairs).empty?
      end
      return pairs.include?([0, 0]) if remaining.size == pairs.size

      pairs = remaining
    end
  end
end
