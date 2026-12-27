# frozen_string_literal: true

require_relative '../../lib/queneau'

module CopAudit
  # Experimental MRI 4.1 comparison. Only inspect changed, single-entry
  # records. Never load or execute the candidate bytecode.
  class ControlFlow
    RULES = %i[dead jump flip tail].freeze
    SUBSETS = (0..RULES.size).flat_map { |n| RULES.combination(n).to_a }.freeze

    def self.capture(source, path)
      Queneau::Bytecode.capture(source, path, parser: :prism, compare_local_variable_names: true)
    end

    def self.compare(before, after)
      graphs = decode(before, after, cycles: false)
      return { matches: [], stopped_at: graphs } if graphs.is_a?(Symbol)

      pairs = graphs.values.map { |a, b| [new(a), new(b)] }
      matches = SUBSETS.select do |rules|
        pairs.all? { |a, b| a.same?(b, rules) }
      end
      matches.empty? ? { matches: [], stopped_at: :graph } : { matches: matches }
    end

    def self.decode(...)
      Queneau::Bytecode::ControlFlow.decode(...)
    end

    def initialize(nodes)
      @nodes = nodes
      @dead = unreachable
    end

    def same?(other, rules)
      return false if !rules.include?(:dead) && @dead != other.dead

      signature(rules) == other.signature(rules)
    end

    protected

    attr_reader :dead

    # Intern identical suffixes from the exits up, then number reachable
    # nodes in traversal order. No unrolling or comparison by hash alone.
    def signature(rules)
      targets = {}
      intern = {}
      graph = {}
      @nodes.reverse_each do |pc, (label, edges)|
        children = edges.map { |dst| targets.fetch(dst) }
        if rules.include?(:jump) && label == ['jump', 0]
          targets[pc] = children.first
          next
        end
        node = orient(label, children, rules)
        id = rules.include?(:tail) ? (intern[node] ||= pc) : pc
        graph[id] = node
        targets[pc] = id
      end
      traverse(graph, targets.fetch(0))
    end

    private

    def unreachable
      seen = Set[0]
      @nodes.each { |pc, (_, edges)| seen.merge(edges) if seen.include?(pc) }
      @nodes.except(*seen)
    end

    # Edges are [taken, fallthrough]. Orient both tests as [truthy, falsey].
    def orient(label, children, rules)
      return [label, children] unless rules.include?(:flip) && label.first == 'branchunless'

      [['branchif', label.last], children.reverse]
    end

    def traverse(graph, start)
      order = [start]
      ids = { start => 0 }
      result = []
      order.each do |id|
        label, edges = graph.fetch(id)
        result << [label, edges.map { |dst| ids[dst] ||= order.push(dst).length - 1 }]
      end
      result
    end
  end
end
