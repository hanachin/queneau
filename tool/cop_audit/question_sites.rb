# frozen_string_literal: true

require_relative '../../lib/queneau'

module CopAudit
  # Describe the syntax at the exact node numbers already requested by
  # the checker. A nearby definition never authorizes a type or a call.
  class QuestionSites
    def self.describe(path, sources, conditions)
      versions = sources.map { |text| new(Queneau::Verifier.parse(text, path).value) }
      conditions.map do |condition|
        site = condition.fetch('site')
        { before: versions.first.describe(site, 'Before'), after: versions.last.describe(site, 'After') }
      end
    end

    def initialize(root)
      @parents = {}
      @nodes = {}
      root.breadth_first_search do |node|
        @nodes[node.node_id] = node
        node.compact_child_nodes.each { |child| @parents[child.node_id] = node }
        false
      end
    end

    def describe(site, side)
      root = @nodes.fetch(site.fetch("root#{side}"))
      node = @nodes.fetch(site.fetch("node#{side}"))
      chain = ancestors(node)
      raise 'site outside its root' unless chain.include?(root)

      containers = chain.select { |n| %i[class_node module_node].include?(n.type) }
      name = site.fetch('method')
      { root: root.type, node: node.type, line: node.location.start_line,
        receiver: receiver(node, name), nesting: containers.reverse.map { |n| n.constant_path.slice },
        definitions: nearby(containers.first, name) }
    end

    private

    def ancestors(node)
      chain = []
      while node
        chain << node
        node = @parents[node.node_id]
      end
      chain
    end

    def receiver(node, name)
      return 'other' unless node.type == :call_node && node.name.to_s == name
      return 'implicit' unless node.receiver

      node.receiver.type
    end

    def nearby(container, name)
      return [] unless container&.body&.type == :statements_node

      container.body.body.filter_map do |node|
        node.location.start_line if node.type == :def_node && !node.receiver && node.name.to_s == name
      end
    end
  end
end
