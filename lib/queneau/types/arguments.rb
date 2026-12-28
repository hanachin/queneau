# frozen_string_literal: true

module Queneau
  module Types
    # The address already carries a checked VM path. Match it to the
    # required formal parameters of the two exact Prism definitions.
    Arguments = Data.define(:count) do
      def key(name)
        count.zero? ? name : "#{name}/#{count}"
      end

      def self.at(site, side, root, send, definition)
        raise Unavailable, 'unsupported calling convention' if send.block
        raise Unavailable, 'unsupported calling convention' unless site['flags'] == (send.variable_call? ? 28 : 20)

        n = site.fetch('argc')
        if n.zero?
          raise Unavailable, 'unexpected arguments' if send.arguments || definition.parameters || site['forwarded']
        else
          check_forwarding(site, side, root, send, definition)
        end
        new(n)
      end

      def self.binding(site, side, root, definition)
        owner, caller = root
        row = site['forwarded']
        raise Unavailable, 'unproven argument reads' unless row.is_a?(Hash)
        unless row['owner'] == owner && row['caller'] == caller.name.to_s && row["root#{side}"] == definition.node_id
          raise Unavailable, 'wrong forwarding definition'
        end

        row
      end

      def self.check_forwarding(site, side, root, send, definition)
        row = binding(site, side, root, definition)
        caller = root.last
        n = site.fetch('argc')
        inputs = required(caller, n)
        raise Unavailable, 'different parameters' unless required(definition, n) == row['parameters']
        raise Unavailable, 'different caller inputs' unless inputs == row['inputs'] && reads(send) == inputs

        slots = inputs.map { |name| caller.locals.reverse.index(name.to_sym) }
        raise Unavailable, 'different local slots' unless slots.none?(nil) && slots == row['slots']
      end

      def self.required(method, size)
        args = method.parameters
        unless args && args.requireds.size == size && args.compact_child_nodes == args.requireds &&
               args.requireds.all? { |node| node.type == :required_parameter_node }
          raise Unavailable, 'unsupported parameters'
        end

        args.requireds.map { |node| node.name.to_s }
      end

      def self.reads(send)
        send.arguments&.arguments&.map do |arg|
          raise Unavailable, 'unsupported argument' unless arg.type == :local_variable_read_node && arg.depth.zero?

          arg.name.to_s
        end
      end
    end
  end
end
