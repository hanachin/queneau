# frozen_string_literal: true

module Queneau
  module Types
    # Positionals and keywords are different grants, even though both
    # occupy value slots and both count towards argc in MRI.
    Arguments = Data.define(:count, :keywords) do
      def key(name)
        return "#{name}/#{count}/kw/#{keywords.join('/')}" if keywords.any?

        count.zero? ? name : "#{name}/#{count}"
      end

      def self.at(site, side, root, send, definition)
        keys = site.fetch('keywords', [])
        n = site.fetch('argc')
        args = new(n - keys.length, keys)
        args.check_call(site, send)
        if n.zero?
          raise Unavailable, 'unexpected arguments' if send.arguments || definition.parameters || site['forwarded']
        else
          row = binding(site, side, root, definition)
          args.check_forwarding(row, root.last, send, definition)
        end
        args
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

      def check_call(site, send)
        flags = send.variable_call? ? 28 : 20
        flags = 36 if keywords.any?
        raise Unavailable, 'unsupported calling convention' if send.block || site['flags'] != flags || count.negative?
      end

      def check_forwarding(row, caller, send, definition)
        from = row.fetch('inputKeywords')
        inputs = required(caller, from)
        raise Unavailable, 'different parameters' unless required(definition, keywords) == row['parameters']
        raise Unavailable, 'different caller inputs' unless inputs == row['inputs'] && reads(send) == inputs
        raise Unavailable, 'different local slots' unless slots(caller, inputs, from) == row['slots']
      end

      private

      # MRI inserts a hidden bits slot after keyword parameters.
      def slots(caller, inputs, from)
        variables = caller.locals.dup
        variables.insert(inputs.length, nil) if from.any?
        indices = variables.reverse.each_with_index.to_h
        inputs.map { |name| indices.fetch(name.to_sym) { raise Unavailable, 'missing input slot' } }
      end

      def required(method, keys)
        args = method.parameters
        raise Unavailable, 'unsupported parameters' unless required_only?(args)

        names = args.compact_child_nodes.map { |node| node.name.to_s }
        unless names.size == count + keywords.length && names.drop(args.requireds.size) == keys
          raise Unavailable, 'different keyword parameters'
        end

        names
      end

      def required_only?(args)
        args && args.compact_child_nodes == args.requireds + args.keywords &&
          args.requireds.all? { |node| node.type == :required_parameter_node } &&
          args.keywords.all? { |node| node.type == :required_keyword_parameter_node }
      end

      def reads(send)
        values = send.arguments&.arguments
        raise Unavailable, 'missing inputs' unless values

        args = values.take(count)
        tail = values.drop(count)
        if keywords.any?
          args.concat(keyword_values(tail))
        elsif tail.any?
          raise Unavailable, 'unexpected keyword'
        end
        args.map do |arg|
          raise Unavailable, 'unsupported argument' unless arg.type == :local_variable_read_node && arg.depth.zero?

          arg.name.to_s
        end
      end

      def keyword_values(tail)
        unless tail.one? && tail.first.type == :keyword_hash_node && tail.first.elements.size == keywords.size
          raise Unavailable, 'unsupported keyword arguments'
        end

        tail.first.elements.zip(keywords).map do |pair, key|
          unless pair.type == :assoc_node && pair.key.type == :symbol_node && pair.key.unescaped == key
            raise Unavailable, 'different keyword names'
          end

          pair.value
        end
      end
    end
  end
end
