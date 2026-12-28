# frozen_string_literal: true

module Queneau
  module Types
    # Match the child of the retained send to the literal block in
    # each source. Captures and nonlocal exits are checked in the IBF.
    module LiteralBlock
      module_function

      def check(site, side, body)
        unless body.type == :block_node && body.parameters.nil? && body.locals.empty? &&
               site.dig('forwarded', "block#{side}") == body.node_id
          raise Unavailable, 'unresolved block'
        end
      end

      def parameter?(args, name)
        return args.block.nil? if name.nil?

        args.block&.type == :block_parameter_node && args.block.name&.to_s == name
      end
    end

    # Positionals and keywords are different grants, even though both
    # occupy value slots and both count towards argc in MRI.
    Arguments = Data.define(:count, :keywords, :block) do
      def key(name)
        return name if count.zero? && keywords.empty? && !block

        base = "#{name}/#{count}"
        base += '/block' if block
        keywords.empty? ? base : "#{base}/kw/#{keywords.join('/')}"
      end

      def self.at(site, side, root, send, definition)
        keys = site.fetch('keywords', [])
        n = site.fetch('argc')
        args = new(n - keys.length, keys, site.key?('block'))
        args.check_call(site, send, side)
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

      def check_call(site, send, side)
        flags = send.variable_call? ? 28 : 20
        flags = 4 if block
        flags = 36 if keywords.any?
        raise Unavailable, 'unsupported calling convention' if site['flags'] != flags || count.negative?
        raise Unavailable, 'block presence mismatch' if send.block.nil? == block

        LiteralBlock.check(site, side, send.block) if block
      end

      def check_forwarding(row, caller, send, definition)
        from = row.fetch('inputKeywords')
        inputs = required(caller, from)
        params = required(definition, keywords, row['blockParameter'])
        raise Unavailable, 'different parameters' unless params == row['parameters']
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

      def required(method, keys, parameter = nil)
        args = method.parameters
        raise Unavailable, 'unsupported parameters' unless required_only?(args) && LiteralBlock.parameter?(args,
                                                                                                           parameter)

        names = (args.requireds + args.keywords).map { |node| node.name.to_s }
        unless names.size == count + keywords.length && names.drop(args.requireds.size) == keys
          raise Unavailable, 'different keyword parameters'
        end

        names
      end

      def required_only?(args)
        args && args.compact_child_nodes == args.requireds + args.keywords + [args.block].compact &&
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
