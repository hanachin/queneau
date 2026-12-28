# frozen_string_literal: true

require_relative 'project'

module Queneau
  module Types
    # The class enclosing the method supplies a *candidate* implementation.
    # A runtime dispatch to it remains a premise, even for an implicit self.
    Site = Data.define(:path, :owner, :caller, :name, :span, :definition, :source) do
      def self.locate(project, path, site, side)
        project.index.locate(path, site, side)
      end

      def self.span(node)
        loc = node.location
        [loc.start_line, loc.start_column, loc.end_line, loc.end_column].freeze
      end
    end

    # Restrict the first adapter to plain, uniquely defined instance methods
    # in top-level classes. Never search for a send by method name or line.
    class Index
      DYNAMIC = %i[using refine include prepend extend module_eval class_eval instance_eval
                   class_exec module_exec instance_exec eval define_method define_singleton_method
                   alias_method remove_method undef_method method_missing send __send__ public_send
                   const_set remove_const attr attr_accessor attr_reader attr_writer autoload
                   require load require_relative].freeze
      UNSUPPORTED = %i[singleton_class_node alias_method_node undef_node
                       constant_write_node constant_path_write_node constant_target_node
                       constant_path_target_node constant_and_write_node constant_or_write_node
                       constant_operator_write_node constant_path_operator_write_node
                       constant_path_and_write_node constant_path_or_write_node].freeze

      attr_reader :classes

      def initialize(files)
        @classes = {}
        @roots = {}
        @definitions = {}
        @inherited = Set.new
        files.each { |path, text| index(path, text) }
      end

      def locate(path, site, side)
        owner, caller = @roots.fetch([path, site.fetch("root#{side}")]) { raise Unavailable, 'unknown method body' }
        raise Unavailable, 'inherited receiver' if @inherited.include?(owner)

        send = call(caller, site.fetch("node#{side}"))
        check_send(send, site)
        name = send.name.to_s
        source, definition = @definitions.fetch([owner, name]) { raise Unavailable, 'unknown dispatch' }
        raise Unavailable, 'unsupported parameters' if definition.parameters

        Site.new(path, owner, caller.name.to_s, name, Site.span(send), Site.span(definition), source)
      end

      private

      def index(path, text)
        root = Verifier.parse(text, path).value
        root.statements.body.each do |node|
          register(node, path) if node.type == :class_node
        rescue Unavailable => e
          raise Unavailable, "#{path}:#{node.location.start_line}: #{e.message}"
        end
        root.breadth_first_search do |node|
          check_node(node, path)
          false
        rescue Unavailable => e
          raise Unavailable, "#{path}:#{node.location.start_line}: #{e.message}"
        end
      rescue Unsupported
        raise Unavailable, "#{path}: unsupported Ruby input"
      end

      def register(node, path)
        raise Unavailable, 'unsupported class path' unless node.constant_path.type == :constant_read_node

        name = node.name.to_s
        raise Unavailable, 'reopened class' if @classes.key?(name)

        @classes[name] = node
        superclass(name, node.superclass) if node.superclass
        return unless node.body&.type == :statements_node

        node.body.body.each { |member| record(name, member, path) if member.type == :def_node }
      end

      def superclass(name, parent)
        raise Unavailable, 'dynamic superclass' unless parent.type == :constant_read_node

        @inherited.merge([name, parent.name.to_s])
      end

      def record(owner, node, path)
        key = [owner, node.name.to_s]
        raise Unavailable, 'unsupported singleton method' if node.receiver
        raise Unavailable, 'redefined method' if @definitions.key?(key)

        @definitions[key] = [path, node]
        @roots[[path, node.node_id]] = [owner, node]
      end

      def check_node(node, path)
        raise Unavailable, 'dynamic definition' if UNSUPPORTED.include?(node.type)

        case node.type
        when :call_node
          raise Unavailable, 'dynamic dispatch or refinement' if DYNAMIC.include?(node.name)
        when :class_node
          raise Unavailable, 'nested class' unless @classes[node.name.to_s].equal?(node)
        when :module_node
          raise Unavailable, 'unsupported module'
        when :def_node
          raise Unavailable, 'non-member definition' unless @roots.key?([path, node.node_id])
        end
      end

      def call(caller, id)
        todo = [caller.body].compact
        until todo.empty?
          node = todo.pop
          return node if node.node_id == id && node.type == :call_node
          next if %i[block_node lambda_node def_node].include?(node.type)

          todo.concat(node.compact_child_nodes)
        end
        raise Unavailable, 'unresolved call site'
      end

      def check_send(node, site)
        unless node.name.to_s == site['method'] && (node.receiver.nil? || node.receiver.type == :self_node)
          raise Unavailable, 'unresolved receiver'
        end

        flags = node.variable_call? ? 28 : 20
        return if site['flags'] == flags && site['argc'].zero? && !node.arguments && !node.block

        raise Unavailable, 'unsupported calling convention'
      end
    end
  end
end
