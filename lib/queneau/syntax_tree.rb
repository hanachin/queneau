# frozen_string_literal: true

module Queneau
  # Reuse Prism's syntax check. Parse with parse.y only when requested.
  class SyntaxTree
    # Include scopes eliminated by the compiler. Prism's find_all visits
    # breadth first, so parentheses can move a block past unrelated scopes.
    # Follow child order, retaining only the enclosing scopes in each path.
    def self.local_names(root)
      tables = []
      pending = [[root, nil]]
      until pending.empty?
        node, scope = pending.pop
        # BlockParametersNode#locals contains nodes, not a symbol table.
        if node.respond_to?(:locals) && node.type != :block_parameters_node
          scope = [scope, node.type, node.respond_to?(:name) ? node.name : nil]
          tables << [scope, node.locals] unless node.locals.empty?
        end
        node.compact_child_nodes.reverse_each { |child| pending << [child, scope] }
      end
      tables
    end

    def initialize(original)
      @original = original
    end

    def match?(other, parser)
      parser == :prism ? prism_match?(other) : parsey_match?(other)
    end

    private

    def prism_match?(other)
      return false unless @original.value === other.value # rubocop:disable Style/CaseEquality

      # FloatNode#=== treats -0.0 and +0.0 as equal. The sign survives in
      # the VM, including inside imaginary literals and nested expressions.
      @floats ||= float_bits(@original)
      @floats == float_bits(other)
    end

    def float_bits(parsed)
      parsed.value.find_all { |node| node.type == :float_node }.map(&:value).pack('G*')
    end

    def parsey_match?(other)
      @parsey_ast = ParseyAST.parse(@original.source.source) unless defined?(@parsey_ast)
      return false unless @parsey_ast && ParseyAST.match?(@parsey_ast, ParseyAST.parse(other.source.source))

      @literal_modes ||= ParseyAST.literal_modes(@original)
      @literal_modes == ParseyAST.literal_modes(other)
    end
  end
end
