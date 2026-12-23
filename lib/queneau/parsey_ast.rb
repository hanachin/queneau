# frozen_string_literal: true

module Queneau
  # MRI exposes parse.y nodes by identity. Compare their structure directly,
  # without serializing inspect output, source coordinates or node IDs.
  module ParseyAST
    module_function

    # In MRI 4.1.0preview2 the :STR child is an interned, frozen string
    # even for a mutable literal. Use the flags from the syntax check.
    def literal_modes(parsed)
      return [] if parsed.magic_comments.empty?

      nodes = parsed.value.find_all do |node|
        node.respond_to?(:mutable?) || %i[shareable_constant_node constant_write_node
                                          constant_path_write_node].include?(node.type)
      end
      nodes.map do |node|
        case node.type
        when :shareable_constant_node then [node.literal?, node.experimental_copy?, node.experimental_everything?]
        when :constant_write_node, :constant_path_write_node then :assignment
        else [node.frozen?, node.mutable?]
        end
      end
    end

    def parse(source)
      RubyVM::AbstractSyntaxTree.parse(source, keep_script_lines: true)
    rescue SyntaxError
      nil
    end

    def match?(left, right)
      return false unless left && right

      before = [left]
      after = [right]
      until before.empty?
        lhs = before.pop
        rhs = after.pop
        return false unless lhs.instance_of?(rhs.class)

        case lhs
        when RubyVM::AbstractSyntaxTree::Node
          return false unless append_children?(lhs, rhs, before, after)
        when Array
          return false unless append?(lhs, rhs, before, after)
        else
          return false unless same_value?(lhs, rhs)
        end
      end
      true
    end

    def append_children?(lhs, rhs, before, after)
      return false unless lhs.type == rhs.type
      return true if lhs.type == :LINE # SourceLines checks __LINE__ on request.

      left = lhs.children
      right = rhs.children
      # The public children omit the brace flag and dynamic regexp options.
      return false if lhs.type == :HASH && braced?(lhs, left.first) != braced?(rhs, right.first)
      return false if lhs.type == :DREGX && lhs.source != rhs.source

      append?(left, right, before, after)
    end

    def braced?(node, entries)
      !entries || node.first_lineno != entries.first_lineno || node.first_column != entries.first_column
    end

    def append?(left, right, before, after)
      return false unless left.size == right.size

      before.concat(left)
      after.concat(right)
      true
    end

    def same_value?(lhs, rhs)
      case lhs
      when Float then [lhs].pack('G') == [rhs].pack('G')
      when Complex then same_value?(lhs.real, rhs.real) && same_value?(lhs.imaginary, rhs.imaginary)
      when String then lhs.encoding == rhs.encoding && lhs.eql?(rhs)
      when Regexp then lhs.options == rhs.options && same_value?(lhs.source, rhs.source)
      else lhs.eql?(rhs)
      end
    end
  end
end
