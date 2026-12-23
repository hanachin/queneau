# frozen_string_literal: true

module Queneau
  # Prism distinguishes __LINE__ expressions from identical text in strings,
  # symbols, comments and method names. Locations use byte offsets.
  class SourceLines
    attr_reader :source, :numbers

    def initialize(parsed)
      @source = parsed.source.source
      @locations = locations(parsed)
      @numbers = @locations.map(&:start_line)
    end

    def shifted?(other)
      @numbers.size == other.numbers.size && @numbers != other.numbers
    end

    # For compilation only. Keep the real source for edits, AST and diagnostics.
    def with_numbers(numbers)
      copy = @source.dup
      @locations.zip(numbers).reverse_each do |location, line|
        next if line == location.start_line

        copy.bytesplice(location.start_offset, location.length, line.to_s)
      end
      copy
    end

    private

    def locations(parsed)
      return [] unless @source.include?('__LINE__')

      nodes = parsed.value.find_all { |node| node.type == :source_line_node }
      nodes.map(&:location).sort_by(&:start_offset)
    end
  end
end
