# frozen_string_literal: true

require_relative 'benchmark_sources'

module CopAudit
  # Inspect the methods in the *audit process*. Never evaluate the input
  # or load code it refers to. Equality here only identifies candidates.
  module LiteralAliases
    CLASSES = { integer_node: Integer, float_node: Float, string_node: String, array_node: Array }.freeze

    module_function

    def report(files, output)
      SourceBenchmark.each_pair(files) do |pair, row|
        item = compare(pair.before, pair.after)
        next unless item

        output.puts JSON.generate(row.slice(:cop, :id, :line, :safe).merge(item))
      end
    end

    def renamed(before, after)
      left = calls(before)
      right = calls(after)
      return unless left && right && left.size == right.size

      changed = left.zip(right).reject { |a, b| a.name == b.name }
      return unless changed.one?

      changed.first
    end

    def compare(before, after)
      pair = renamed(before, after)
      return unless pair

      a, b = pair
      type = CLASSES[a.receiver&.type]
      return unless type && type == CLASSES[b.receiver&.type]

      text = before.b
      span = a.message_loc
      text[span.start_offset...span.end_offset] = b.message_loc.slice.b
      return unless text == after.b

      { receiver: type.name, names: [a.name, b.name], lookup: lookup(type, a.name, b.name) }
    end

    def calls(source)
      result = Ruby::Prism.parse(source)
      return unless result.success?

      result.value.find_all { |node| node.type == :call_node && node.message_loc }
    end

    def lookup(type, before, after)
      return 'unavailable' unless type.public_method_defined?(before) && type.public_method_defined?(after)

      type.instance_method(before) == type.instance_method(after) ? 'same_definition' : 'different'
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby literal_aliases.rb FILE.jsonl [...]' if ARGV.empty?
  CopAudit::LiteralAliases.report(ARGV, $stdout)
end
