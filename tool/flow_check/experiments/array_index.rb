# frozen_string_literal: true

require 'json'

# Survey the index arithmetic in the extracted NegativeArrayIndex examples.
# Never run the examples or use these counts as a reason to accept a rewrite.
module ArrayIndex
  module_function

  def argument(source)
    call = Ruby::Prism.parse(source).value.statements.body.fetch(0)
    raise 'expected []' unless call.name == :[] && call.arguments.arguments.one?

    arg = call.arguments.arguments.first
    arg = arg.body.body.fetch(0) if arg.type == :parentheses_node
    arg
  end

  # Slice start and exclusive stop, normalized against the same stable size.
  def difference?(length, amount, range)
    return length < amount && amount <= 2 * length unless range

    first, inclusive = range
    first += length if first.negative?
    stop = (2 * length) - amount + (inclusive ? 1 : 0)
    length < amount && first.between?(0, length) && first < stop
  end

  def lookup(array, index, range)
    return array[index] unless range

    first, inclusive = range
    array[Range.new(first, index, !inclusive)]
  end

  def classify(arg)
    range = nil
    if arg.type == :range_node
      return 'range_dynamic' unless arg.left.type == :integer_node

      range = [arg.left.value, !arg.exclude_end?]
      arg = arg.right
    end
    raise 'expected a small negative integer' unless arg.type == :integer_node && arg.value.between?(-100, -1)

    count_differences(-arg.value, range)
  end

  def count_differences(amount, range)
    # The theorem excludes every length >= amount. Check each smaller size
    # against MRI, plus both the boundary and the next larger size.
    differences = (0..(amount + 1)).count do |n|
      array = Array.new(n, &:itself)
      different = lookup(array, n - amount, range) != lookup(array, -amount, range)
      raise 'model and Ruby disagree' if different != difference?(n, amount, range)

      different
    end
    "#{range ? 'range' : 'scalar'}_#{differences.zero? ? 'same' : 'different'}"
  end

  def survey(files)
    seen = Set.new
    files.each do |path|
      File.foreach(path) do |line|
        row = JSON.parse(line, symbolize_names: true)
        next unless row[:cop] == 'Style/NegativeArrayIndex' && row[:safe] == false

        versions = row.fetch(:versions)
        seen << [versions.first, versions.last]
      end
    end
    seen.map { |_left, right| classify(argument(right)) }.tally
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby array_index.rb FILE.jsonl [...]' if ARGV.empty?
  puts JSON.generate(ArrayIndex.survey(ARGV))
end
