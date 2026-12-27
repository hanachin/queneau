# frozen_string_literal: true

require 'benchmark'
require 'open3'

# Measure a single changed site after a long unchanged prefix. Compile
# outside the timing loop. Reuse a live checker, just like the CLI does.
def inputs(length)
  prefix = "touch(n)\n" * length
  ['n < 0', 'n.negative?'].map do |test|
    code = RubyVM::InstructionSequence.compile_prism("def check(n)\n#{prefix}#{test}\nend\n",
                                                     'example.rb', 'example.rb', 1, specialized_instruction: false)
    [code.to_binary, code.source_hash]
  end
end

def measure(input, output, pair, id)
  sizes = pair.flat_map { |bytes, hash| [bytes.bytesize, hash] }
  header = [id, 128, *sizes, 'numeric-predicates', 'number:n'].join(' ')
  Benchmark.realtime do
    input.write(header, "\n", *pair.map(&:first))
    result = output.gets
    abort "unexpected result #{result.inspect}" unless result == "#{id}:numeric-predicates:1\n"
  end
end

binary = ARGV.shift || File.expand_path('../.lake/build/bin/flow-check', __dir__)
sizes = ARGV.empty? ? [100, 1000, 3000, 5000, 10_000] : ARGV.map { |arg| Integer(arg) }
Open3.popen2(binary, '--ibf') do |input, output, process|
  abort 'missing IBF header' unless output.gets&.start_with?('ibf-v1 ')

  puts 'calls,median_seconds'
  sizes.each_with_index do |length, index|
    pair = inputs(length)
    times = 3.times.map { |i| measure(input, output, pair, (index * 3) + i) }
    puts "#{length},#{times.sort.fetch(1).round(5)}"
  end
  input.close
  abort 'checker failed' unless process.value.success?
end
