# frozen_string_literal: true

require 'json'
require 'open3'

# Development-only bridge. Never load Lean in the gem or a verifier Ractor.
module FlowCheck
  # One long-lived subprocess for an entire audit.
  class Checker
    BINARY = File.expand_path('.lake/build/bin/flow-check', __dir__).freeze

    def self.open
      Open3.popen2(BINARY) do |stdin, stdout, process|
        result = yield new(stdin, stdout)
        stdin.close
        raise 'Lean checker failed' unless process.value.success?

        result
      end
    end

    # Keep the original PC keys and entire label, including the call table
    # fields. Compute the manifest independently of the decoded graph keys.
    def self.request(before, after, graphs, witness)
      left = before.first
      right = after.first
      raise 'ISeq counts differ' unless left.size == right.size

      changed = left.each_index.reject { |i| left[i] == right[i] }
      rows = graphs.map { |i, (a, b)| [i, [a.to_a, b.to_a]] }
      [left.size, changed, rows, witness]
    end

    def initialize(stdin, stdout)
      @stdin = stdin
      @stdout = stdout
    end

    def valid?(request)
      case query(JSON.generate(request))
      when 'yes' then true
      when 'no' then false
      else raise 'Lean rejected the input format'
      end
    end

    def query(line)
      raise ArgumentError, 'one JSON line required' if line.include?("\n")

      @stdin.puts(line)
      @stdin.flush
      @stdout.gets&.chomp || raise('Lean checker exited without a verdict')
    end
  end
end
