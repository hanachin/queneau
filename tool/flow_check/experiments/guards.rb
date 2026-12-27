# frozen_string_literal: true

require_relative '../../../lib/queneau'

module GuardAudit
  # Only inspect ISeq mismatches from the current --lean policy. Cop names
  # identify examples in the output and are never sent to the experiment.
  class Audit
    ROOT = File.expand_path('..', __dir__).freeze
    CHECKER = File.join(ROOT, '.lake/build/bin/flow-check').freeze

    def initialize(dir)
      @dir = dir
      options = Queneau::ComparisonOptions.new
      parser = OptionParser.new
      options.register(parser)
      parser.parse(['--lean'])
      @policy = options.policy
      @seen = Set.new
      @cases = []
      @baseline = Hash.new(0)
    end

    def run(files)
      File.open(File.join(@dir, 'pairs'), 'w') do |io|
        Queneau::VerificationPool.open(1, lean: CHECKER) do |pool|
          files.each do |file|
            File.foreach(file) do |line|
              row = JSON.parse(line, symbolize_names: true)
              next unless row[:safe] == false

              pool.map([row]) { |item, worker| collect(item, worker, io) }
            end
          end
        end
      end
      results = classify
      puts JSON.generate(unsafe: @baseline.values.sum, baseline: @baseline, patterns: results.tally)
    end

    private

    def collect(row, worker, io)
      versions = sources(row)
      left = versions.first
      right = versions.last
      return unless row[:path] || @seen.add?([row.fetch(:cop), left, right])

      path = row.fetch(:path, 'example.rb')
      verdict = compare(worker, left, right, path)
      @baseline[verdict] += 1
      raise "fixture skipped: #{row[:id]}" if row.key?(:expected) && verdict != 'ISeq'
      return unless verdict == 'ISeq'

      io.puts [write(left, path, 'a'), write(right, path, 'b')].join(' ')
      @cases << row.slice(:cop, :id, :path, :line, :expected)
    end

    def sources(row)
      row[:versions] || row.fetch(:versions_b64).map { |v| v.unpack1('m0').force_encoding('UTF-8') }
    end

    def compare(worker, left, right, path)
      result = worker.verifier(left, path, **@policy).compare(right)
      result.reason || result.matched_by
    rescue Queneau::Unsupported, SyntaxError
      'unsupported'
    end

    def write(source, path, side)
      binary = Queneau::Lean::Binary.compile(source, path)
      name = "#{@cases.size}#{side}.#{binary.stamp}"
      File.binwrite(File.join(@dir, name), binary.bytes)
      name
    end

    def classify
      output, status = Open3.capture2('lake', 'env', 'lean', '--run', 'experiments/Guards.lean', @dir, chdir: ROOT)
      raise "guard audit failed: #{output}" unless status.success?

      results = output.lines(chomp: true)
      raise 'unexpected result count' unless results.size == @cases.size

      @cases.zip(results).each do |row, pattern|
        raise "unexpected pattern for #{row}" unless row.fetch(:expected, pattern) == pattern

        puts JSON.generate(row.merge(pattern: pattern)) unless pattern == '-'
      end
      results
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby guards.rb FILE.jsonl [...]' if ARGV.empty?
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  Dir.mktmpdir('guard-audit') { |dir| GuardAudit::Audit.new(dir).run(ARGV) }
end
