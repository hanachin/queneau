# frozen_string_literal: true

require_relative '../../cop_audit/benchmark_sources'

# Static call sites are a way to prioritize investigation, never an acceptance
# criterion. Only Lean sees the IBF used to check the conditional theorem.
module EffectAudit
  ROOT = File.expand_path('..', __dir__).freeze
  CHECKER = File.join(ROOT, '.lake/build/bin/flow-check').freeze
  OBLIGATIONS = %w[receiver dispatch argument-conversion evaluation-count order
                   result-type result-identity exceptions effects].freeze

  # Keep body order and call data. A shared tail can reduce the number of
  # sites for a method even when every execution calls it just as often.
  class Sites
    def self.read(iseq)
      result = []
      queue = [iseq]
      until queue.empty?
        body = queue.shift
        result << body.to_a.fetch(13).grep(Array).flat_map { |instruction| calls(instruction) }
        body.each_child { |child| queue << child }
      end
      result
    end

    def self.calls(instruction)
      types = Queneau::Bytecode::Code::OPERANDS.fetch(instruction.first.to_s)
      types.each_char.with_index(1).filter_map do |kind, i|
        next unless kind == 'C'

        info = instruction.fetch(i)
        next unless info

        [instruction.first, info[:mid], info[:flag], info[:orig_argc], info[:kw_arg]]
      end
    end

    def self.counts(bodies)
      bodies.flatten(1).filter_map { |call| call[1] }.tally
    end

    def self.diff(left, right)
      a, b = [left, right].map { |body| read(body) }
      after = counts(b)
      fewer = counts(a).filter_map do |name, n|
        missing = n - after.fetch(name, 0)
        [name, missing] if missing.positive?
      end
      changed = [a.size, b.size].max.times.filter_map do |i|
        { body: i, before: a[i], after: b[i] } unless a[i] == b[i]
      end
      { fewer: fewer.to_h, changed: changed }
    end
  end

  # Share the production policy and the exact input order between audits.
  # Cop labels are kept for reporting only.
  class Decisions
    def initialize
      options = Queneau::ComparisonOptions.new
      parser = OptionParser.new
      options.register(parser)
      parser.parse(%w[--lean --sources=iseq,flow,guards])
      @policy = options.policy
    end

    def each(files)
      Queneau::VerificationPool.open(1, lean: CHECKER) do |pool|
        CopAudit::SourceBenchmark.each_pair(files) do |pair, row|
          status = pool.map([pair]) { |item, worker| verdict(worker, item) }.first
          yield row.slice(:id, :path, :line, :cop, :safe).merge(status: status), pair
        end
      end
    end

    private

    def verdict(worker, pair)
      result = worker.verifier(pair.before, pair.path, **@policy).compare(pair.after)
      result.reason || result.matched_by
    rescue Queneau::Unsupported, SyntaxError
      'unsupported'
    end
  end

  # Replay the production policy first. A conditional result never changes it.
  class Survey
    def initialize(dir)
      @dir = dir
      @pending = []
    end

    def run(files)
      rows = []
      File.open(File.join(@dir, 'pairs'), 'w') do |io|
        Decisions.new.each(files) do |entry, pair|
          status = entry[:status]
          inspect_pair(entry, pair, io) if status == 'ISeq' || status.start_with?('prism_')
          yield entry, pair if block_given?
          rows << entry
        end
      end
      classify
      rows
    end

    private

    def inspect_pair(entry, pair, io)
      bodies = [pair.before, pair.after].map do |text|
        RubyVM::InstructionSequence.compile_prism(text, pair.path, pair.path, 1)
      end
      entry.merge!(Sites.diff(*bodies))
      return unless entry[:status] == 'ISeq'

      entry[:unverified] = OBLIGATIONS unless entry[:changed].empty?
      return if entry[:fewer].empty?

      io.puts bodies.map.with_index { |body, i| save(body, i) }.join(' ')
      @pending << entry
    end

    def save(body, side)
      name = "#{@pending.size}-#{side}.#{body.source_hash}"
      File.binwrite(File.join(@dir, name), body.to_binary)
      name
    end

    def classify
      return if @pending.empty?

      out, status = Open3.capture2(File.join(ROOT, '.lake/build/bin/array-effects'), @dir)
      raise "array audit failed: #{out}" unless status.success?

      results = out.lines(chomp: true)
      raise 'unexpected result count' unless results.size == @pending.size

      @pending.zip(results).each do |row, kind|
        next if kind == '-'

        raise "unknown obligation #{kind}" unless %w[length size count].include?(kind)

        row[:conditional] = kind
      end
    end
  end

  def self.summary(rows)
    mismatches = rows.select { |r| r[:status] == 'ISeq' }
    fewer = mismatches.reject { |r| r[:fewer].empty? }
    { total: rows.size, status: rows.map { |r| r[:status] }.tally, fewer: fewer.size,
      conditional: fewer.filter_map { |r| r[:conditional] }.tally,
      by_cop: fewer.map { |r| r[:cop] }.tally.sort_by { |cop, n| [-n, cop] }.to_h }
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby effects.rb FILE.jsonl [...]' if ARGV.empty?
  verbosity = $VERBOSE
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  rows = Dir.mktmpdir('effects') { |dir| EffectAudit::Survey.new(dir).run(ARGV) }
  $VERBOSE = verbosity
  rows.each { |row| puts JSON.generate(row) }
  rows.group_by { |row| row[:safe] }.each do |safe, group|
    warn JSON.generate(safe: safe, **EffectAudit.summary(group))
  end
end
