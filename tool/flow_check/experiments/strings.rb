# frozen_string_literal: true

require_relative 'effects'

# Recompile both sources under three literal policies. Ruby only inventories
# call sites. The separate Lean executable checks the unmodified IBF pairs.
module StringAudit
  MODES = { default: nil, frozen: true, mutable: false }.freeze
  CHECKER = File.join(EffectAudit::ROOT, '.lake/build/bin/string-effects').freeze

  # Classify the producer immediately before dup/objtostring. No claim
  # about dynamic dispatch, reachability, or conversion of a user result.
  class Sites
    PRODUCERS = {
      putobject_INT2FIX_0_: 'Integer', putobject_INT2FIX_1_: 'Integer', putnil: 'NilClass',
      concatstrings: 'String', dupstring: 'String', dupchilledstring: 'String',
      newarray: 'Array', duparray: 'Array', newhash: 'Hash', duphash: 'Hash', newrange: 'Range'
    }.freeze

    def self.read(iseq)
      queue = [iseq]
      sites = []
      until queue.empty?
        body = queue.shift
        ops = body.to_a.fetch(13).grep(Array)
        ops.each_with_index do |op, i|
          EffectAudit::Sites.calls(op).each do |_, name, *|
            next unless name == :to_s

            sites << (op.first == :objtostring ? receiver(ops, i) : 'explicit')
          end
        end
        body.each_child { |child| queue << child }
      end
      sites.tally
    end

    def self.receiver(ops, index)
      return 'unknown' unless index >= 2 && ops[index - 1].first == :dup

      op, value = ops[index - 2]
      return value.class.name if op == :putobject

      PRODUCERS.fetch(op, 'unknown')
    end
  end

  # Hold the input corpus fixed while changing the compiler options.
  class Survey
    def initialize(dir)
      @dir = dir
      @rows = []
      @checks = []
    end

    def run(files)
      File.open(File.join(@dir, 'pairs'), 'w') do |io|
        Dir.mktmpdir('source-decisions') do |tmp|
          EffectAudit::Survey.new(tmp).run(files) do |entry, pair|
            next unless entry[:status] == 'ISeq' && entry[:fewer].key?(:to_s)

            @rows << collect(io, entry, pair)
          end
        end
      end
      classify
      @rows
    end

    private

    def collect(io, entry, pair)
      row = entry.slice(:cop, :id, :line, :path, :safe, :status)
      MODES.each do |key, frozen|
        bodies = [pair.before, pair.after].map do |src|
          RubyVM::InstructionSequence.compile_prism(src, pair.path, pair.path, 1, { frozen_string_literal: frozen })
        end
        row[:sites] = bodies.map { |body| Sites.read(body) } if key == :default
        io.puts bodies.map.with_index { |body, index| save(body, index) }.join(' ')
        @checks << [row, key]
      end
      row
    end

    def save(body, index)
      name = "#{@checks.size}-#{index}.#{body.source_hash}"
      File.binwrite(File.join(@dir, name), body.to_binary)
      name
    end

    def classify
      return if @checks.empty?

      out, status = Open3.capture2(CHECKER, @dir)
      raise "string audit failed: #{out}" unless status.success?

      lines = out.lines(chomp: true)
      raise 'unexpected result count' unless lines.size == @checks.size

      @checks.zip(lines).each do |(row, key), line|
        result, left, right = line.split
        raise "unknown outcome #{line}" unless right && %w[- conditional].include?(result)

        row[key] = { conditional: result == 'conditional', output: [left, right] }
      end
    end
  end

  def self.summary(rows)
    sites = [0, 1].map do |i|
      totals = Hash.new(0)
      rows.each { |row| row[:sites][i].each { |name, n| totals[name] += n } }
      totals
    end
    modes = MODES.keys.to_h do |key|
      counts = rows.map { |row| row[key][:output].join(' -> ') }.tally
      [key, { conditional: rows.count { |row| row[key][:conditional] }, output: counts }]
    end
    { pairs: rows.size, sites: sites, **modes }
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby strings.rb FILE.jsonl [...]' if ARGV.empty?
  verbosity = $VERBOSE
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  rows = Dir.mktmpdir('strings') { |dir| StringAudit::Survey.new(dir).run(ARGV) }
  $VERBOSE = verbosity
  rows.each { |row| puts JSON.generate(row) }
  rows.group_by { |row| row[:cop] }.each do |cop, group|
    warn JSON.generate(cop: cop, **StringAudit.summary(group))
  end
end
