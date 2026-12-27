# frozen_string_literal: true

require_relative 'effects'

# Diagnostic only. A requirement on a normal return is not evidence that
# the receiver has the assumed class or that its method meets the requirement.
module ContractAudit
  CHECKER = File.join(EffectAudit::ROOT, '.lake/build/bin/call-contracts').freeze

  # Project-wide hypotheses for explicit zero-argument calls only. This
  # measures coverage after proof search and cannot influence its result.
  class Assumptions
    def initialize(path)
      @given = JSON.parse(File.read(path))
      return if @given.is_a?(Hash) && @given.values.all? { |v| %w[non-nil non-false truthy].include?(v) }

      raise ArgumentError, "invalid return assumptions in #{path}"
    end

    def covering(contract)
      return unless contract.values_at(:flags, :argc, :keyword_ids) == [16, 0, []]

      given = @given[contract.fetch(:method)]
      given if contract.fetch(:sufficient).include?(given)
    end
  end

  class << self
    def run(files, assumptions: nil)
      rows = []
      pending = []
      Dir.mktmpdir('call-contracts') do |dir|
        File.open(File.join(dir, 'pairs'), 'w') do |io|
          EffectAudit::Decisions.new.each(files) do |entry, pair|
            rows << entry
            next unless entry[:status] == 'ISeq'

            io.puts save(dir, pending.size, pair)
            pending << entry
          end
        end
        diagnose(dir, pending, assumptions) unless pending.empty?
      end
      rows
    end

    def summary(rows)
      contracts = rows.filter_map { |row| row[:contract] }
      { total: rows.size, held_iseq: rows.count { |row| row[:status] == 'ISeq' },
        conditional: contracts.size, covered: rows.count { |row| row[:assumed] },
        requires: contracts.map { |c| c.fetch(:requires) }.tally }
    end

    private

    def save(dir, index, pair)
      [pair.before, pair.after].map.with_index do |text, side|
        binary = Queneau::Lean::Binary.compile(text, pair.path)
        name = "#{index}-#{side}.#{binary.stamp}"
        File.binwrite(File.join(dir, name), binary.bytes)
        name
      end.join(' ')
    end

    def diagnose(dir, pending, assumptions)
      out, status = Open3.capture2(CHECKER, dir)
      raise "contract audit failed: #{out}" unless status.success?

      lines = out.lines
      raise 'unexpected result count' unless lines.size == pending.size

      pending.zip(lines).each do |row, line|
        contract = JSON.parse(line, symbolize_names: true)
        next unless contract

        row[:contract] = contract
        given = assumptions&.covering(contract)
        row[:assumed] = given if given
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  assumptions = nil
  parser = OptionParser.new do |options|
    options.banner = 'Usage: ruby contracts.rb [--assume FILE.json] FILE.jsonl [...]'
    options.on('--assume FILE') { |path| assumptions = ContractAudit::Assumptions.new(path) }
  end
  parser.parse!(ARGV)
  abort parser.to_s if ARGV.empty?
  verbosity = $VERBOSE
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  rows = ContractAudit.run(ARGV, assumptions:)
  $VERBOSE = verbosity
  rows.each { |row| puts JSON.generate(row) }
  rows.group_by { |row| row[:safe] }.each do |safe, group|
    warn JSON.generate(safe: safe, **ContractAudit.summary(group))
  end
end
