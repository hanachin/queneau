# frozen_string_literal: true

require 'fileutils'
require 'open3'
require 'tmpdir'
require_relative '../../lib/queneau'

module CopAudit
  # Replay a hand-labelled inventory to measure interactions. No decision
  # here goes through the verifier or writes to the project being measured.
  class HeldScenarios
    INVENTORY = File.expand_path('../../doc/held-assumptions.csv', __dir__)
    FIELDS = %i[path line column cop].freeze
    STAGES = [
      %w[raise], %w[lstat], %w[program-name hash-key slice], %w[zero], %w[literal-first],
      %w[reverse-zero string-first], %w[english], %w[load-english]
    ].map(&:freeze).freeze

    def initialize(input)
      @inspector = Queneau::Inspector.new([])
      @sources = Dir['lib/*.rb'].to_h { |path| [path, File.read(path)] }
      @targets = @sources.keys - %w[lib/erb.rb lib/mkmf.rb lib/securerandom.rb]
      @groups = load_inventory(input)
    end

    def run(output)
      Dir.mktmpdir('held-scenarios') do |dir|
        Dir.mkdir(File.join(dir, 'lib'))
        FileUtils.cp('.rubocop.yml', dir)
        recount(dir, 0)
        count = 0
        STAGES.each do |stage|
          stage.each do |group|
            @groups.fetch(group).sort_by { |row| row.values_at(:path, :line, :column) }.reverse_each do |row|
              output.puts JSON.generate(step(row))
              count += 1
            end
          end
          recount(dir, count)
        end
      end
    end

    private

    def load_inventory(input)
      inventory = File.readlines(INVENTORY, chomp: true).drop(1)
      rows = File.foreach(input).map { |line| JSON.parse(line, symbolize_names: true) }
      raise 'different inventory size' unless inventory.size == rows.size

      inventory.zip(rows).map { |line, row| label_row(line, row) }.group_by { |row| row[:group] }
    end

    def label_row(line, row)
      label, _, group = line.rpartition(',')
      raise 'different inventory' unless label == row.values_at(*FIELDS).join(',')
      raise 'different input' unless row[:versions].first == @sources.fetch(row[:path])

      row.except(:versions).merge(group:)
    end

    # Re-run on the current source. A change inside a raise may have shifted
    # on the same line. For multiple offenses on one line require the column.
    def step(row)
      path, cop, line = row.values_at(:path, :cop, :line)
      source = @sources.fetch(path)
      _, fixes = @inspector.send(:investigate, path, source, [cop])
      matches = fixes.select { |fix| fix.line == line && fix.cop_name == cop }
      matches.select! { |fix| fix.column + 1 == row[:column] } unless matches.one?
      raise "ambiguous or absent correction #{row}" unless matches.one?

      corrected = matches.first.corrector.rewrite
      raise 'empty correction' if corrected == source

      RubyVM::InstructionSequence.compile_prism(corrected, path, path, 1)
      @sources[path] = corrected
      row.merge(versions: [source, corrected])
    end

    def recount(dir, count)
      @sources.each { |path, source| File.write(File.join(dir, path), source) }
      offenses = inspect_copy(dir)
      unsafe = offenses.select { |o| o.dig('correction', 'safe') == false }
      safe = offenses.count { |o| o.dig('correction', 'safe') == true }
      by_cop = unsafe.map { |o| o['cop_name'] }.tally
      warn JSON.generate(applied: count, unsafe: unsafe.size, safe:, by_cop:)
    end

    def inspect_copy(dir)
      cmd = [RbConfig.ruby, Gem.bin_path('rubocop', 'rubocop'), '--no-parallel', '--cache', 'false', '-f', 'json']
      out, err, status = Open3.capture3(*cmd, chdir: dir)
      raise err unless [0, 1].include?(status.exitstatus)

      files = JSON.parse(out).fetch('files').select { |f| @targets.include?(f.fetch('path')) }
      raise 'different targets' unless files.size == 32

      files.flat_map { |file| file.fetch('offenses') }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby held_scenarios.rb REAL.jsonl' unless ARGV.one?

  CopAudit::HeldScenarios.new(ARGV.first).run($stdout)
end
