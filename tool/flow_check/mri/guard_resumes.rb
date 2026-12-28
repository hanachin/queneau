# frozen_string_literal: true

require_relative '../../cop_audit/guard_cases'

# Compile only the fixed methods shared with guard_matrix. Optional JSON
# input supplies expected IDs and decisions, never source for execution.
class GuardResumes
  PATH = '<queneau-vm-test>'
  INPUTS = { tt: [true, true], tf: [true, false], ft: [false, true], ff: [false, false] }.freeze
  INDICES = CopAudit::GuardCases::CASES.each_index.select do |i|
    CopAudit::GuardCases::CASES[i].last == '&.respond_to?(audit)'
  end.freeze

  def remember(scope)
    @queneau_scope = scope
  end

  def audit
    @calls += 1
    :itself
  end

  def run(args)
    @calls = 0
    result = f(*args)
    state = %i[x y].map { |slot| @queneau_scope.local_variable_get(slot).inspect }
    [result.inspect, @calls, *state].join(' ')
  end

  def self.samples
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    INDICES.each do |index|
      src = CopAudit::GuardCases.source(index, :condition)
      [src, src.sub('&.', '.')].each_with_index do |body, side|
        RubyVM::InstructionSequence.compile_prism("class GuardResumes; #{body}end", PATH, PATH, 1, options).eval
        INPUTS.each do |name, args|
          warn "S #{index} #{side} #{name}"
          warn "R #{new.run(args)}"
        end
      end
    end
  end

  def self.differences(rows)
    abort 'missing samples' unless rows.size == INDICES.size * INPUTS.size * 2
    INDICES.each_with_object({}) do |i, diff|
      INPUTS.each_key do |input|
        a, b = [0, 1].map { |side| rows.fetch([i.to_s.to_sym, side, input]) }
        abort 'no result' unless a.last && b.last
        diff[i] ||= { input: input, before: a, after: b } unless a == b
      end
    end
  end

  def self.compare(ruby)
    seen = {}
    [[nil, 0], ['x', 1], ['y', 1], ['x', 2], ['y', 2]].each do |slot, inject|
      results = [false, true].map do |specialized|
        rows = BranchSamples.collect(ruby, __FILE__, inject, jumps: true, specialized: specialized, write: slot)
        differences(rows)
      end
      abort 'specialization changed a witness' unless results.first == results.last
      results.first.each { |i, witness| seen[i] ||= witness.merge(slot: slot, poll: inject) }
    end
    seen
  end

  def self.candidates(file)
    rows = File.foreach(file).filter_map do |line|
      row = JSON.parse(line, symbolize_names: true)
      row if row[:use] == 'condition' && row[:all]
    end
    abort 'different sample set' unless rows.map { |row| row[:index] }.sort == INDICES
    rows
  end

  def self.check(contrasts, file)
    candidates(file).each do |row|
      index = row.fetch(:index)
      abort "changed fixture #{index}" unless row.fetch(:source) == CopAudit::GuardCases.source(index, :condition)
      next unless row[:matched_by] || row[:with_preserved_stack]

      abort "accepted different outcomes for #{index}" if contrasts.key?(index)
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  GuardResumes.samples
elsif $PROGRAM_NAME == __FILE__
  require 'json'
  require 'open3'
  require_relative 'branch_samples'
  contrasts = GuardResumes.compare(ARGV.fetch(0))
  abort 'expected a changed local after a poll' unless contrasts.dig(413, :slot) == 'y'
  abort 'changed a receiver already on the stack' if contrasts.key?(434)
  if ARGV[1]
    GuardResumes.check(contrasts, ARGV.fetch(1))
    GuardResumes::INDICES.each { |index| puts JSON.generate(index: index, contrast: contrasts[index]) }
  else
    puts "#{GuardResumes::INDICES.size} guards, #{contrasts.size} contrasts including writes on resumption"
  end
end
