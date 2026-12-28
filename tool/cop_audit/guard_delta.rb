# frozen_string_literal: true

require 'json'
require_relative 'guard_cases'

module CopAudit
  # Compare decisions only for actual corrections and count each witness once.
  # Keep the original three return profiles separate from the extra experiments.
  module GuardDelta
    DECISION = %i[matched_by with_preserved_stack].freeze
    IDENTITY = %i[index use source safe all].freeze

    def self.read(file)
      result = {}
      File.foreach(file) do |line|
        row = JSON.parse(line, symbolize_names: true)
        next if row[:use] == 'value'

        id = row.fetch(:index)
        raise "duplicate case #{id}" if result.key?(id)

        result[id] = row
      end
      result
    end

    def self.status(row)
      return 'plain' if row.fetch(:matched_by)

      row.fetch(:with_preserved_stack) ? 'stack' : 'held'
    end

    def self.witness(base, extra, resume)
      return 'baseline' if base.fetch(:differences).positive?
      return 'second_nil' if extra.fetch(:differences).positive?
      return 'resumption' if resume && resume[:slot] && resume[:poll].positive?
      return 'polls' if resume

      'none'
    end

    def self.validate(id, base, current, extra)
      raise "different inputs or observations #{id}" unless base.except(*DECISION) == current.except(*DECISION)
      raise "different experiment #{id}" unless extra.slice(*IDENTITY, *DECISION) == current.slice(*IDENTITY, *DECISION)
      raise "wrong fixture #{id}" unless current.fetch(:source) == GuardCases.source(id, :condition)
      return unless current.fetch(:all)

      raise "missing baseline #{id}" unless current[:profiles].keys.sort == %i[always_nil first_nil itself]
      raise "missing second call #{id}" unless extra[:profiles].keys == [:second_nil]
    end

    def self.transition(id, before, after, extra, write)
      difference = witness(before, extra, write)
      to = status(after)
      raise "accepted a difference #{id}" if difference != 'none' && to != 'held'

      [status(before), to, difference]
    end

    def self.ids_for(*inputs)
      ids = GuardCases::CASES.each_index.to_a
      raise 'missing cases' unless inputs.all? { |rows| rows.keys.sort == ids }

      ids
    end

    def self.contrast(writes, id)
      row = writes.delete(id) { raise "missing resumption #{id}" }
      row.fetch(:contrast)
    end

    def self.group(base, now, extra, writes)
      groups = Hash.new { |h, key| h[key] = [] }
      ids_for(base, now, extra).each do |id|
        validate(id, base[id], now[id], extra[id])
        next unless now[id][:all]

        groups[transition(id, base[id], now[id], extra[id], contrast(writes, id))] << id
      end
      raise 'unknown case on resumption' unless writes.empty?

      groups
    end

    def self.run(baseline, current, second, resumes)
      inputs = [baseline, current, second, resumes].map { |file| read(file) }
      group(*inputs).map do |(from, to, difference), cases|
        { from: from, to: to, witness: difference, count: cases.size, indices: cases }
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby guard_delta.rb BASE CURRENT SECOND_NIL RESUMES' unless ARGV.size == 4
  puts JSON.generate(CopAudit::GuardDelta.run(*ARGV))
end
