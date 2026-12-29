# frozen_string_literal: true

require_relative 'snapshot'

module CopAudit
  # Select gains between two snapshots with identical inputs and checker.
  # Replay the displayed declarations alone. Then withdraw named terms
  # from the entire larger policy, so alternatives remain available.
  class NamedTrials
    attr_reader :full

    def initialize(checker, input, basic, named)
      @checker = File.realpath(checker)
      @groups = Hash.new { |groups, laws| groups[laws] = [] }
      @binary = Digest::SHA256.file(@checker).hexdigest
      @cases = select_cases(input, read(basic), read(named))
    end

    def run
      @cases.each_value { |item| schedule(item) }
      @groups.each { |laws, items| replay(laws, items) }
      @cases.each_value { |item| yield item.except(:pair), item.fetch(:pair) }
    end

    private

    def read(path)
      snapshot = File.open(path) { |io| Snapshot.read(io) }
      raise 'checker differs' unless snapshot.build.fetch(:checker) == @binary

      snapshot
    end

    def policies(basic, named)
      common = ->(s) { [s.size, s.source, s.build, s.settings.except(:assume)] }
      raise 'measurements differ' unless common.call(basic) == common.call(named)

      @full = named.settings.fetch(:assume)
      @extra = @full - basic.settings.fetch(:assume)
      return if @extra.any? && @extra.all? { |term| term.include?(':') } && @full - @extra == basic.settings[:assume]

      raise 'expected additional named terms only'
    end

    def index(snapshot)
      records = snapshot.each.to_h { |row| [row.fetch(:id), row] }
      raise 'repeated sample' unless records.size == snapshot.size

      records
    end

    def select_cases(input, basic, named)
      policies(basic, named)
      left = index(basic)
      right = index(named)
      cases = {}
      SourceBenchmark.each_pair([input]) do |pair, source|
        key = source.fetch(:id)
        x = left.delete(key)
        y = right.delete(key)
        check_input(pair, source, x, y)
        next unless x[:declared][:status] == 'held' && y[:declared][:status] == 'matched'

        cases[key] = y.slice(*Snapshot::INPUT).merge(pair: pair, selected: y[:declared], trials: [])
      end
      raise 'missing input' unless left.empty? && right.empty?

      cases
    end

    def check_input(pair, source, first, last)
      hashes = Queneau::Lean::Inputs.identify(pair.path, pair.before, pair.after).to_h
      expected = source.slice(:id, :cop, :location, :safe).merge(hashes, mode: 'all_mode')
      valid = source[:versions].size == 2 && source[:safe] == false && source[:line] == 'all_mode'
      return if valid && first && last && first.slice(*Snapshot::INPUT) == expected &&
                first.except(:declared) == last.except(:declared)

      raise "changed, duplicate or missing input: #{source[:id]}"
    end

    def schedule(item)
      proof = item.fetch(:selected).fetch(:proof)
      used = proof.fetch(:assume)
      names = used & @extra
      raise 'missing named declaration' if names.empty?

      @groups[used] << [item, nil]
      1.upto(names.size) do |n|
        names.combination(n) { |removed| @groups[@full - removed] << [item, removed] }
      end
    end

    def replay(laws, items)
      Queneau::Lean::Assumptions.validate(laws)
      Queneau::VerificationPool.open(1, lean: @checker, assume: laws, explain: true) do |pool|
        audit = Assumptions.new(pool, pool, lean: @checker)
        items.each do |item, removed|
          audit.decision(pool, item.fetch(:pair)) { |step| record(item, removed, step) }
        end
      end
    end

    def record(item, removed, step)
      unless step.values_at(:before, :after) == item.values_at(:before, :after) &&
             %w[held matched].include?(step[:status]) && step.dig(:proof, :kind) != 'unavailable'
        raise "invalid replay: #{item[:id]}"
      end

      if removed
        item[:trials] << result(step, removed)
      else
        # Lean's diagnostic JSON has string keys in memory. Compare in
        # the same serialized form written by Snapshot, including sites.
        unless JSON.generate(step.except(:before, :after)) == JSON.generate(item[:selected])
          raise "different proof with displayed terms: #{item[:id]}"
        end

        item[:reproduced] = true
      end
    end

    def result(step, removed)
      result = step.slice(:status, :reason, :matched_by)
      result[:proof] = JSON.parse(JSON.generate(step[:proof]), symbolize_names: true) if step[:status] == 'matched'
      result.merge(removed: removed, used: step.fetch(:proof).fetch(:assume, []))
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby named_trials.rb CHECKER INPUT BASIC_RECORD NAMED_RECORD' unless ARGV.size == 4
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  CopAudit::NamedTrials.new(*ARGV).run { |row| puts JSON.generate(row) }
end
