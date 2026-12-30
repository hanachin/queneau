# frozen_string_literal: true

require_relative 'benchmark_sources'

module CopAudit
  # Compare every subset of the file/name pairs used by two broad declarations.
  # Only the declaration may differ in a positive result. The sites, contracts,
  # instruction provenance and both source hashes must also agree.
  class FileNumbers
    INPUT = 'd6d6a173e65487f1aa6e2c9fc55046426d961aad7c3dbd541a5f4414c314d70d'
    WIDE = %w[number:% number:x].freeze
    GLOBAL = 'numeric-predicates'

    def initialize(checker, input)
      @checker = File.realpath(checker)
      entries = SourceBenchmark.each_pair([input]).map do |pair, row|
        raise 'unexpected candidate' unless candidate?(row)

        [row.fetch(:id), pair]
      end
      @pairs = entries.to_h
      raise 'wrong distribution pairs' unless entries.size == 142 && @pairs.size == 142 && digest == INPUT
    end

    def run
      prepare
      names = @names.values.uniq.sort
      raise 'unexpected numeric coverage' unless names.size == 8 && @names.size == 29

      (2**names.size).times do |mask|
        terms = names.select.with_index { |_, i| mask[i] == 1 }
        local = check_set(terms, @plain)
        count = check_set([GLOBAL, *terms], @base)
        yield({ mask: mask, terms: terms, pairs: @pairs.size, matched: count, standalone: local })
      end
    end

    private

    def prepare
      @plain = check([])
      raise 'expected held examples' unless @plain.values.all? { |step| step[:status] == 'held' }

      @base = check([GLOBAL])
      @names = {}
      @expected = check([GLOBAL, *WIDE]).to_h do |id, step|
        term = declaration(id, step)
        @names[id] = term if term
        [id, term ? scope(step, term) : step]
      end
    end

    def candidate?(row)
      row.fetch(:cop) == 'Style/NumericPredicate' && row.fetch(:safe) == false &&
        row.fetch(:line) == 'all_mode' && row.fetch(:versions).size == 2
    end

    def digest
      keys = @pairs.map do |id, pair|
        [id, pair.path, Digest::SHA256.hexdigest(pair.before), Digest::SHA256.hexdigest(pair.after)]
      end
      Digest::SHA256.hexdigest(JSON.generate(keys.sort))
    end

    def options_for(terms)
      options = Queneau::ComparisonOptions.new
      parser = OptionParser.new
      options.register(parser)
      flags = %w[--lean --sources=iseq,flow,guards]
      flags << "--assume=#{terms.join(',')}" unless terms.empty?
      parser.parse!(flags)
      options
    end

    def check(terms)
      options = options_for(terms)
      Queneau::VerificationPool.open(1, lean: @checker, assume: options.assume, explain: true) do |pool|
        pool.map(@pairs.to_a) do |(id, pair), worker|
          result = worker.verifier(pair.before, pair.path, **options.policy).compare(pair.after)
          step = pool.explainer.step(pair.path, pair.before, pair.after, result)
          raise "missing explanation for #{id}" if step.dig(:proof, :kind) == 'unavailable'

          [id, step]
        end.to_h
      end
    end

    def declaration(id, step)
      base = @base.fetch(id)
      return if step == base

      names = step.dig(:proof, :assume).to_a & WIDE
      unless base[:status] == 'held' && step[:status] == 'matched' && names.one?
        raise "unexpected effect of broad terms on #{id}"
      end

      "file-number:#{@pairs.fetch(id).path}:#{names.first.delete_prefix('number:')}"
    end

    def scope(step, term)
      proof = step.fetch(:proof)
      site = proof.fetch(:sites).fetch(0)
      unless proof.fetch(:sites).one? && site.fetch('requires') == proof.fetch(:assume) &&
             proof.fetch(:assume) == [GLOBAL, "number:#{site.fetch('subject')}"]
        raise "not a single named comparison: #{term}"
      end

      step.merge(proof: proof.merge(assume: [term], contracts: [{ name: term, origin: 'user' }],
                                    sites: [site.merge('requires' => [term])]))
    end

    def check_set(terms, baseline)
      result = check(terms)
      result.each do |id, step|
        target = terms.include?(@names[id]) ? @expected : baseline
        next if target.fetch(id) == step

        raise "unexpected result for #{id} with #{terms.inspect}: #{step.inspect} vs #{target.fetch(id).inspect}"
      end
      result.count { |_, step| step[:status] == 'matched' }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby file_numbers.rb CHECKER NUMERIC_CANDIDATES' unless ARGV.size == 2

  $stdout.sync = true
  CopAudit::FileNumbers.new(*ARGV).run { |row| puts JSON.generate(row) }
end
