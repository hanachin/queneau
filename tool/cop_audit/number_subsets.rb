# frozen_string_literal: true

require_relative 'number_intervals'

module CopAudit
  # Recheck the same seven pairs under every subset of the eight number:
  # declarations, keeping all other settings and declarations fixed.
  class NumberSubsets
    def initialize(checker, full, dir)
      @checker = File.realpath(checker)
      @all = JSON.parse(File.open(File.join(full, 'cop/create.jsonl'), &:readline)).fetch('assume')
      @numbers = @all.grep(/\Anumber:/)
      raise 'expected the 37 declarations' unless @all.size == 37 && @all.uniq == @all && @numbers.size == 8

      @initial = NumberIntervals::TRIALS.keys.sort.to_h do |path|
        [path, File.read(File.join(dir, 'base', path), encoding: 'UTF-8')]
      end
      raise 'wrong input' unless Pristine.fingerprint(@initial) == NumberRevision::BASE

      @final = NumberRevision.new(dir, @initial)
      @proofs = JSON.parse(File.read(File.join(dir, 'endpoints.json'))).fetch('explanation')
    end

    def run
      raise 'expected unscoped declarations' unless @final.version.is_a?(Integer)

      (2**@numbers.length).times do |mask|
        enabled = @numbers.select.with_index { |_, i| mask[i] == 1 }
        check_selection(enabled)
      end
    end

    private

    def check_selection(enabled)
      options = comparison(@all - (@numbers - enabled))
      Queneau::VerificationPool.open(1, lean: @checker, assume: options.assume) do |pool|
        pool.map(@initial.keys) do |path, worker|
          check = worker.verifier(@initial.fetch(path), path, **options.policy)
          result = check.compare(@final.files.fetch(path).dup.force_encoding(Encoding::UTF_8))
          inspect_result(path, enabled, result)
        end
      end
    end

    def comparison(terms)
      options = Queneau::ComparisonOptions.new
      cli = OptionParser.new
      options.register(cli)
      cli.parse!(%W[--lean --sources=iseq,flow,guards --assume=#{terms.join(',')}])
      raise 'changed policy' unless options.assume == terms

      options
    end

    def inspect_result(path, enabled, result)
      entry = @proofs.fetch(path).first
      needed = entry.fetch('proof').fetch('assume', []).grep(/\Anumber:/)
      expected = (needed - enabled).empty? ? entry.fetch('matched_by') : nil
      unless result.matched_by == expected && result.reason == (expected ? nil : 'ISeq')
        raise "#{path} #{enabled} #{result}"
      end

      puts JSON.generate(version: @final.version, path: path, enabled: enabled, needed: needed,
                         matched_by: result.matched_by)
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby number_subsets.rb CHECKER FULL_HISTORY HISTORY' unless ARGV.size == 3

  $stdout.sync = true
  CopAudit::NumberSubsets.new(*ARGV).run
end
