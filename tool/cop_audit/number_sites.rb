# frozen_string_literal: true

require_relative 'pristine'

module CopAudit
  # Follow six specific proposals, including the control in PP. The text
  # identifies the edit in Git. Only a separately verified site counts as
  # evidence, and a parent proof never substitutes for an endpoint proof.
  class NumberSites
    EDITS = {
      'lib/open3.rb' => ['i == 0', 'i.zero?'],
      'lib/pp.rb' => ['i == 0', 'i.zero?'],
      'lib/time.rb' => ['fraction_digits > 0', 'fraction_digits.positive?'],
      'matrix-0.4.3/lib/matrix.rb' => ['size == 0', 'size.zero?'],
      'ostruct-0.6.3/lib/ostruct.rb' => ['len == 0', 'len.zero?'],
      'bigdecimal-4.1.3/lib/bigdecimal.rb' => ['int_part < 0', 'int_part.negative?']
    }.freeze
    KEY = %w[record before rule subject numeric_source].freeze

    def initialize(sample)
      @pairs = JSON.parse(File.read(File.join(sample, 'pairs.json')))
      @references = JSON.parse(File.read(File.join(sample, 'all-broad'))).fetch('explanation')
    end

    def track(dir)
      @repo = Queneau::Repository.new(File.join(dir, 'cop/work'))
      @summary = JSON.parse(File.read(File.join(dir, 'endpoints.json')))
      raise 'wrong history' unless @summary.fetch('tip') == @repo.resolve('HEAD')

      @verified = File.foreach(File.join(dir, 'cop/verify.jsonl')).map { |line| JSON.parse(line) }.reverse
      paths = @repo.git('ls-tree', '-rz', '--name-only', @summary.fetch('base')).split("\0")
      EDITS.slice(*paths).to_h { |path, edit| [path, follow(path, *edit)] }
    end

    private

    def blob(commit, path, hash)
      source = @repo.git('cat-file', 'blob', "#{commit}:#{path}")
      raise "different source: #{path}" unless Digest::SHA256.hexdigest(source) == hash

      source
    end

    def reference(path, left, right)
      before, after = @pairs.fetch(path)
      source = blob(@summary.fetch('base'), path, before)
      row = @references.fetch(path).fetch(0)
      raise "different pair: #{path}" unless row.fetch_values('before', 'after') == [before, after] &&
                                             Digest::SHA256.hexdigest(source.sub(left, right)) == after

      row.fetch('proof').fetch('sites').fetch(0).slice(*KEY)
    end

    def evidence(row, key)
      return unless row.fetch('status') == 'matched'

      hits = row.dig('proof', 'sites')&.select { |site| site.slice(*KEY) == key }
      raise 'missing or ambiguous numeric proof' unless hits&.one?

      hits.first.slice('record', 'before', 'after', 'requires', 'assigned_number', 'block_number')
    end

    def versions(path, pattern)
      @verified.each do |report|
        pair = report.fetch('explanation')[path]&.fetch(0)
        next unless pair

        raise 'unverified parent' unless pair.fetch('status') == 'matched'

        from = blob(report.fetch('base'), path, pair.fetch('before'))
        to = blob(report.fetch('commit'), path, pair.fetch('after'))
        yield report.fetch('commit'), pair, from.scan(pattern), to.scan(pattern)
      end
    end

    def follow(path, left, right)
      key = reference(path, left, right)
      pattern = /\b#{Regexp.union(left, right)}/
      target = left
      step = nil
      versions(path, pattern) do |commit, pair, from, to|
        raise "ambiguous input: #{path}" unless from == [target]
        next if to == [target]

        raise "lost edit: #{path}" unless !step && to == [right]

        target = right
        step = { commit: commit, site: evidence(pair, key) }
      end
      last = @summary.fetch('explanation').fetch(path).fetch(0)
      source = blob(@summary.fetch('tip'), path, last.fetch('after'))
      raise "wrong tip: #{path}" unless source.scan(pattern) == [target]

      { text: target, step: step, file: last.fetch('status'), endpoint: step && evidence(last, key) }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby number_sites.rb NUMBER_HISTORY HISTORIES...' unless ARGV.size >= 2
  audit = CopAudit::NumberSites.new(ARGV.shift)
  rows = ARGV.flat_map { |dir| audit.track(dir).to_a }
  abort 'missing or duplicate files' unless rows.map(&:first).sort == CopAudit::NumberSites::EDITS.keys.sort
  puts JSON.generate(rows.to_h)
end
