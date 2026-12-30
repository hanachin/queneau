# frozen_string_literal: true

require_relative 'pristine'

module CopAudit
  # Only load a pinned final tree. Copy the exact bytes that were hashed
  # into the disposable worktree, never execute in the supplied directory.
  class NumberRevision
    BASE = '513f0ca820f2dda0ba9de64b1bdb1f708d83907973110b235bb4317a6a62a6b9'
    COUNTS = {
      'c33af4811b4eb6082e4a89c6cca7480de36c2e279bb4f63a1cc4ecb94c7d1000' => 37,
      '1e92f54c521e307209bb48773d313c1c832426734c83f0d9ba19de7f0bb7754b' => 36,
      '403e541e23110bcecb9654fea1a2e15eb97efc2c76a64934dfa22d16edaa97f0' => 30,
      'a49e9f3ab9851d1138c6cc233305646647003c2eb1e1f85bc2dfdd5d0969a448' => 29
    }.freeze
    # Lines in each fixed final version, indexed by distribution line.
    LOCATIONS = {
      417 => 412, 419 => 414, 689 => 678, 693 => 680, 740 => 723, 746 => 728,
      149 => 155, 158 => 164, 178 => 193, 471 => 498, 97 => 98, 3096 => 3060,
      46 => 48, 47 => 49, 507 => 514, 509 => 516, 185 => 189, 92 => 92
    }.freeze
    FIELDS = %w[record before subject numeric_source rule requires].freeze

    attr_reader :count, :files

    def self.key(path, site)
      [path, *site.fetch_values(*FIELDS)]
    end

    def self.sites(endpoints, initial, final = {})
      report = JSON.parse(File.read(endpoints))
      raise 'unverified endpoints' unless report.fetch('all') == 'verified'

      explanations = report.fetch('explanation')
      initial.each do |path, source|
        entries = explanations.fetch(path)
        raise path unless entries.one? && entries.first.fetch('status') == 'matched'

        verify_hash(path, entries.first, 'before', source)
        verify_hash(path, entries.first, 'after', final.fetch(path)) unless final.empty?
      end
      intervals(explanations)
    end

    def self.verify_hash(path, entry, field, bytes)
      raise "wrong #{field} image of #{path}" unless entry.fetch(field) == Digest::SHA256.hexdigest(bytes)
    end

    def self.intervals(explanations)
      rows = explanations.flat_map do |path, entries|
        entries.flat_map do |entry|
          entry.dig('proof', 'sites').to_a.filter_map do |site|
            key(path, site) if site.fetch('requires').any? { |term| term.start_with?('number:') }
          end
        end
      end
      raise 'duplicate interval' unless rows.uniq == rows

      rows
    end

    def initialize(dir, initial)
      @files = initial.keys.sort.to_h do |path|
        source = File.binread(File.join(dir, 'all/work', path)).freeze
        raise path unless source == File.binread(File.join(dir, 'cop/work', path))

        [path, source]
      end.freeze
      @count = COUNTS.fetch(Pristine.fingerprint(@files))
      @sites = self.class.sites(File.join(dir, 'endpoints.json'), initial, @files)
    end

    def location(line)
      LOCATIONS.fetch(line)
    end

    def changed?(path, site)
      enabled = [37, site.fetch('subject') == '%' ? 30 : 36].include?(@count)
      present = @sites.delete(self.class.key(path, site))
      raise "#{path} at #{site.fetch('before')}" unless enabled == !present.nil?

      enabled
    end

    def finish
      raise "unexpected intervals #{@sites}" unless @sites.empty?
    end
  end
end
