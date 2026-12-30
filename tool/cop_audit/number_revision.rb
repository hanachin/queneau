# frozen_string_literal: true

require_relative 'pristine'

module CopAudit
  # Only load a pinned final tree. Copy the exact bytes that were hashed
  # into the disposable worktree, never execute in the supplied directory.
  class NumberRevision
    BASE = '513f0ca820f2dda0ba9de64b1bdb1f708d83907973110b235bb4317a6a62a6b9'
    # Digests of the three selective variants were computed independently
    # from the four pinned runs. A file must match one of those exact files.
    VERSIONS = {
      'c33af4811b4eb6082e4a89c6cca7480de36c2e279bb4f63a1cc4ecb94c7d1000' => 37,
      '1e92f54c521e307209bb48773d313c1c832426734c83f0d9ba19de7f0bb7754b' => 36,
      '403e541e23110bcecb9654fea1a2e15eb97efc2c76a64934dfa22d16edaa97f0' => 30,
      'a49e9f3ab9851d1138c6cc233305646647003c2eb1e1f85bc2dfdd5d0969a448' => 29,
      '7812ee03b5398f6f9742406ab3bcebfaab460f6197b8c6768917290f62173afe' => '30-prime',
      '665aff774277409e1fcdacb0e2bfca8f265223def914c091d1c1dd7bed3e6965' => '32-gems',
      'f220dfd1aadde765ebd7c856f3305b40bd1706ec3739c15cf60ee32bb1e33b4c' => '39-gems'
    }.freeze
    # Lines in each fixed final version, indexed by distribution line.
    LOCATIONS = {
      417 => 412, 419 => 414, 689 => 678, 693 => 680, 740 => 723, 746 => 728,
      149 => 155, 158 => 164, 178 => 193, 471 => 498, 97 => 98, 3096 => 3060,
      46 => 48, 47 => 49, 507 => 514, 509 => 516, 185 => 189, 92 => 92
    }.freeze
    FIELDS = %w[record before subject numeric_source rule requires].freeze

    attr_reader :version, :files

    # Select the reference *per file*. The two runs with 30 terms differ
    # on time.rb and on the two BigDecimal files.
    def self.reference(version, path)
      case version
      when '30-prime' then path == 'prime-0.1.4/lib/prime.rb' ? 30 : 29
      when '32-gems' then path.start_with?('lib/') ? 29 : 30
      when '39-gems' then path.start_with?('lib/') ? 36 : 37
      else version
      end
    end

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
            key(path, site) if site.fetch('requires').any? { |term| term.start_with?('number:', 'file-number:') }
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
      @version = VERSIONS.fetch(Pristine.fingerprint(@files))
      @sites = self.class.sites(File.join(dir, 'endpoints.json'), initial, @files)
    end

    def location(line)
      LOCATIONS.fetch(line)
    end

    def changed?(path, site)
      reference = self.class.reference(version, path)
      remainder = site.fetch('subject') == '%'
      enabled = [37, remainder ? 30 : 36].include?(reference)
      if remainder && reference != version
        site = site.merge('requires' => ['numeric-predicates', "file-number:#{path}:%"])
      end
      present = @sites.delete(self.class.key(path, site))
      raise "#{path} at #{site.fetch('before')}" unless enabled == !present.nil?

      enabled
    end

    def finish
      raise "unexpected intervals #{@sites}" unless @sites.empty?
    end
  end
end
