# frozen_string_literal: true

require_relative 'assumptions'

module CopAudit
  # Record two policies on identical, preselected versions. Only the build
  # may differ between snapshots. Never infer a delta from missing samples.
  class Snapshot
    POLICIES = %i[plain declared].freeze
    INPUT = %i[id mode path cop before after location safe].freeze

    def self.read(stream)
      header = JSON.parse(stream.readline, symbolize_names: true)
      result = new(header)
      stream.each_line do |line|
        row = JSON.parse(line, symbolize_names: true)
        if row.key?(:rows)
          unless stream.eof? && row[:rows] == result.size && result.size.positive?
            raise ArgumentError, 'invalid row count'
          end

          return result
        end

        result.add(row)
      end
      raise ArgumentError, 'missing snapshot footer'
    end

    def initialize(header)
      @header = header
      @build = header.fetch(:build)
      @source = header.fetch(:source)
      @settings = header.fetch(:settings)
      @rows = {}
    end

    attr_reader :build, :source, :settings

    def each(&) = @rows.each_value(&)

    def size
      @rows.size
    end

    def add(row)
      key = [row.fetch(:id), row.fetch(:mode)]
      raise ArgumentError, "duplicate sample #{key.inspect}" if @rows.key?(key)
      raise ArgumentError, "invalid mode #{key.inspect}" unless %w[safe_mode all_mode].include?(key.last)

      row.fetch_values(:cop, :path, :before, :after)
      validate_decision(row.fetch(:plain), [])
      validate_decision(row.fetch(:declared), settings.fetch(:assume))
      @rows[key] = row
    end

    def write(stream)
      stream.puts JSON.generate(@header)
      @rows.each_value { |row| stream.puts JSON.generate(row) }
      stream.puts JSON.generate(rows: size)
    end

    def compare(other)
      raise ArgumentError, 'source or settings differ' unless [source, settings] == [other.source, other.settings]
      raise ArgumentError, 'different sample counts' unless size == other.size

      counts = {}
      changes = []
      @rows.each do |key, left|
        right = other.counterpart(key, left)
        by_policy = counts[left[:mode]] ||= POLICIES.to_h { |name| [name, { total: 0, before: 0, after: 0 }] }
        changes.concat(compare_pair(left, right, by_policy))
      end
      { source: source, settings: settings, builds: [build, other.build], counts: counts, changes: changes }
    end

    protected

    def counterpart(key, row)
      other = @rows[key]
      raise ArgumentError, "different input #{key.inspect}" unless other && row.slice(*INPUT) == other.slice(*INPUT)

      other
    end

    private

    def compare_pair(left, right, counts)
      POLICIES.filter_map do |name|
        first = left[name]
        last = right[name]
        count(counts[name], first, last)
        next if first == last

        left.slice(*INPUT).merge(policy: name, change: classify(first, last), from: first, to: last)
      end
    end

    def validate_decision(step, granted)
      raise ArgumentError, 'invalid status' unless %w[matched held skipped].include?(step.fetch(:status))

      step.fetch(step[:status] == 'matched' ? :matched_by : :reason)
      proof = step.fetch(:proof)
      raise ArgumentError, 'missing explanation' if proof.fetch(:kind) == 'unavailable'

      required = proof.fetch(:assume, [])
      raise ArgumentError, 'undeclared premise' unless required.is_a?(Array) && (required - granted).empty?
    end

    def count(counts, first, last)
      counts[:total] += 1
      counts[:before] += 1 if first[:status] == 'matched'
      counts[:after] += 1 if last[:status] == 'matched'
    end

    def classify(first, last)
      return 'gained' if first[:status] != 'matched' && last[:status] == 'matched'
      return 'lost' if first[:status] == 'matched' && last[:status] != 'matched'
      return 'reason' unless first[:status] == 'matched'

      left, right = [first, last].map { |step| step[:proof].fetch(:assume, []).to_set }
      return 'fewer' if right < left
      return 'more' if left < right

      left == right ? 'proof' : 'replaced'
    end
  end

  # The source names the upstream release. The build identifies Queneau.
  # Hashes are taken directly from both source strings, independently of
  # the explanation, even when input validation skipped the comparison.
  class SnapshotCapture
    def initialize(source, binary, laws)
      @source = source
      @binary = File.expand_path(binary)
      @laws = Queneau::Lean::Assumptions.parse(File.readlines(laws, chomp: true).join(','))
    end

    def run(input)
      Assumptions.open(lean: @binary, assume: @laws, explain: true) do |audit|
        result = Snapshot.new(header(audit.policy))
        audit.each_pair([input]) { |pair, row, decision| result.add(record(pair, row, decision)) }
        raise ArgumentError, 'empty input' unless result.size.positive?

        result
      end
    end

    private

    def header(policy)
      revision = IO.popen(%w[git rev-parse HEAD], chdir: __dir__, &:read).strip
      raise 'unknown revision' if revision.empty?

      build = { revision: revision, checker: Digest::SHA256.file(@binary).hexdigest }
      settings = { ruby: RUBY_DESCRIPTION, rubocop: RuboCop::Version::STRING, policy: policy, assume: @laws }
      { source: @source, settings: settings, build: build }
    end

    def record(pair, row, decision)
      raise ArgumentError, 'expected one source pair' unless row.fetch(:versions).size == 2

      hashes = Queneau::Lean::Inputs.identify(row.fetch(:path), pair.before, pair.after).to_h
      explanation = decision.fetch(:explanation)
      plain = outcome(hashes, explanation.fetch(:before), decision.fetch(:before))
      declared = outcome(hashes, explanation.fetch(:after), decision.fetch(:after))
      hashes.merge(row.slice(:id, :cop, :location, :safe), mode: row.fetch(:line), plain: plain, declared: declared)
    end

    def outcome(hashes, step, verdict)
      unless step[:status] == 'skipped' || step.slice(:before, :after) == hashes.except(:path)
        raise ArgumentError, 'explanation identifies a different comparison'
      end
      raise ArgumentError, 'inconsistent verdict' unless (step[:matched_by] || step[:reason]) == verdict

      step.except(:before, :after)
    end
  end
end

if $PROGRAM_NAME == __FILE__
  $VERBOSE = nil
  case ARGV
  in ['record', source, binary, laws, input]
    Queneau::Bytecode.check!(parsers: [:prism], flow: true)
    CopAudit::SnapshotCapture.new(source, binary, laws).run(input).write($stdout)
  in ['compare', left, right]
    a, b = [left, right].map { |file| File.open(file) { |stream| CopAudit::Snapshot.read(stream) } }
    puts JSON.generate(a.compare(b))
  else
    abort 'Usage: ruby snapshot.rb record SOURCE CHECKER LAWS INPUT | compare BASE CURRENT'
  end
end
