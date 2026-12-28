# frozen_string_literal: true

require_relative 'mixed_evidence'

module CopAudit
  # Apply every nonempty subset of one RuboCop correction. Vary each
  # signature and grant independently, including two identical call shapes
  # in different classes and a third call to the same name with a keyword.
  class MixedSubsets
    include MixedFiles

    PARTS = {
      'Session' => SESSION,
      'Twin' => SESSION[SESSION.index('class Session')..].sub('class Session', 'class Twin'),
      'Directory' => DIRECTORY.gsub('find', 'lookup'),
      'Local' => LOCAL, 'Guarded' => GUARDED
    }.freeze
    ORIGINAL = PARTS.values.join.freeze
    RECORDS = PARTS.keys.zip([10, 12, 14, 15, 17]).to_h.freeze
    SIGNATURES = {
      'Session' => SIGNATURE,
      'Twin' => SIGNATURE.sub('Session', 'Twin'),
      'Directory' => "class Directory\n  def lookup: (key: User) -> User\nend\n"
    }.freeze
    KEYS = { 'Session' => 'lookup/1/block', 'Twin' => 'lookup/1/block', 'Directory' => 'lookup/0/kw/key' }.freeze
    OTHER = %w[rbs:Twin#lookup/1:non-nil rbs:Directory#lookup/1/block:non-nil
               rbs:Session#lookup/0/kw/key:non-nil rbs:Guarded#lookup/1/block:non-nil].freeze

    def initialize(checker)
      @checker = File.expand_path(checker)
      @counts = Hash.new(0)
    end

    def run
      Dir.mktmpdir('queneau-subsets-') do |root|
        Dir.chdir(root) do
          prepare
          subsets(KEYS.keys) do |non_nil|
            write_signatures(non_nil)
            subsets(KEYS.keys) { |allowed| check_policy(non_nil, allowed) }
          end
        end
      end
      @counts
    end

    private

    def prepare
      raise 'expected one edit per class' unless PARTS.values.all? { |source| source.scan('&.').one? }

      Dir.mkdir('sig')
      File.write('.rubocop.yml', TypeEvidence::CONFIG)
      File.write(TypeEvidence::PATH, ORIGINAL)
      File.write('calls.rb', "#{CALLS}Twin.new.label(User.new)\n")
      pair = ModePairs.new(TypeEvidence::PATH).replay(cop: BlockEvidence::CALL, versions: [ORIGINAL])
      return if !pair[:safe_mode] && pair[:all_mode] == [ORIGINAL, ORIGINAL.gsub('&.', '.')]

      raise 'unexpected RuboCop correction'
    end

    def subsets(names, minimum = 0, &)
      names.size.downto(minimum) { |size| names.combination(size, &) }
    end

    def write_signatures(non_nil)
      text = SIGNATURES.map do |owner, signature|
        non_nil.include?(owner) ? signature : signature.sub('-> User', '-> User?')
      end
      File.write('sig/session.rbs', text.join)
    end

    def check_policy(non_nil, allowed)
      options = Queneau::ComparisonOptions.new
      parser = OptionParser.new
      options.register(parser)
      grants = allowed.map { |owner| "rbs:#{owner}##{KEYS.fetch(owner)}:non-nil" }
      parser.parse(['--lean', '--sources=iseq,flow,guards', "--trust=#{(OTHER + grants).join(',')}"])
      policy = options.policy
      Queneau::VerificationPool.open(1, lean: @checker, types: options.types) do |pool|
        subsets(PARTS.keys, 1) do |edits|
          probe(pool, policy, non_nil, allowed, edits)
        end
      end
    end

    def probe(pool, policy, non_nil, allowed, edits)
      after = PARTS.map { |owner, body| edits.include?(owner) ? body.sub('&.', '.') : body }.join
      result = pool.map([ORIGINAL]) do |text, worker|
        worker.verifier(text, TypeEvidence::PATH, **policy).compare(after)
      end.first
      external = edits & KEYS.keys
      match = expected(external, non_nil & allowed)
      unless result.matched_by == match && valid?(result, external, edits - external)
        raise JSON.generate(non_nil: non_nil, allowed: allowed, edits: edits, expected: match,
                            actual: result.matched_by, reason: result.reason, evidence: result.evidence)
      end

      @counts[match || 'held'] += 1
    end

    def expected(external, authorized)
      return 'prism_guards' if external.empty?

      'prism_scoped' if (external - authorized).empty?
    end

    def valid?(result, external, internal)
      return result.reason == 'ISeq' unless result.matched_by
      return false if result.reason
      return true if external.empty?

      records = result.evidence.fetch(:internal, [])
      return false unless records == RECORDS.values_at(*internal)

      claims = result.evidence.fetch(:conditions)
      claims.size == external.size && claims.zip(external).all? do |row, owner|
        row[:owner] == owner && row.dig(:site, 'record') == RECORDS.fetch(owner) &&
          row[:grant] == { origin: 'rbs', owner: owner, method: KEYS.fetch(owner), property: 'non-nil' }
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby #{$PROGRAM_NAME} CHECKER" unless ARGV.one?

  puts JSON.generate(CopAudit::MixedSubsets.new(ARGV.first).run)
end
