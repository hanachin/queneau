# frozen_string_literal: true

require_relative 'block_evidence'

module CopAudit
  # Shared with the CLI history checks. Each file contains several edits by one cop.
  module MixedFiles
    SESSION = BlockEvidence::PASS
    DIRECTORY = <<~RUBY
      class Directory
        def find(key:) = key

        def label(id)
          return 42 if find(key: id)&.respond_to?(:name)
          0
        end
      end
    RUBY
    LOCAL = <<~RUBY
      class Local
        def label(id)
          return 42 if id && id&.respond_to?(:name)
          0
        end
      end
    RUBY
    GUARDED = BlockEvidence::CASES.fetch(:guarded).first.sub(/.*?class Session/m, 'class Guarded').freeze
    FULL = (SESSION + DIRECTORY + LOCAL + GUARDED).freeze
    SIGNATURE = "class Session\n  def lookup: (User) { () -> Symbol } -> User\nend\n"
    CALLS = "Session.new.label(User.new)\nDirectory.new.label(User.new)\n"
    SECOND = GUARDED.sub('class Guarded', 'class Second').sub(':missing', ':unknown').freeze
    TWO_SIGNATURES = (SIGNATURE + SIGNATURE.sub('Session', 'Guarded')).freeze
    TWO_CALLERS = CALLS.sub('Directory', 'Guarded').freeze
    RBS_GRANT = 'rbs:Session#lookup/1/block:non-nil'
    INFERRED_GRANT = 'typeprof:Directory#find/0/kw/key:non-nil'
    EXTRA_GRANT = RBS_GRANT.sub('Session', 'Guarded').freeze
  end

  # Keep source, signatures and callers fixed while varying the grants.
  class MixedEvidence < TypeEvidence
    include MixedFiles

    CASES = {
      external: [SESSION + DIRECTORY, CALLS, SIGNATURE],
      local: [SESSION + LOCAL, "#{BlockEvidence::DEFAULT}\n", SIGNATURE],
      guarded: [SESSION + GUARDED, TWO_CALLERS, TWO_SIGNATURES],
      mixed: [FULL, CALLS, SIGNATURE],
      internal: [GUARDED + LOCAL + SECOND, '', ''],
      missing_test: [SESSION + LOCAL.sub('id && ', ''), "#{BlockEvidence::DEFAULT}\n", SIGNATURE],
      nullable: [FULL, "#{CALLS}Directory.new.label(nil)\n", SIGNATURE]
    }.freeze
    POLICIES = {
      'none' => [],
      'pair' => [RBS_GRANT, INFERRED_GRANT],
      'extra' => [RBS_GRANT, INFERRED_GRANT, EXTRA_GRANT]
    }.freeze

    private

    def grants(policy)
      POLICIES.fetch(policy)
    end

    def cases
      File.write('.rubocop.yml', CONFIG)
      Dir.mkdir('sig')
      Queneau::VerificationPool.open(1, lean: @binary, types: @options.types) do |pool|
        CASES.each do |id, (text, caller, signature)|
          File.write(PATH, text)
          File.write('calls.rb', caller)
          File.write('sig/session.rbs', signature)
          measure_file(pool, id, text, caller, signature)
        end
        @stats = pool.stats
      end
    end

    def measure_file(pool, id, text, caller, signature)
      pair = ModePairs.new(PATH).replay(cop: BlockEvidence::CALL, versions: [text])
      left, right = pair.fetch(:all_mode)
      raise "wrong correction for #{id}" if pair[:safe_mode] || left != text || right != text.gsub('&.', '.')

      hashes = [left, right, caller, signature].map { |s| Digest::SHA256.hexdigest(s) }
      check(pool, left, right, { id: id, modes: %w[-A], cop: pair[:cop], inputs: hashes, edits: left.scan('&.').size })
    end
  end
end

if $PROGRAM_NAME == __FILE__
  usage = "Usage: ruby #{$PROGRAM_NAME} CHECKER none|pair|extra"
  abort usage unless ARGV.size == 2 && CopAudit::MixedEvidence::POLICIES.key?(ARGV.last)

  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  CopAudit::MixedEvidence.new(*ARGV).run
end
