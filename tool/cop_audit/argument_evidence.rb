# frozen_string_literal: true

require_relative 'type_evidence'

module CopAudit
  # Change one variable at a time. The sources given to every provider
  # are byte-identical and each suggested edit comes from RuboCop.
  class ArgumentEvidence < TypeEvidence
    CALL = 'Lint/RedundantSafeNavigation'
    EMPTY = 'Lint/SafeNavigationWithEmpty'
    BOOLEAN = 'return 42 if lookup(id)&.respond_to?(:name)'
    LOOKUP = '(User) -> User'
    CODE = <<~RUBY.freeze
      class User
        def name = "Ada"
        def empty? = false
      end

      class Session
        def lookup(id) = id

        def label(id)
          #{BOOLEAN}
          0
        end
      end
    RUBY
    DEFAULT = 'Session.new.label(User.new)'
    PAIR = CODE.sub('lookup(id)', 'lookup(id, fallback)').sub('label(id)', 'label(id, fallback)')
               .sub('lookup(id)&.', 'lookup(id, fallback)&.')
    KEYS = %w[lookup/1 lookup/2].freeze
    CASES = {
      single: [CODE, DEFAULT, LOOKUP],
      double: [PAIR, 'Session.new.label(User.new, 42)', '(User, Integer) -> User'],
      swapped: [PAIR.sub('lookup(id, fallback)&.', 'lookup(fallback, id)&.'), 'Session.new.label(User.new, 42)',
                '(Integer, User) -> Integer'],
      reassigned: [CODE.sub(BOOLEAN, "id = nil; #{BOOLEAN}"), DEFAULT, LOOKUP],
      optional: [CODE.sub('def lookup(id)', 'def lookup(id = nil)'), DEFAULT, '(?User) -> User?'],
      falsy: [CODE, 'Session.new.label(false)', '(false) -> false'],
      absent: [CODE, 'Session.new.label(nil)', '(nil) -> nil'],
      nullable: [CODE, "#{DEFAULT}\nSession.new.label(nil)", '(User?) -> User?'],
      overloaded: [CODE, DEFAULT, '(User) -> User | (User) -> User?'],
      empty: [CODE.sub(BOOLEAN, "who = lookup(id)\n    return if who&.empty?"), DEFAULT, LOOKUP],
      internal: [CODE.sub(BOOLEAN, "if (who = lookup(id))\n      return 42 if who&.respond_to?(:name)\n    end"),
                 DEFAULT, LOOKUP]
    }.freeze

    def self.measure(arguments)
      usage = "Usage: ruby #{$PROGRAM_NAME} CHECKER none|rbs|spinel|typeprof"
      abort usage unless arguments.size == 2 && (Queneau::Types::Options::ORIGINS + ['none']).include?(arguments.last)

      Queneau::Bytecode.check!(parsers: [:prism], flow: true)
      new(*arguments).run
    end

    private

    def grants(origin)
      self.class::KEYS.product(%w[non-nil truthy]).map { |key, law| "#{origin}:Session##{key}:#{law}" }
    end

    def cases
      File.write('.rubocop.yml', CONFIG)
      Dir.mkdir('sig')
      Queneau::VerificationPool.open(1, lean: @binary, types: @options.types) do |pool|
        self.class::CASES.each do |id, (text, caller, result)|
          File.write(PATH, text)
          File.write('calls.rb', "#{caller}\n")
          File.write('sig/session.rbs', "class Session\n  def lookup: #{result}\nend\n")
          cop = id == :empty ? EMPTY : CALL
          pair = ModePairs.new(PATH).replay(cop: cop, versions: [text])
          raise "missing -A for #{id}" unless pair[:all_mode]
          raise "unexpected -a for #{id}" unless pair[:safe_mode] == (id == :empty ? pair[:all_mode] : nil)

          measure_pair(pool, id, pair)
        end
        @stats = pool.stats
      end
    end

    def measure_pair(pool, id, pair)
      modes = pair[:safe_mode] ? %w[-a -A] : %w[-A]
      left, right = pair.fetch(:all_mode)
      raise "wrong edit for #{id}" unless id == :empty || right == left.sub('&.', '.')

      hashes = [left, right, File.read('calls.rb'), File.read('sig/session.rbs')].map { |s| Digest::SHA256.hexdigest(s) }
      check(pool, left, right, { id: id, modes: modes, cop: pair[:cop], inputs: hashes })
    end
  end
end

CopAudit::ArgumentEvidence.measure(ARGV) if $PROGRAM_NAME == __FILE__
