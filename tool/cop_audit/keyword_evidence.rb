# frozen_string_literal: true

require_relative 'argument_evidence'

module CopAudit
  # Shift one of the declaration, keys, read order or caller at a time.
  class KeywordEvidence < ArgumentEvidence
    KEYWORD = CODE.sub('def lookup(id)', 'def lookup(id:)').sub('lookup(id)&.', 'lookup(id: id)&.')
    ONLY = '(id: User) -> User'
    CALLER = KEYWORD.sub('def label(id)', 'def label(id:)')
    MIXED = PAIR.sub('def lookup(id, fallback)', 'def lookup(id, fallback:)')
                .sub('lookup(id, fallback)&.', 'lookup(id, fallback: fallback)&.')
    TWO = MIXED.sub('def lookup(id,', 'def lookup(id:,').sub('lookup(id, fallback:', 'lookup(id: id, fallback:')
    BOTH = 'Session.new.label(User.new, 42)'
    KEYS = %w[lookup/0/kw/id lookup/0/kw/id/fallback lookup/1/kw/fallback].freeze
    CASES = {
      keyword: [KEYWORD, DEFAULT, ONLY],
      caller: [CALLER, 'Session.new.label(id: User.new)', ONLY],
      mixed: [MIXED, BOTH, '(User, fallback: Integer) -> User'],
      two: [TWO, BOTH, '(id: User, fallback: Integer) -> User'],
      swapped: [TWO.sub('id: id, fallback: fallback', 'id: fallback, fallback: id'), BOTH,
                '(id: Integer, fallback: User) -> Integer'],
      wrong_key: [KEYWORD.sub('id: id', 'other: id'), DEFAULT, '(other: User) -> User'],
      dynamic: [KEYWORD.sub('id: id', '**id'), 'Session.new.label({id: User.new})', ONLY],
      wrong_signature: [KEYWORD, DEFAULT, '(other: User) -> User'],
      overloaded: [KEYWORD, DEFAULT, "#{ONLY} | (id: User) -> User?"],
      unrelated: [KEYWORD, DEFAULT, "#{ONLY} | (other: User) -> User?"],
      rest: [KEYWORD, DEFAULT, "#{ONLY} | (**User) -> User?"],
      nullable: [KEYWORD, "#{DEFAULT}\nSession.new.label(nil)", '(id: User?) -> User?'],
      empty: [KEYWORD.sub('return 42 if lookup(id: id)&.respond_to?(:name)',
                          "who = lookup(id: id)\n    return if who&.empty?"), DEFAULT, ONLY],
      internal: [KEYWORD.sub('return 42 if lookup(id: id)&.respond_to?(:name)',
                             "if (who = lookup(id: id))\n      return 42 if who&.respond_to?(:name)\n    end"),
                 DEFAULT, ONLY]
    }.freeze
  end
end

CopAudit::KeywordEvidence.measure(ARGV) if $PROGRAM_NAME == __FILE__
