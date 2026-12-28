# frozen_string_literal: true

require_relative 'argument_evidence'

module CopAudit
  # Check a retained send and its literal child. The method can ignore
  # the block or use it repeatedly, and only its final return is queried.
  class BlockEvidence < ArgumentEvidence
    BLOCK = 'lookup(id) { :missing }'
    FORM = CODE.sub('lookup(id)&.', "#{BLOCK}&.")
    SIGNATURE = '(User) { () -> Symbol } -> User'
    SYMBOL = '(User) { () -> Symbol } -> Symbol'
    KEYS = %w[lookup/1/block lookup/0/block/kw/id].freeze

    def self.method_body(expr, text = FORM)
      text.sub('def lookup(id) = id', "def lookup(id)\n    #{expr}\n  end")
    end

    def self.example(expr, result = SIGNATURE, text = FORM)
      [method_body(expr, text), DEFAULT, result]
    end

    PASS = method_body('yield; id')
    CONDITIONAL = 'block_given? ? nil : id'
    CASES = {
      once: [PASS, DEFAULT, SIGNATURE],
      twice: example('yield; yield; id'),
      unused: [FORM, DEFAULT, SIGNATURE],
      result: example('yield', SYMBOL),
      optional: [PASS, DEFAULT, '(User) ?{ () -> Symbol } -> User'],
      named: example('block.call', SYMBOL).then do |text, *rest|
        [text.sub('def lookup(id)', 'def lookup(id, &block)'), *rest]
      end,
      keyword: [PASS.sub('def lookup(id)', 'def lookup(id:)').sub(BLOCK, 'lookup(id: id) { :missing }'),
                DEFAULT, '(id: User) { () -> Symbol } -> User'],
      missing: example(CONDITIONAL, '(User) -> User | (User) { () -> Symbol } -> nil'),
      nullable: example('yield', '(User) { () -> nil } -> nil', FORM.sub(':missing', 'nil')),
      conflicting: [PASS, DEFAULT, "#{SIGNATURE} | (User) { () -> Symbol } -> User?"],
      not_declared: [PASS, DEFAULT, '(User) -> User'],
      no_block: [CODE, DEFAULT, SIGNATURE],
      capture: [PASS.sub(':missing', 'id'), DEFAULT, SIGNATURE],
      returning: [PASS.sub(':missing', 'return nil'), DEFAULT, SIGNATURE],
      escaping: [PASS.sub(':missing', 'break nil'), DEFAULT, SIGNATURE],
      dynamic: [PASS.sub(BLOCK, 'lookup(id, &callback)').sub('def label(id)', 'def label(id, &callback)'),
                "#{DEFAULT} { :missing }", SIGNATURE],
      empty: [PASS.sub("return 42 if #{BLOCK}&.respond_to?(:name)",
                       "who = #{BLOCK}\n    return if who&.empty?"), DEFAULT, SIGNATURE],
      guarded: [PASS.sub("return 42 if #{BLOCK}&.respond_to?(:name)",
                         "if (who = #{BLOCK})\n      return 42 if who&.respond_to?(:name)\n    end"),
                DEFAULT, SIGNATURE],
      internal: ArgumentEvidence::CASES.fetch(:internal)
    }.freeze

    # Run exactly the same edits with only the previous forms of the
    # grant. This also keeps the call with no block as a positive control.
    class Plain < BlockEvidence
      KEYS = %w[lookup lookup/1 lookup/0/kw/id].freeze
    end
  end
end

if $PROGRAM_NAME == __FILE__
  control = ARGV.delete('--without-block-grants')
  (control ? CopAudit::BlockEvidence::Plain : CopAudit::BlockEvidence).measure(ARGV)
end
