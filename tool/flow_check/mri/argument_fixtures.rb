# frozen_string_literal: true

# Only these exact method bodies run under the instrumented MRI. The
# observed methods never capture their environment. Different constants
# in adjacent slots expose a reversed read or an extra hidden slot.
module ArgumentFixtures
  PATH = '<queneau-vm-test>'
  FORMS = {
    one: %w[key key input input],
    two: ['key, alt', 'key', 'input, other', 'input, other'],
    swapped: ['key, alt', 'key', 'input, other', 'other, input'],
    reassigned: %w[key key input input],
    optional: ['key = nil', 'key', 'input', 'input'],
    keyword: ['key:', 'key', 'input', 'key: input'],
    caller: ['key:', 'key', 'input:', 'key: input'],
    mixed: ['key, alt:', 'key', 'input, other', 'input, alt: other'],
    both: ['key:, alt:', 'key', 'input, other', 'key: input, alt: other'],
    reversed: ['key:, alt:', 'key', 'input, other', 'alt: input, key: other'],
    swap_values: ['key:, alt:', 'key', 'input, other', 'key: other, alt: input']
  }.freeze
  ACCEPT = %i[one two keyword caller mixed both].freeze
  VALUES = { n: nil, f: false, t: true, number: 17 }.freeze

  def self.source(kind, after)
    signature, result, caller, arguments = FORMS.fetch(kind)
    assign = 'input = nil; ' if kind == :reassigned
    <<~RUBY
      class Session
        def lookup(#{signature}) = #{result}
        def label(#{caller})
          #{assign}return 42 if lookup(#{arguments})#{after ? '.' : '&.'}respond_to?(:itself)
          0
        end
      end
    RUBY
  end

  def self.run(dir, kind, after)
    text = source(kind, after)
    iseq = RubyVM::InstructionSequence.compile_prism(text, PATH, PATH, 1)
    file = File.join(dir, "#{kind}-#{after}.#{iseq.source_hash}")
    File.binwrite(file, iseq.to_binary)
    puts file
    iseq.eval
    VALUES.each do |id, value|
      args = FORMS.fetch(kind)[2].include?(',') ? [value, 73] : [value]
      warn "A #{kind} #{after} #{id}"
      result = kind == :caller ? Session.new.label(input: value) : Session.new.label(*args)
      warn "R #{result}"
    end
  end
end

if $PROGRAM_NAME == __FILE__
  ArgumentFixtures::FORMS.each_key do |kind|
    [false, true].each { |after| ArgumentFixtures.run(ARGV.fetch(0), kind, after) }
  end
end
