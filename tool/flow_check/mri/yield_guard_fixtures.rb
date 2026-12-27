# frozen_string_literal: true

# Only literal fixture bodies run inside the patched MRI.
module YieldGuardFixtures
  # The call result is independent of the truthiness of the item.
  class Item
    def initialize(value)
      @value = value
    end

    def foo
      warn "E call #{@value}"
      raise ArgumentError, 'bad item' if @value == :error

      @value
    end
  end

  TESTS = { 'empty' => [], 'one' => [1], 'three' => [1, 2, 3], 'error' => [1, :error, 3],
            'returned' => [1, :falsy, :nothing], 'nil' => [1, nil, 3], 'false' => [1, false, 3] }.freeze

  def self.exercise(values)
    items = values.map do |v|
      v && Item.new({ falsy: false, nothing: nil }.fetch(v, v))
    end
    check(items).inspect
  rescue Interrupt, ArgumentError, NoMethodError => e
    [e.class, e.is_a?(NoMethodError) ? e.name : e.message, e.cause&.class].join(' ')
  end

  def self.source(saved, after)
    old = saved ? 'x && x.foo' : 'x.foo if x'
    "def check(xs); xs.map { |x| #{after ? 'x&.foo' : old} }; end"
  end
end

if $PROGRAM_NAME == __FILE__
  file = '<queneau-vm-test>'
  [false, true].repeated_permutation(2) do |saved, after|
    body = RubyVM::InstructionSequence.compile_prism(YieldGuardFixtures.source(saved, after), file, file, 1)
    key = "map-#{saved}-#{after}"
    path = File.join(ARGV.fetch(0), "#{key}.#{body.source_hash}")
    File.binwrite(path, body.to_binary)
    puts path
    body.eval
    tests = YieldGuardFixtures::TESTS
    tests = tests.merge('twice' => [nil, nil, 1]) if saved
    tests.each do |test, values|
      warn "A #{key} #{test}"
      warn "R #{YieldGuardFixtures.exercise(values)}"
    end
  end
end
