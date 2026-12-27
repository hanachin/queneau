# frozen_string_literal: true

# Compare the values MRI actually keeps on its stack when polling. Only
# these fixed sources run, in the separately instrumented interpreter.
module ReadFixtures
  PAIRS = {
    stable: ['source.call && source.call.touch', 'source.call&.touch'],
    redundant: ['x && x&.touch', 'x&.touch'],
    chain: ['x && x.one.touch', 'x&.one&.touch'],
    local: ['x && x.touch', 'x&.touch'],
    extra: ['x && x.touch && :last', 'x&.touch && :last'],
    discarded: ['x && x.touch; :last', 'x&.touch; :last'],
    conditional: ['if x; x.touch; end', 'x&.touch'],
    slots: ['@x = x; @written = @x && @x.touch; [defined?(@x), @written].last',
            '@x = x; @written = @x&.touch; [defined?(@x), @written].last']
  }.freeze

  def self.source(name, expression)
    <<~RUBY
      def probe(source, effects)
        #{'x = source.call' unless name == :stable}
        #{expression}
      rescue ArgumentError
        :error
      rescue NoMethodError
        :missing
      rescue Interrupt
        :interrupt
      ensure
        effects << :ensure
      end
    RUBY
  end

  def self.receiver(events, result, name = nil)
    Object.new.tap do |obj|
      obj.define_singleton_method(:one) do
        events << :one
        case name
        when :bad_nil then nil
        when :one_false then false
        when :one_error then raise ArgumentError
        else self
        end
      end
      obj.define_singleton_method(:touch) do
        events << :touch
        raise ArgumentError if result == :raise

        result
      end
    end
  end

  def self.exercise(name)
    effects = []
    first = receiver(effects, name == :downstream ? :raise : :first, name)
    second = receiver(effects, :second)
    index = 0
    source = lambda do
      index += 1
      effects << :read if name == :counter
      case name
      when :nil then nil
      when :falsy then false
      when :error then raise ArgumentError
      when :change then index == 1 ? first : second
      when :later then index == 1 ? first : raise(ArgumentError)
      else first
      end
    end
    value = Object.new.send(:probe, source, effects)
    [value.inspect, effects.join(',')].join(' ')
  end

  EXAMPLES = {
    ordinary: [':first', 'touch,ensure'], error: [':error', 'ensure'],
    downstream: [':error', 'touch,ensure'], nil: %w[nil ensure],
    counter: [':first', 'read,touch,ensure'], change: [':first', 'touch,ensure'],
    later: [':first', 'touch,ensure'], falsy: %w[:missing ensure]
  }.freeze

  def self.samples(key)
    case key
    when :stable then EXAMPLES.keys
    when :slots then %i[nil ordinary downstream]
    when :chain then %i[nil ordinary bad_nil one_false one_error error downstream]
    else %i[nil ordinary]
    end
  end

  def self.run
    path = '<queneau-vm-test>'
    PAIRS.each do |key, expressions|
      expressions.each_with_index do |expr, side|
        code = source(key, expr)
        RubyVM::InstructionSequence.compile_prism(code, path, path, 1, specialized_instruction: false).eval
        samples(key).each do |name|
          warn "S #{key} #{side} #{name}"
          warn "R #{exercise(name)}"
        end
      end
    end
  end
end
