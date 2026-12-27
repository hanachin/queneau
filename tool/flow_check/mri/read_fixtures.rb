# frozen_string_literal: true

# Compare the values MRI actually keeps on its stack when polling. Only
# these fixed sources run, in the separately instrumented interpreter.
module ReadFixtures
  PAIRS = {
    stable: ['source.call && source.call.touch', 'source.call&.touch'],
    local: ['x && x.touch', 'x&.touch'],
    extra: ['x && x.touch && :last', 'x&.touch && :last'],
    discarded: ['x && x.touch; :last', 'x&.touch; :last'],
    conditional: ['if x; x.touch; end', 'x&.touch']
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

  def self.receiver(events, result)
    Object.new.tap do |obj|
      obj.define_singleton_method(:touch) do
        events << :touch
        raise ArgumentError if result == :raise

        result
      end
    end
  end

  def self.exercise(name)
    effects = []
    first = receiver(effects, name == :downstream ? :raise : :first)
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

  def self.run
    path = '<queneau-vm-test>'
    PAIRS.each do |key, expressions|
      expressions.each_with_index do |expr, side|
        code = source(key, expr)
        RubyVM::InstructionSequence.compile_prism(code, path, path, 1, specialized_instruction: false).eval
        EXAMPLES.each_key do |name|
          next if key != :stable && !%i[nil ordinary].include?(name)

          warn "S #{key} #{side} #{name}"
          warn "R #{exercise(name)}"
        end
      end
    end
  end
end
