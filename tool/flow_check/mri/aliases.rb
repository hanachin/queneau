# frozen_string_literal: true

# Fixed fixtures only. Compile the same sends for the verifier and for
# an isolated MRI. Two scenarios deliberately violate the declaration.
module AliasFixtures
  RECEIVERS = {
    '0' => Integer, '1' => Integer, '12345678901234567890123456789' => Integer, '0.5' => Float,
    '"a"' => String, '[]' => Array, '[1, 2]' => Array, '[world]' => Array
  }.freeze
  CASES = %i[normal first_error second_error call_error first_interrupt second_interrupt
             call_interrupt change_both change_one observe_name].freeze
  NAMES = %i[queneau_left queneau_right].freeze

  def self.samples
    RECEIVERS.keys.product(['.', '&.']).map do |value, operator|
      [RECEIVERS.fetch(value), NAMES.map { |name| source(value, operator, name) }]
    end
  end

  def self.source(value, operator, name)
    <<~RUBY
      def probe(world)
        #{value}#{operator}#{name}(world.read(:first), world.read(:second))
      rescue ArgumentError
        world.note(:error)
      rescue Interrupt
        world.note(:interrupt)
      ensure
        world.note(:ensure)
      end
    RUBY
  end

  # A replacement during argument evaluation is observable by the send.
  class World
    attr_reader :log

    def initialize(type, scenario)
      @type = type
      @scenario = scenario
      @log = []
      type.class_eval do
        define_method(:queneau_original) { |world, token| world.finish(:original, token, __callee__) }
        define_method(:queneau_updated) { |world, token| world.finish(:updated, token, __callee__) }
        alias_method :queneau_left, :queneau_original
        alias_method :queneau_right, :queneau_original
      end
      raise 'unexpected entry table' unless type.instance_method(NAMES.first) == type.instance_method(NAMES.last)
    end

    def note(event)
      @log << event
      event
    end

    def read(pos)
      note(pos)
      fail_at(pos)
      return self if pos == :first

      @type.alias_method(:queneau_left, :queneau_updated) if %i[change_both change_one].include?(@scenario)
      @type.alias_method(:queneau_right, :queneau_updated) if @scenario == :change_both
      :token
    end

    def finish(version, token, name)
      raise 'wrong argument' unless token == :token

      note(version)
      fail_at(:call)
      @scenario == :observe_name ? name : version
    end

    private

    def fail_at(pos)
      raise ArgumentError if @scenario == :"#{pos}_error"
      raise Interrupt if @scenario == :"#{pos}_interrupt"
    end
  end

  def self.expected(scenario, name)
    case scenario
    when :first_error then [:error, %i[first error ensure]]
    when :first_interrupt then [:interrupt, %i[first interrupt ensure]]
    when :second_error then [:error, %i[first second error ensure]]
    when :second_interrupt then [:interrupt, %i[first second interrupt ensure]]
    when :call_error then [:error, %i[first second original error ensure]]
    when :call_interrupt then [:interrupt, %i[first second original interrupt ensure]]
    when :observe_name then [name, %i[first second original ensure]]
    else expected_version(scenario, name)
    end
  end

  def self.expected_version(scenario, name)
    changed = scenario == :change_both || (scenario == :change_one && name == NAMES.first)
    version = changed ? :updated : :original
    [version, [:first, :second, version, :ensure]]
  end

  def self.run
    samples.each do |type, sources|
      sources.zip(NAMES).each do |source, name|
        RubyVM::InstructionSequence.compile_prism(source, specialized_instruction: false).eval
        CASES.each do |scenario|
          world = World.new(type, scenario)
          actual = [Object.new.send(:probe, world), world.log]
          next if expected(scenario, name) == actual

          abort "unexpected result for #{[type, name, scenario, actual].inspect}"
        end
      end
    end
    puts "#{samples.size * NAMES.size * CASES.size} alias executions including two violated assumptions"
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV == ['--samples']
    AliasFixtures.run
  else
    exec({ 'RUBYOPT' => nil }, ARGV.fetch(0), '--disable-gems', __FILE__, '--samples')
  end
end
