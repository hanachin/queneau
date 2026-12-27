# frozen_string_literal: true

# Only fixed fixtures are compiled and evaluated in the instrumented MRI.
# The Q records are taken at RUBY_VM_CHECK_INTS, before the branch trailer.
module PredicateFixtures
  INPUTS = [nil, false, true, 0, 'text', :error].freeze
  PAIRS = {
    accepted: ['!!x; if x != nil', '!x.nil?; if !x.nil?'],
    different_input: ['if !!x', 'if x'],
    inverted: ['if !x', 'unless x']
  }.freeze

  def self.source(condition)
    <<~RUBY
      def probe(source, effects)
        x = source.call
        #{condition}
          effects << :yes
        else
          effects << :no
        end
      rescue ArgumentError
        effects << :error
      rescue Interrupt
        effects << :interrupt
      ensure
        effects << :ensure
      end
    RUBY
  end

  def self.exercise(input)
    events = []
    get = lambda do
      events << :read
      raise ArgumentError if input == :error

      input
    end
    Object.new.send(:probe, get, events)
    events.join(',')
  end

  def self.run
    path = '<queneau-vm-test>'
    PAIRS.each do |name, versions|
      versions.each_with_index do |condition, side|
        RubyVM::InstructionSequence.compile_prism(source(condition), path, path, 1,
                                                  specialized_instruction: false).eval
        INPUTS.each_with_index do |input, i|
          warn "S #{name} #{side} #{i}"
          warn "R #{exercise(input)}"
        end
      end
    end
  end

  # Each column has one entry per input, in INPUTS order.
  # The last column covers an exception during receiver evaluation.
  POLLS = {
    accepted: [%w[f - - - - -], %w[f - - - - -]],
    different_input: [%w[f f - - - -], %w[n f - - - -]],
    inverted: [%w[- - f f f -], %w[n f - - - -]]
  }.freeze
  EVENTS = {
    accepted: %w[no yes yes yes yes error],
    different_input: %w[no no yes yes yes error],
    inverted: %w[yes yes no no no error]
  }.freeze

  def self.traces(ruby, inject)
    env = { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_BRANCH_INTERRUPT' => inject ? '1' : '0',
            'QUENEAU_TEST_POLL_INPUTS' => '1', 'QUENEAU_TEST_UNWIND' => nil,
            'QUENEAU_SNAPSHOT' => nil, 'RUBYOPT' => nil }
    _, trace, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, '--samples')
    abort trace unless status.success?

    key = nil
    trace.lines.each_with_object({}) do |line, rows|
      kind, *fields = line.split
      case kind
      when 'S'
        key = [fields[0].to_sym, fields[1].to_i, INPUTS.fetch(fields[2].to_i)]
        rows[key] = [[], nil]
      when 'Q' then rows.fetch(key).first << fields
      when 'R' then rows.fetch(key)[1] = fields.fetch(0)
      end
    end
  end

  def self.check(ruby, inject)
    rows = traces(ruby, inject)
    PAIRS.each_key do |name|
      INPUTS.each_with_index do |input, i|
        [0, 1].each do |side|
          token = POLLS.fetch(name)[side][i]
          polls = token == '-' ? [] : [[token]]
          outcome = inject && polls.any? ? 'interrupt' : EVENTS.fetch(name)[i]
          actual = rows.fetch([name, side, input])
          next if actual == [polls, "read,#{outcome},ensure"]

          abort "predicate trace #{[name, side, input, inject, actual].inspect}"
        end
      end
    end
    rows.length
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  PredicateFixtures.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  count = [false, true].sum { |inject| PredicateFixtures.check(ARGV.fetch(0), inject) }
  puts "#{count} predicate executions checked at MRI branch polls, including two held pairs"
end
