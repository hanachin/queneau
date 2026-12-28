# frozen_string_literal: true

# A fresh interpreter supplies a different implementation before running
# the two fixed methods. Never modify the verifier's own String class.
module ConversionOmission
  PATH = '<queneau-vm-test>'
  SOURCE = "# frozen_string_literal: true\ndef label = 'abc'.to_s\n"
  PAIR = [SOURCE, SOURCE.sub('.to_s', '').freeze].freeze
  BODIES = { standard: nil, copy: 'dup.freeze', write: 'ConversionOmission.write; self',
             exception: 'raise ArgumentError', poll: 'itself || self' }.freeze

  def self.write
    @events << :write
  end

  def self.exercise(body, options)
    @events = []
    return label if body.nil?

    implementation = "class String; def to_s; #{body}; end; end"
    compiled = RubyVM::InstructionSequence.compile_prism(implementation, PATH, PATH, 1, options)
    original = String.instance_method(:to_s)
    begin
      compiled.eval
      label
    ensure
      String.define_method(:to_s, original)
    end
  end

  def self.outcome(body, options)
    value = exercise(body, options)
    "#{value.equal?('abc')} #{value == 'abc'} #{value.frozen?} #{@events.join(',')}"
  rescue ArgumentError, Interrupt => e
    e.class.name
  end

  def self.samples
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    PAIR.each_with_index do |text, side|
      RubyVM::InstructionSequence.compile_prism(text, PATH, PATH, 1, options).eval
      BODIES.each do |kind, body|
        warn "S conversion #{side} #{kind}"
        warn "R #{outcome(body, options)}"
      end
    end
  end

  def self.check(rows, inject)
    identical = %w[true true true]
    expected = { standard: [[], identical], copy: [[], %w[false true true]],
                 write: [[], [*identical, 'write']], exception: [[], ['ArgumentError']],
                 poll: [['objectobject'], inject.zero? ? identical : ['Interrupt']] }
    abort 'missing conversion samples' unless rows.size == BODIES.size * 2

    expected.each do |kind, observation|
      both = [0, 1].map { |side| rows.fetch([:conversion, side, kind]) }
      abort "unexpected #{kind} #{both.inspect}" unless both == [observation, [[], identical]]
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  ConversionOmission.samples
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__) do |rows, inject|
    ConversionOmission.check(rows, inject)
  end
  puts "#{count} literal to_s cases checked, including four independent violations"
end
