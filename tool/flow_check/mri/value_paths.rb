# frozen_string_literal: true

# Compile only these fixed examples. The same table drives the Ruby CLI,
# entry-certificate assertions and MRI differential tests.
class ValuePaths
  PATH = '<queneau-vm-test>'
  FORMS = {
    'n = false; n = n || 1' => true,
    'm = false; n = m || 1' => true,
    'm = nil; n = m || 2' => true,
    'm = true; n = m && 2' => true,
    'm = 1; n = m && 2' => true,
    'm = false; n = m && 2' => false,
    'm = nil; n = m && 2' => false,
    'm = true; n = m || 2' => false,
    'm = c ? false : 2; n = m || 1' => true,
    'm = c ? true : 2; n = m || 1' => false,
    'm = c ? false : 2; n = m && 1' => false,
    'm = c ? true : 2; n = m && 1' => true,
    'm = true; n = (m && 2) || 1' => true,
    'm = false; n = (m && 2) || 1' => true,
    'm = nil; n = (m && 2) || 1' => true,
    'm = true; n = m ? 2 : m' => true,
    'm = false; n = m ? 2 : m' => false,
    'm = nil; n = m ? 2 : m' => false,
    'm = true; n = m ? m : 2' => false,
    'm = false; n = m ? m : 2' => true,
    'm = nil; n = m ? m : 2' => true,
    'm = c ? true : false; n = m ? 1 : 2' => true,
    'n = c && x; n = n || 2' => true,
    'n = true; n = 2 if n' => true,
    'n = false; n = 2 if n' => false,
    'n = c ? 1 : nil; n = n || 2' => true,
    'n = c ? 1 : 2' => true,
    'n = c ? nil : 2' => false,
    'n = c ? 1 : nil' => false,
    'n = c ? produce : other' => true,
    'n = c ? (x ? 1 : 2) : 3' => true,
    'n = c ? x : user' => true,
    'n = c ? 1 : 2; m = n; n = m' => true,
    'm = c ? false : 2; n = m' => false,
    'm = c ? 1 : 2; n = m' => true,
    'n = c ? 1 : 2; while c; n = (x ? 3 : n); c = false; end' => true,
    'n = c ? 1 : 2; while c; n = (x ? nil : n); c = false; end' => false,
    'n = nil; n ||= 1' => true,
    'n = nil; n = 1 unless n' => true,
    'n = nil; n = 1 unless c' => false,
    'n = false; n ||= 2' => true,
    'n = c ? nil : 1; n ||= 2' => true,
    'n = c ? nil : 1; n ||= false' => false,
    'n = c ? 1 : 2; other(n)' => true,
    'n = c ? 1 : 2; x = 10; m = n; n = m' => true,
    'n = c ? 1 : 2; temp = c ? nil : 1' => true,
    'n = (x && y) || 2' => true,
    'n = c && 2' => true,
    'n = 0; if c; m = n; n = m; else; n = 1; end' => true,
    'n = c ? 1 : 2; while c; m = n; n = m; c = false; end' => true,
    'n = true; n ||= 2' => false,
    'n = 1; while c; n = 2; c = false; end' => true,
    'n = c ? 1 : 2; n = nil; n = c ? 1 : 2' => true,
    'n = c ? 1 : 2; n = x || n' => true,
    'n = c ? 1 : 2; n = c ? n : 3' => true,
    'n = nil; n = 2 if c; n = 1 if x' => false
  }.freeze
  INPUTS = { yes: [true, 3, -3], no: [false, 3, -3], absent: [nil, 3, -3],
             skip: [true, false, 1], both: [false, false, 1], fault: [true, 3, -3],
             other_fault: [false, 3, -3] }.freeze
  # These callers violate the declared type of a value originating in an
  # argument. All other accepted pairs have to agree for all of our inputs.
  VIOLATIONS = { 'n = c && 2' => %i[no absent both other_fault], 'n = c ? x : user' => %i[skip] }.freeze

  def self.definition(form, side)
    test = ['n > 0', 'n.positive?'].fetch(side)
    "def probe(c, x, user); #{form}; #{test}; end\n"
  end

  def initialize(input)
    @input = input
    @events = [:start]
  end

  def produce
    @events << :produce
    raise ArgumentError if @input == :fault

    4
  end

  def other(*values)
    @events << "other(#{values.join})"
    raise ArgumentError if @input == :other_fault

    -2
  end

  def y
    @events << :y
    raise ArgumentError if @input == :fault

    5
  end

  def sample
    value = begin
      probe(*INPUTS.fetch(@input))
    rescue Interrupt
      :interrupt
    rescue ArgumentError
      :argument
    rescue NoMethodError => e
      e.name
    ensure
      @events << :ensure
    end
    "#{value.inspect} #{@events.join(',')}"
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    FORMS.each_key.with_index do |form, index|
      [0, 1].each do |side|
        source = "class ValuePaths\n#{definition(form, side)}end\n"
        RubyVM::InstructionSequence.compile_prism(source, PATH, PATH, 1, **options).eval
        INPUTS.each_key do |input|
          warn "S path#{index} #{side} #{input}"
          warn "R #{new(input).sample}"
        end
      end
    end
  end

  def self.diverges?(rows, index, input, inject)
    before, after = [0, 1].map { |side| rows.fetch([:"path#{index}", side, input]) }
    return false if before == after && before.last

    unless before.first == after.first && before.last.first == ':>' &&
           after.last == [':positive?', before.last.last]
      abort "unexpected difference #{[index, input, inject, before, after].inspect}"
    end
    true
  end

  def self.check(rows, inject)
    FORMS.each_with_index do |(form, admitted), index|
      failures = INPUTS.keys.select { |input| diverges?(rows, index, input, inject) }
      if admitted
        exceptions = VIOLATIONS.fetch(form, [])
        next if inject.zero? ? failures.sort == exceptions.sort : (failures - exceptions).empty?
      elsif !inject.zero? || failures.any?
        next
      end
      abort "unexplained result #{[form, inject, failures].inspect}"
    end
    check_observations(rows, inject)
  end

  def self.check_observations(rows, inject)
    results = rows.values.map(&:last)
    fired = rows.values.select { |_, r| r.first == ':interrupt' }
    abort "unexpected checkpoint #{inject}" unless fired.all? { |polls, _| polls.size == inject }
    abort 'wrong number of interruptions' unless fired.size == [0, 634, 168, 18, 12].fetch(inject)
    return unless inject.zero?

    %w[produce other() other(2) y].each do |event|
      abort "missing #{event}" unless results.include?([':argument', "start,#{event},ensure"])
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  ValuePaths.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, jumps: true, injections: (0..4).to_a,
                                    &ValuePaths.method(:check))
  puts "#{count} path-sensitive inputs, including literal and caller violations, effects and interrupts"
end
