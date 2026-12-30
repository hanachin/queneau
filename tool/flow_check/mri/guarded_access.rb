# frozen_string_literal: true

require_relative 'guarded_number_fixtures'

# The instrumented VM writes y when it returns from the first branch
# checkpoint. Vary just the receiver or one entry while this happens.
class GuardedAccess
  CASES = GuardedNumberFixtures::ACCESS
  NOT_FOUND = %w[missing suppressed].freeze
  INPUTS = { 'normal' => ['normal', *NOT_FOUND], 'interrupt' => %w[interrupt],
             'resume' => %w[keep neighbor key slot] }.freeze

  # A value with a comparison but no numeric predicates.
  class Tick
    def <(other) = other > -1
  end

  def initialize(mode)
    @mode = mode
    @events = []
    @table = { seconds: -1 } unless NOT_FOUND.include?(mode)
  end

  def lookup
    @events << 'lookup'
    @table
  end

  def warn
    @events << 'warn'
    nil
  end

  def raise(message)
    @events << 'raise'
    super unless @mode == 'suppressed'
  end

  def observe
    watch = TracePoint.new(:line, :c_return) do |event|
      if event.event == :line && event.method_id == :probe && event.path == GuardedNumberFixtures::PATH
        @queneau_scope = event.binding
      elsif event.event == :c_return && event.method_id == :local_variable_set && event.self.equal?(@queneau_scope)
        change
      end
    end
    watch.enable { probe(self, 17) }.inspect
  rescue NoMethodError => e
    "missing-#{e.name}"
  rescue Interrupt, RuntimeError => e
    e.class.name
  end

  def change
    @events << 'resume'
    @events << 'read' if @queneau_scope.local_variable_get(:x)
    case @mode
    when 'neighbor' then @table[:zone] = 'UTC'
    when 'key' then @table[:seconds] = Tick.new
    when 'slot' then @queneau_scope.local_variable_set(:d, @table.merge(seconds: Tick.new))
    end
    @events << (@queneau_scope.local_variable_get(:d).equal?(@table) ? 'same' : 'other')
  end

  def run
    result = observe
    Kernel.warn "R #{result} #{@events.join(',')}"
  end

  def self.execute(point, *images)
    sources = GuardedNumberFixtures.projections
    path = GuardedNumberFixtures::PATH
    CASES.each do |name|
      sources.fetch(name).each_with_index do |source, side|
        image = RubyVM::InstructionSequence.compile_prism(source, path, path, 1, specialized_instruction: false)
        abort 'changed receiver fixture' unless image.to_binary == File.binread(images.shift)

        image.eval
        INPUTS.fetch(point).each do |mode|
          Kernel.warn "S #{name} #{side} #{mode}"
          new(mode).run
        end
      end
    end
  end

  # Check where the returning handler ran, which receiver was read and
  # whether an unexpected normal return went on to call [] on nil.
  module Check
    LOOKUP = { 'afterGuard' => 22, 'afterReturn' => 17, 'fall' => 15, 'sideExit' => 21 }.freeze

    def self.absent(name, mode)
      case name
      when 'afterGuard'
        mode == 'missing' ? ['R RuntimeError lookup,raise', false] : ['R missing-[] lookup,raise', true]
      when 'sideExit' then ['R missing-[] lookup,warn', true]
      else ['R nil lookup', false]
      end
    end

    def self.expected(name, side, mode)
      late = name == 'fall'
      if NOT_FOUND.include?(mode)
        result, read = absent(name, mode)
        return [late ? ['Q n', 'B', 'P'] : ['P'], result, read]
      end

      checks = late ? ['Q -1', 'B'] : ['Q object', 'B']
      return [[*checks, 'P'], 'R Interrupt lookup', late] if mode == 'interrupt'

      normal(checks, mode, late, side)
    end

    def self.normal(checks, mode, late, side)
      events = ['lookup']
      if mode != 'normal'
        checks << 'W y'
        events << 'resume'
        events << 'read' if late
        events << (mode == 'slot' ? 'other' : 'same')
      end
      changed = !late && %w[key slot].include?(mode)
      checks.push(changed ? 'Q object' : 'Q -1', 'B') unless late
      value = changed && side == 1 ? 'missing-negative?' : 'true'
      [[*checks, 'P'], "R #{value} #{events.join(',')}", true]
    end

    def self.lookups(name, mode, read)
      return [] unless read

      receiver = NOT_FOUND.include?(mode) ? 'n' : 'object'
      ["I #{LOOKUP.fetch(name)} send object #{receiver}"]
    end

    def self.events_for(rows, tag)
      abort tag unless rows.shift == tag

      finish = rows.index { |line| line.start_with?('R ') }
      abort tag unless finish

      rows.shift(finish)
    end

    def self.verify(rows, name, side, mode)
      tag = "S #{name} #{side} #{mode}"
      events = events_for(rows, tag)
      checks, value, read = expected(name, side, mode)
      target = "I #{LOOKUP.fetch(name)} send "
      found = events.select { |line| line.start_with?(target) }
      wanted = lookups(name, mode, read)
      abort tag unless found == wanted && rows.shift == value && events.grep_v(/^I /) == checks

      return unless checks.include?('W y')

      # On fall-through, the first taken branch is after the read.
      abort tag unless (events.index('W y') > events.index(found.fetch(0))) == (name == 'fall')
    end

    def self.collect(ruby, point, images)
      env = BranchSamples.environment(point == 'normal' ? 0 : 1, jumps: true)
      env['QUENEAU_TEST_BRANCH_WRITE'] = point == 'resume' ? 'y' : nil
      _, trace, status = Open3.capture3(env, ruby, '--disable-gems', __FILE__, point, *images)
      abort trace unless status.success?

      trace.lines(chomp: true)
    end

    def self.run(ruby, paths)
      files = paths.each_slice(3).to_h { |name, a, b| [name, [a, b]] }
      images = CASES.flat_map { |name| files.fetch(name) }
      INPUTS.sum do |point, modes|
        rows = collect(ruby, point, images)
        samples = CASES.product([0, 1], modes)
        samples.each { |args| verify(rows, *args) }
        abort rows.join("\n") unless rows.empty?
        samples.size
      end
    end
  end
end

GuardedAccess.execute(*ARGV) if $PROGRAM_NAME == __FILE__
