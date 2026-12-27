# frozen_string_literal: true

# The same callers with the cache body inside or outside the instrumented
# region. The latter is a projection, not a claim that MRI omits that poll.
class CacheExample
  PATH = '<queneau-vm-test>'
  PAIR = ['fetch && fetch.succ', 'fetch&.succ'].freeze
  INPUTS = %i[cold warm absent fails].freeze

  def self.definition(expr)
    <<~RUBY
      class CacheExample
        def probe
          #{expr}
        rescue Interrupt
          :interrupt
        rescue ArgumentError
          :error
        ensure
          @events << :ensure
        end
      end
    RUBY
  end

  def compute
    @events << :fill
    raise ArgumentError if @input == :fails

    3 unless @input == :absent
  end

  def sample(input)
    @events = []
    @input = input
    @cached = 3 if input == :warm
    [probe.inspect, @events.join(',')].join(' ')
  end

  def self.run
    %i[caller both].each do |region|
      path = region == :both ? PATH : 'getter.rb'
      getter = 'class CacheExample; def fetch; @cached ||= compute; end; end'
      RubyVM::InstructionSequence.compile_prism(getter, path, path, 1, specialized_instruction: false).eval
      PAIR.each_with_index do |expr, side|
        RubyVM::InstructionSequence.compile_prism(definition(expr), PATH, PATH, 1, specialized_instruction: false).eval
        INPUTS.each do |input|
          warn "S #{region} #{side} #{input}"
          warn "R #{new.sample(input)}"
        end
      end
    end
  end

  def self.polls(region, side, input)
    return ['nn'] if input == :absent
    return [] if input == :fails || region == :caller

    Array.new((input == :warm ? 2 : 1) - side, '33')
  end

  def self.check(ruby, inject)
    data = BranchSamples.collect(ruby, __FILE__, inject)
    %i[caller both].product([0, 1], INPUTS).each do |key|
      points = polls(*key)
      trapped = inject.between?(1, points.length)
      value = { absent: 'nil', fails: ':error' }.fetch(key.last, '4')
      order = key.last == :warm ? 'ensure' : 'fill,ensure'
      # The injection index restarts on entry to each instrumented method.
      want = [trapped ? points.take(1) : points, [trapped ? ':interrupt' : value, order]]
      abort "cache #{[key, inject, want, data[key]].inspect}" unless data.fetch(key) == want
    end
    data.size
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  CacheExample.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = [0, 1].sum { |inject| CacheExample.check(ARGV.fetch(0), inject) }
  puts "#{count} cache executions checked with caller-only and nested branch polls"
end
