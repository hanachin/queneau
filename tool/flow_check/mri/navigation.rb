# frozen_string_literal: true

# Fixed, locally generated examples. No Ruby from an audit file is executed.
class Navigation
  PATH = '<queneau-vm-test>'
  RECEIVERS = %w[foo @foo @@foo $FOO FOO FOO::BAR].freeze

  def self.conditions
    calls = ['bar', 'bar(baz)'].product(['', ' { |e| e.qux }']).map(&:join)
    rows = ['!x', 'x.nil?'].product(calls, [false, true]).map do |test, call, suffix|
      original = suffix ? "x.#{call} unless #{test}" : "unless #{test}\n  x.#{call}\nend"
      [:unless, original, "x&.#{call}"]
    end
    rows << [:unless, 'x.one.two(baz) { |e| e.qux } unless x.nil?', 'x&.one&.two(baz) { |e| e.qux }']
  end

  def self.forms
    conditions + [
      [:multiply, 'x.nil? ? nil : x.*(42)', 'x&.*(42)'],
      [:assign, 'results[0] = x ? x.bar : nil', 'results[0] = x&.bar'],
      [:args, "puts(x ? x.bar : nil)\n\nresults << (x ? x.bar : nil)", "puts(x&.bar)\n\nresults << (x&.bar)"],
      [:sequence, "x ? x.bar : nil\n\nx.nil? ? nil : x.bar\n\n!x.nil? ? x.bar : nil\n\n!x ? nil : x.bar",
       (['x&.bar'] * 4).join("\n\n")],
      [:index, 'x[1].bar if x[1]', 'x[1]&.bar'],
      [:block, 'x && x.one { |a| b}.two(baz) { |e| e.qux }', 'x&.one { |a| b}&.two(baz) { |e| e.qux }']
    ]
  end

  def self.pairs
    forms.product(RECEIVERS).map do |(kind, *pair), name|
      [kind, *pair.map { |s| "#{s.gsub(/\bx\b/) { name }}\n" }]
    end
  end

  # Every read returns the same class object. A block can still run.
  class FOO
    BAR = self

    def self.bar(*)
      yield self if block_given?
      self
    end

    class << self
      alias one bar
      alias two bar
      alias qux bar
      alias * bar
      alias [] bar
    end
  end

  @@foo = $FOO = FOO # rubocop:disable Style/ClassVars, Style/GlobalVars

  def initialize
    @foo = FOO
    @results = []
  end

  def foo = FOO
  def baz = 1
  def b = 2
  attr_reader :results

  def puts(_value) = nil

  def sample
    probe
    :done
  rescue Interrupt
    :interrupt
  end

  def self.run
    options = ENV['QUENEAU_TEST_SPECIALIZED'] ? {} : { specialized_instruction: false }
    pairs.each_with_index do |(kind, *pair), i|
      pair.each_with_index do |expression, side|
        source = "class Navigation\n  def probe\n#{expression}  end\nend"
        RubyVM::InstructionSequence.compile_prism(source, PATH, PATH, 1, **options).eval
        warn "S #{kind} #{side} case#{i}"
        warn "R #{new.sample}"
      end
    end
  end

  POLLS = { unless: %w[f], multiply: %w[f], assign: %w[jobject0objectn],
            args: %w[jobjectobject jobjectobject], sequence: %w[f], index: [], block: [] }.freeze

  def self.check(rows, inject)
    pairs.each_with_index do |(kind, *), i|
      [0, 1].each do |side|
        expected = side.zero? ? POLLS.fetch(kind) : []
        cut = inject.between?(1, expected.length)
        actual = rows.fetch([kind, side, :"case#{i}"])
        want = cut ? [expected.take(inject), ['interrupt']] : [expected, ['done']]
        abort "navigation #{[kind, side, i, inject, want, actual].inspect}" unless actual == want
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__ && ARGV == ['--samples']
  Navigation.run
elsif $PROGRAM_NAME == __FILE__
  require 'open3'
  require_relative 'branch_samples'
  count = BranchSamples.check_modes(ARGV.fetch(0), __FILE__, jumps: true, injections: [0, 1, 2],
                                    &Navigation.method(:check))
  puts "#{count} navigation samples including forward jumps and two interrupt positions"
end
