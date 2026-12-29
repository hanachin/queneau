# frozen_string_literal: true

require 'json'
require 'open3'
require 'tmpdir'
require_relative 'number_fixtures'

# Compare the instructions in the *executed* images with the two-sided
# receipt. An invalid second input must remain visible as a counterexample
# to the user's premise, not as a failure of the slot lookup.
class NumberInputs
  DRIVER = File.expand_path('../.lake/build/bin/flow-check', __dir__)
  SOURCE = File.join(__dir__, 'number_fixtures.rb')
  PATH = NumberFixtures::PATH
  RULES = ['numeric-predicates', "block-number:#{PATH}:run:xs.visit:2:i"].freeze
  FIRST = 'start=73,zero=73,finish=73'
  BOTH = "#{FIRST},start=74,nonzero=74,finish=74".freeze
  ABORTED = "#{FIRST},start=74,finish=74".freeze
  CASES = {
    'observe' => { 'ok' => ['nonzero', BOTH], 'raise' => ['ArgumentError', ABORTED], 'nil' => nil },
    'branch' => { 'ok' => ['Interrupt', ABORTED] },
    'block-leave' => { 'ok' => ['Interrupt', FIRST] },
    'second' => { 'ok' => ['Interrupt', BOTH] },
    'method-leave' => { 'ok' => ['Interrupt', BOTH] },
    'ensure-pop' => { 'raise' => ['Interrupt', ABORTED] },
    'block-pop' => { 'raise' => ['Interrupt', ABORTED] },
    'method-pop' => { 'raise' => ['Interrupt', ABORTED] }
  }.freeze

  def self.inspect_pair(pair, rules = RULES, mode: 128)
    header = pair.flat_map { |path| [File.size(path), File.extname(path).delete_prefix('.')] }
    request = [1, 'sites', mode, *header, *rules].join(' ')
    data = "#{request}\n".b + pair.map { |path| File.binread(path) }.join
    out, err, status = Open3.capture3(DRIVER, '--ibf', stdin_data: data, binmode: true)
    abort err unless status.success?

    JSON.parse(out.lines.last.delete_prefix('1:'))
  end

  def self.receipt(pair)
    answer = inspect_pair(pair)
    sites = answer.fetch('sites')
    abort answer.inspect unless sites.one? && sites.first.fetch('requires') == RULES

    scope = sites.first.fetch('block_number')
    abort scope.inspect unless scope.values_at('argument', 'slot', 'receiver_slot') == [1, 0, 0]

    scope
  end

  def self.env(point)
    { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_NESTED' => '1',
      'QUENEAU_TEST_UNWIND' => point == 'second' ? 'block-leave' : point,
      'QUENEAU_TEST_SECOND' => point == 'second' ? '1' : nil,
      'QUENEAU_TEST_BRANCH_INTERRUPT' => point == 'branch' ? '1' : '0' }
  end

  def self.run(ruby, dir, point, cases)
    files, trace, status = Open3.capture3(env(point), ruby, '--disable-gems', SOURCE, dir, *cases.keys)
    abort trace unless status.success?

    scope = receipt(files.lines(chomp: true))
    rows = trace.lines.map(&:split).slice_before { |line| line.first == 'S' }.to_a
    abort trace unless rows.size == cases.size * 2

    cases.each_with_index do |(mode, expected), index|
      check_pair(scope, rows.fetch(index), rows.fetch(index + cases.size), mode, expected)
    end
  end

  def self.check_pair(scope, before, after, mode, expected)
    [before, after].each_with_index do |events, side|
      abort events.inspect unless events.first == ['S', side.positive?.to_s, mode]

      new(scope, side).check(events, mode, expected)
    end
    return unless expected

    checkpoints = ->(events) { events.select { |line| %w[B K P R].include?(line.first) } }
    abort [before, after].inspect unless checkpoints.call(before) == checkpoints.call(after)
  end

  def initialize(scope, side)
    @side = side
    @call = scope.fetch('call_pc').fetch(side).to_s
    @read = scope.fetch('read_pc').fetch(side).to_s
  end

  def read_values(rows)
    rows.each_cons(2).filter_map do |line, following|
      next unless line.take(3) == ['I', @read, 'getlocal_WC_0']

      following.drop(3)
    end
  end

  def check(rows, mode, expected)
    abort rows.inspect unless rows[2] == ['I', @call, 'send', 'object']

    values = [%w[0 73 object]]
    values << [mode == 'nil' ? 'n' : '1', '74', 'object'] unless mode == 'raise' || expected&.last == FIRST
    abort rows.inspect unless read_values(rows) == values

    result = expected || (@side.zero? ? ['nonzero', BOTH] : ['NoMethodError', ABORTED])
    abort rows.inspect unless rows.last == ['R', *result]
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.mktmpdir('queneau-number-') do |dir|
    NumberInputs::CASES.each { |point, cases| NumberInputs.run(ARGV.fetch(0), dir, point, cases) }
  end
  puts 'Checked number inputs, repeated calls, unwind checkpoints and the invalid second yield'
end
