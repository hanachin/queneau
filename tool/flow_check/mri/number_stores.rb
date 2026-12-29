# frozen_string_literal: true

require_relative 'number_inputs'

# Same IBFs, different paths to a local. Interrupt the program before
# and after the load, including the descent into the exception handlers.
class NumberStores
  SOURCE = File.join(__dir__, 'number_store_fixtures.rb')
  RULE = ['numeric-predicates'].freeze
  # Mode, interrupt, producer, value written, value read, return/exception and effects.
  # A dash denotes an instruction that must not run.
  CASES = {
    'immediate' => [
      %w[ok normal size 0 0 zero size,zero,ensure],
      %w[ok first size 0 0 Interrupt size,zero,ensure],
      %w[failed normal size - - ArgumentError size,ensure],
      %w[failed ensure-pop size - - Interrupt size,ensure],
      %w[nil normal size n n other size,other,ensure]
    ],
    'join' => [
      %w[ok normal size 0 0 zero size,zero,ensure],
      %w[else normal length 1 1 other length,other,ensure],
      %w[ok first size 0 - Interrupt size,ensure],
      %w[else first - - - Interrupt ensure],
      %w[else second length 1 1 Interrupt length,ensure]
    ],
    'carry' => [
      %w[ok normal to_i 2 2 other to_i,between,other,ensure],
      %w[else normal to_i 2 2 other to_i,other,ensure],
      %w[raise normal to_i 2 - ArgumentError to_i,between,ensure],
      %w[raise method-pop to_i 2 - Interrupt to_i,between,ensure],
      %w[else first to_i 2 - Interrupt to_i,ensure],
      %w[else second to_i 2 2 Interrupt to_i,ensure],
      %w[else y to_i 2 2 other to_i,other,ensure],
      %w[else x to_i 2 n other to_i,other,ensure]
    ],
    'resume' => [
      %w[ok normal size 0 0 zero enter,retry,enter,size,zero,ensure],
      %w[ok rescue-pop - - - Interrupt enter,retry,ensure],
      %w[failed normal size - - ArgumentError enter,retry,enter,size,ensure]
    ]
  }.freeze

  def self.run(ruby, dir)
    CASES.each do |kind, cases|
      cases.each { |args| new(kind, args).check(ruby, dir) }
    end
    puts "#{CASES.values.sum(&:length)} paired assignment traces, including two violated premises"
  end

  def initialize(kind, args)
    @kind = kind
    @mode, @point, @producer, @stored, @read, *@expected = args
    @write = @point if %w[x y].include?(@point)
  end

  def env
    count = { 'first' => 1, 'second' => 2, 'x' => 1, 'y' => 1 }.fetch(@point, 0)
    { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_UNWIND' => @point, 'QUENEAU_TEST_JUMPS' => '1',
      'QUENEAU_TEST_POLL_INPUTS' => '1', 'QUENEAU_TEST_BRANCH_WRITE' => @write,
      'QUENEAU_TEST_BRANCH_INTERRUPT' => count.to_s }
  end

  def check(ruby, dir)
    files, trace, status = Open3.capture3(env, ruby, '--disable-gems', SOURCE, dir, @kind, @mode)
    abort trace unless status.success?

    info = evidence(files.lines(chomp: true))
    rows = trace.lines.map(&:split).slice_before { |r| r.first == 'S' }.to_a
    abort trace unless rows.size == 2

    rows.each_with_index { |events, side| check_execution(events, info, side) }
    return if @write == 'x' || @mode == 'nil'

    before, after = rows
    abort trace unless checkpoints(before) == checkpoints(after)
  end

  def checkpoints(events)
    events.reject { |r| %w[I S].include?(r.first) }.map { |r| r.first == 'H' ? r.take(2) : r }
  end

  def check_execution(events, info, side)
    abort events.inspect unless events.first == ['S', side.positive?.to_s, @mode]
    abort events.inspect unless events.last == ['R', *result(side)]
    abort events.inspect unless events.select { |r| r.first == 'W' } == (@write ? [['W', @write]] : [])

    check_site(events.take_while { |r| r.take(2) != %w[H ensure] }, info, side)
  end

  def evidence(pair)
    answer = NumberInputs.inspect_pair(pair, RULE)
    sites = answer.fetch('sites')
    abort answer.inspect unless sites.one? && sites.first.fetch('requires') == RULE

    info = sites.first.fetch('assigned_number')
    direct = %w[immediate resume].include?(@kind)
    assumptions = direct ? ['numeric-result'] : %w[numeric-result private-slot]
    abort info.inspect unless info.values_at('immediate', 'assumes', 'slot') == [direct, assumptions, 0]

    info
  end

  def result(side)
    return @expected if side.zero?
    return %w[NoMethodError size,ensure] if @mode == 'nil'
    return %w[NoMethodError to_i,ensure] if @write == 'x'

    @expected
  end

  def check_site(events, info, side)
    records = info.fetch('stores')
    check_writes(records, events, side)
    pc = info.fetch('read_pc').fetch(side).to_s
    values = events.each_cons(2).filter_map do |line, following|
      following.fetch(3) if line.take(3) == ['I', pc, 'getlocal_WC_0']
    end
    abort events.inspect unless values == [@read] - ['-']
  end

  def producers(records, events, side)
    records.filter_map do |record|
      pc = record.fetch('producer_pc').fetch(side).to_s
      record.fetch('subject') if events.any? { |r| r.take(3) == ['I', pc, 'send'] }
    end
  end

  def check_writes(records, events, side)
    calls = producers(records, events, side)
    writes = records.filter_map do |record|
      pc = record.fetch('write_pc').fetch(side).to_s
      row = events.find { |r| r.take(3) == ['I', pc, 'setlocal_WC_0'] }
      [record.fetch('subject'), row.fetch(3)] if row
    end
    abort events.inspect unless calls == [@producer] - ['-']
    abort events.inspect unless writes == (@stored == '-' ? [] : [[@producer, @stored]])
  end
end

Dir.mktmpdir('queneau-stores-') { |dir| NumberStores.run(ARGV.fetch(0), dir) } if $PROGRAM_NAME == __FILE__
