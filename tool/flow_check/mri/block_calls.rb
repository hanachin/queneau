# frozen_string_literal: true

require_relative 'argument_frames'
require_relative 'block_call_fixtures'

# A question about normal completion is conditional. Check the actual
# frame and continuation, then compare events, polls and unwinds even
# for invocations that never reach that continuation.
class BlockCalls
  def self.run(ruby, dir)
    totals = Hash.new(0)
    3.times do |stop|
      frames, pairs = execute(ruby, dir, stop)
      Session::FORMS.each_key.zip(pairs) do |kind, pair|
        check_proof(kind, pair)
        site = ArgumentFrames.question(kind, pair) unless kind == :guarded
        new(kind, site).compare(frames, totals, stop)
      end
      abort 'extra MRI records' unless frames.empty?
    end
    puts "paired block traces #{totals}"
  end

  def self.execute(ruby, dir, stop)
    path = File.join(__dir__, 'block_call_fixtures.rb')
    env = ArgumentFrames::ENVIRONMENT.merge('QUENEAU_TEST_UNWIND' => stop.zero? ? 'observe' : 'block-leave',
                                            'QUENEAU_TEST_SECOND' => stop == 2 ? '1' : nil)
    files, trace, status = Open3.capture3(env, ruby, '--disable-gems', path, dir)
    abort trace unless status.success?

    pairs = files.lines(chomp: true).each_slice(2).to_a
    abort 'wrong number of images' unless pairs.length == Session::FORMS.length

    [ArgumentFrames.histories(trace), pairs]
  end

  def self.check_proof(kind, pair)
    header, images = ArgumentFrames.request(kind, pair).split("\n".b, 2)
    packet = [1, 8, *header.split[2, 4]].join(' ') + "\n".b + images
    out, err, status = Open3.capture3(ArgumentFrames::DRIVER, '--ibf', stdin_data: packet, binmode: true)
    abort err unless status.success?

    expected = kind == :guarded ? '1:guards:1' : '1:no'
    abort "unexpected proof #{kind} #{out}" unless out.lines.last.chomp == expected
  end

  def initialize(kind, site)
    @kind = kind
    @pc = '3'
    @slot = kind == :guarded ? 1 : 0
    return unless site

    data = site.fetch('forwarded')
    flags = kind == :keyword ? 36 : 4
    abort "wrong send #{site}" unless site.values_at('pc', 'flags', 'argc') == [3, flags, 1]
    abort 'missing child' unless site.fetch('block') > site.fetch('record')
    abort 'wrong inputs' unless data.values_at('inputs', 'slots', 'parameters') == [['input'], [@slot], ['id']]
    abort 'wrong block slot' unless data['blockParameter'] == (kind == :named ? 'block' : nil)
  end

  def compare(frames, totals, stop)
    ArgumentFrames::INPUTS.each do |id, value|
      3.times do |failure|
        runs = [false, true].map do |side|
          rows = frames.delete([@kind, side.to_s, "#{id}-#{failure}"])
          check_slots(rows, value)
          rows.select { |r| %w[E K P R].include?(r.first) }
        end
        check_pair(totals, runs, value, stop, failure)
      end
    end
  end

  def check_slots(rows, value)
    caller = @slot.zero? ? [value] : ['n', value]
    abort 'wrong caller locals' unless rows.first == ['L', '-', *caller]

    at = rows.index { |r| r.take(3) == ['I', @pc, 'send'] }
    abort "missing retained call #{@kind}" unless at
    abort 'wrong argument' unless rows.fetch(at).drop(3) == [caller.fetch(@slot), 'object']

    # The named block slot is initialized lazily by getblockparamproxy.
    extra = { named: ['n'], keyword: ['0'] }.fetch(@kind, [])
    abort "wrong callee #{@kind}" unless rows.fetch(at + 1) == ['L', '6', *extra, value]
  end

  def check_pair(totals, runs, value, stop, failure)
    why, count = outcome(stop, failure)
    check_effects(runs, count)
    values = runs.map { |rows| rows.last.fetch(1) }
    expected = why ? [why, why] : results(value)
    abort "wrong result #{@kind} #{value} #{values}" unless values == expected

    if expected.uniq.one?
      abort "different observations #{@kind} #{runs}" unless runs.first == runs.last

      totals[why || 'normal'] += 1
    else
      totals['nil control'] += 1
    end
  end

  def check_effects(runs, count)
    effects = (1..count).map { |n| ['E', n.to_s] }
    runs.each do |rows|
      abort 'wrong effects' unless rows.select { |r| r.first == 'E' } == effects
    end
  end

  def outcome(stop, failure)
    count = { ignored: 0, without: 0, twice: 2, guarded: 2 }.fetch(@kind, 1)
    (1..count).each do |i|
      return ['RuntimeError', i] if @kind != :result && failure == i
      return ['Interrupt', @kind == :result ? 0 : i] if stop == i
    end
    [nil, @kind == :result ? 0 : count]
  end

  def results(value)
    return %w[42 42] if @kind == :result
    return %w[0 0] if @kind == :guarded && %w[n f].include?(value)
    return %w[0 42] if @kind == :without || value == 'n'

    %w[42 42]
  end
end

Dir.mktmpdir('queneau-block-calls-') { |dir| BlockCalls.run(ARGV.fetch(0), dir) }
