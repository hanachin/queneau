# frozen_string_literal: true

require_relative 'handler_fixtures'
require_relative 'branches'
require_relative 'handler_history'

# Compare the whole history of each test, including successful cleanup,
# $!, cause, the parent's resume PC at child entry, and every marked poll.
class LiveHandlers
  FIXTURES = 'handler_fixtures.rb'
  LAWS = LiveBranches::LAWS
  DRIVER = File.expand_path('../.lake/build/bin/handler-check', __dir__)
  INJECT = %w[none gate-1 gate-2 rescue-miss rescue-leave method-leave rescue-pop ensure-pop method-pop].freeze
  PER_RUN = HandlerFixtures::MODES.size * 4 * HandlerFixtures::TESTS.size

  def self.predictions(pair, driver, laws)
    out, err, status = Open3.capture3(driver, '--probe', *pair, *laws)
    abort err unless status.success?

    JSON.parse(out) || abort("unrecognized pair #{pair}")
  end

  def self.predict(files, driver, laws)
    files.each_slice(2).with_object({}) do |pair, rows|
      result = predictions(pair, driver, laws)
      result.fetch('samples').each do |sample|
        side = sample.fetch('after') ? 1 : 0
        key = File.basename(pair.fetch(side)).split('.').first
        pc = result.fetch('stops').fetch(side)
        rows[[key, sample.fetch('test'), sample.fetch('inject')]] = sample.fetch('trace').map do |event|
          yield event, pc, result
        end
      end
    end
  end

  def self.handler_pc(event, stop, result)
    pc = stop + (result.fetch('rescue') ? 1 : 0)
    { 'rescue' => "rescue #{pc}", 'ensure' => "ensure #{pc + 5}" }.fetch(event, event)
  end

  def self.category(saved, test, _events)
    return test if test == 'false'
    return 'direct nil' if saved == 'false' && test == 'nil'

    'within premises'
  end

  # Compare old/new only after independently checking every absolute PC.
  def self.record(totals, pairs, key, events)
    name, test, injection = key
    mode, saved, after = name.split('-')
    logical = events.map { |event| event.sub(/\A(rescue|ensure) \d+\z/, '\1') }
    pair = [mode, saved, test, injection]
    return pairs[pair] = logical if after == 'false'

    old = pairs.delete(pair) { abort "missing side #{pair}" }
    group = category(saved, test, old)
    abort "unexpected divergence #{pair}" if group == 'within premises' && old != logical

    totals[group][:pairs] += 1
    totals[group][:trace] += 1 if old == logical
    totals[group][:result] += 1 if old.last == logical.last
  end

  def self.compare_one(key, lines, expected)
    actual = HandlerHistory.history(lines)
    want = expected.delete(key)
    abort "#{key.inspect} MRI #{actual.inspect}, Lean #{want.inspect}" unless actual == want

    actual
  end

  def self.compare(trace, injection, expected, totals)
    pairs = {}
    trace.lines.map(&:split).slice_before { |row| row.first == 'A' }.each do |lines|
      abort 'unexpected MRI trace' unless lines.first.first == 'A' && lines.last.first == 'R'

      key = [lines.first[1], lines.first[2], injection]
      record(totals, pairs, key, compare_one(key, lines, expected))
    end
    abort "unpaired runs #{pairs.keys}" unless pairs.empty?
  end

  def self.environment(injection)
    { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_BRANCH_INTERRUPT' => injection.delete_prefix('gate-'),
      'QUENEAU_TEST_UNWIND' => injection, 'QUENEAU_TEST_NESTED' => nil, 'QUENEAU_TEST_SECOND' => nil,
      'QUENEAU_TEST_REPEAT' => nil,
      'QUENEAU_SNAPSHOT' => nil, 'RUBYOPT' => nil }
  end

  def self.capture(ruby, dir, injection)
    env = environment(injection)
    files, trace, status = Open3.capture3(env, ruby, '--disable-gems', File.join(__dir__, self::FIXTURES), dir)
    abort trace unless status.success?
    [files, trace]
  end

  def self.verify(ruby, dir)
    totals = Hash.new { |h, k| h[k] = Hash.new(0) }
    expected = nil
    self::INJECT.each_with_index do |injection, i|
      files, trace = capture(ruby, dir, injection)
      expected ||= predict(files.lines(chomp: true), self::DRIVER, self::LAWS, &method(:handler_pc))
      abort 'incomplete handler prediction' unless expected.size == self::PER_RUN * (self::INJECT.size - i)
      compare(trace, injection, expected, totals)
    end
    abort "unobserved cases #{expected.keys.inspect}" unless expected.empty?

    report(totals)
  end

  def self.report(totals)
    puts "#{self::PER_RUN * self::INJECT.size} #{name} executions agree on effects, PCs, polls, returns and exceptions"
    totals.each do |group, row|
      puts "#{group} (#{row[:pairs]} pairs), same history #{row[:trace]}, same result #{row[:result]}"
    end
  end
end

Dir.mktmpdir { |dir| LiveHandlers.verify(ARGV.fetch(0), dir) } if $PROGRAM_NAME == __FILE__
