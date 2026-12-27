# frozen_string_literal: true

require 'json'
require 'open3'
require 'tmpdir'

# Compare only the gate's polls. Calls (including raise) and leave have
# independent checkpoints which must not count as conditional branches.
module LiveBranches
  DRIVER = File.expand_path('../.lake/build/bin/branch-check', __dir__)
  LAWS = %w[exception-construction string-concatenation string:arg].freeze

  def self.predict(files)
    files.each_slice(2).with_object({}) do |pair, rows|
      out, err, status = Open3.capture3(DRIVER, '--probe', *pair, *LAWS)
      abort err unless status.success?

      JSON.parse(out).fetch('samples').each do |sample|
        path = sample.fetch('after') ? pair.last : pair.first
        key = File.basename(path).split('.').first
        rows[[key, sample.fetch('test'), sample.fetch('inject')]] = sample.values_at('exit', 'calls', 'polls')
      end
    end
  end

  def self.outcome(lines)
    stack = nil
    calls = 0
    polls = []
    lines.take_while { |row| !%w[putself putnil].include?(row[2]) }.each do |row|
      case row.first
      when 'I'
        calls += 1 if row[2] == 'send'
        stack = row.drop(3)
      when 'B'
        polls << stack
      end
    end
    [lines.last.fetch(1), calls, polls]
  end

  def self.compare(trace, injection, expected)
    trace.lines.map(&:split).slice_before { |row| row.first == 'A' }.each do |lines|
      abort 'unexpected MRI trace' unless lines.first.first == 'A' && lines.last.first == 'R'

      key = [lines.first[1], lines.first[2], injection]
      actual = outcome(lines)
      want = expected.delete(key)
      abort "#{key.inspect} MRI #{actual.inspect}, Lean #{want.inspect}" unless actual == want
    end
  end

  def self.verify(ruby, dir)
    expected = nil
    3.times do |n|
      env = { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_BRANCH_INTERRUPT' => n.to_s,
              'QUENEAU_SNAPSHOT' => nil, 'RUBYOPT' => nil }
      files, trace, status = Open3.capture3(env, ruby, '--disable-gems', File.join(__dir__, 'branch_fixtures.rb'), dir)
      abort trace unless status.success?

      expected ||= predict(files.lines(chomp: true))
      abort 'incomplete branch prediction' unless expected.size == 120 - (40 * n)
      compare(trace, n, expected)
    end
    abort "unobserved cases #{expected.keys.inspect}" unless expected.empty?

    puts '120 branch executions agree on destination, predicate calls and checkpoint stacks'
  end
end

Dir.mktmpdir { |dir| LiveBranches.verify(ARGV.fetch(0), dir) } if $PROGRAM_NAME == __FILE__
