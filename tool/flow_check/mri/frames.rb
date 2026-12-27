# frozen_string_literal: true

require_relative 'branches'
require_relative 'frame_fixtures'
require_relative 'factory_fixtures'
require_relative 'message_fixtures'

# Match the original PCs and all input stacks separately against MRI.
# The two versions need not have equal instruction counts.
module LiveFrames
  DRIVER = File.expand_path('../.lake/build/bin/frame-check', __dir__)
  INJECT = %w[none branch rescue-skip rescue-miss rescue-leave method-leave
              rescue-pop ensure-pop method-pop].freeze

  def self.capture(ruby, dir, injection, calls)
    env = { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_BRANCH_INTERRUPT' => injection == 'branch' ? '1' : '0',
            'QUENEAU_TEST_UNWIND' => injection, 'QUENEAU_TEST_NESTED' => nil,
            'QUENEAU_TEST_CALLS' => calls ? '1' : nil,
            'QUENEAU_SNAPSHOT' => nil, 'RUBYOPT' => nil }
    files, trace, status = Open3.capture3(env, ruby, '--disable-gems', File.join(__dir__, 'frame_fixtures.rb'), dir)
    abort trace unless status.success?

    [files.lines(chomp: true), trace]
  end

  def self.predict(files, calls)
    args = calls ? ['--calls', *files] : files
    out, err, status = Open3.capture3(DRIVER, *args)
    abort err unless status.success?

    JSON.parse(out).to_h do |row|
      key = row.values_at('side', 'mode', 'provided', 'injection')
      [key, row.fetch('trace')]
    end
  end

  def self.compare(key, actual, expected)
    want = expected.delete(key) { abort "unexpected sample #{key.inspect}" }
    return if actual == want

    i = (0...[want.size, actual.size].max).find { |j| actual[j] != want[j] }
    abort "#{key.inspect} at event #{i}, MRI #{actual[i].inspect}, Lean #{want[i].inspect}"
  end

  def self.observe(lines)
    lines.filter_map do |line|
      next if line.start_with?('I ', 'L ')

      line.sub(/\A(H (?:rescue|ensure)) \d+\z/, '\1')
    end
  end

  def self.compare_samples(trace, injection, expected)
    pairs = {}
    trace.lines(chomp: true).slice_before(/^A /).each do |header, *events|
      tag, side, mode, given = header.split
      abort header if tag != 'A'
      key = [Integer(side), mode, given == 'true', injection]
      compare(key, events, expected)
      values = observe(events)
      pairs[[mode, given]] = values if side == '0'
      abort "observable mismatch #{key.inspect}" if side == '1' && pairs.delete([mode, given]) != values
    end
    abort "unpaired samples #{pairs.keys}" unless pairs.empty?
  end

  # Compile both versions. These controls must pass the structural
  # comparison and fail only the stronger entry argument check.
  def self.entry(dir, src)
    files = [src, FrameFixtures.predicates(src)].each_with_index.map do |text, i|
      code = RubyVM::InstructionSequence.compile_prism(text, '<entry>', '<entry>', 1, specialized_instruction: false)
      path = File.join(dir, "#{i}.#{code.source_hash}")
      File.binwrite(path, code.to_binary)
      path
    end
    out, err, status = Open3.capture3(DRIVER, '--entry', '--calls', *files)
    abort err unless status.success?
    JSON.parse(out)
  end

  def self.arguments(dir)
    src = FrameFixtures::CALLS
    _, slots = entry(dir, src)
    abort 'wrong integer slots for drive' unless slots&.sort == [1, 3]

    [src.sub('drive(n, provided, depth - 1', 'drive(provided, n, depth - 1'),
     src.sub('depth - 1', 'provided'),
     src.sub('check(n, n > 0)', 'check(provided, n > 0)'),
     src.sub('check(n)', 'check(provided)')].each do |changed|
      abort 'missing argument control' if changed == src
      abort 'unknown argument counted as an integer' if entry(dir, changed)
    end
    puts 'recursive entry verified, four untyped argument controls rejected'
  end

  def self.messages(dir)
    files, rows = MessageFixtures.run(dir)
    out, err, status = Open3.capture3(DRIVER, '--messages', *files)
    abort err unless status.success?
    abort "message mismatch\n#{rows.inspect}\n#{out}" unless rows.size == 24 && rows == JSON.parse(out)

    puts '24 mixed exception messages match MRI including raw bytes, 8 allocation failures checked in Lean'
  end

  def self.factories(dir)
    files, rows, controls = FactoryFixtures.run(dir)
    out, err, status = Open3.capture3(DRIVER, '--factory', *files)
    abort err unless status.success?
    abort "exception trace mismatch\n#{rows.inspect}\n#{out}" unless rows.size == 16 && rows == JSON.parse(out)

    expected = [%w[lookup message initialize(1) DifferentProblem], %w[lookup message RuntimeError]]
    abort "unexpected class override #{controls.inspect}" unless controls == expected

    puts '16 exception traces match MRI, overriding .exception changes both the log and the exception'
  end

  def self.verify(ruby, dir, calls: false)
    expected = nil
    samples = FrameFixtures::CASES.size * (calls ? FrameFixtures::DEPTHS.size * 2 * INJECT.size : INJECT.size + 1)
    INJECT.each do |injection|
      files, trace = capture(ruby, dir, injection, calls)
      expected ||= predict(files, calls).tap { |rows| abort 'incomplete prediction' unless rows.size == 2 * samples }
      compare_samples(trace, injection, expected)
    end
    abort "missing samples #{expected.keys}" unless expected.empty?

    detail = calls ? 'recursive calls, parent PCs, locals' : 'handler entries'
    puts "#{2 * samples} executions match MRI on #{detail}, PCs, stacks, effects, polls and results"
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.mktmpdir do |dir|
    LiveFrames.factories(dir)
    LiveFrames.messages(dir)
    LiveFrames.arguments(dir)
    LiveFrames.verify(ARGV.fetch(0), dir)
    LiveFrames.verify(ARGV.fetch(0), dir, calls: true)
  end
end
