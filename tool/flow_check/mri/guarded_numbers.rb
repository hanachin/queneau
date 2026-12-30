# frozen_string_literal: true

require 'digest/sha2'
require 'open3'
require 'tmpdir'
require_relative 'branch_samples'
require_relative 'guarded_access'
require_relative 'guarded_time'

# Check the same images under Lean and a series of interruptions on MRI.
module GuardedNumbers
  # Independent expected trace for each side, including values at the
  # branch poll and the final load. One returning handler violates privacy.
  class Execution
    VALUES = { 'zero' => '0', 'neg' => '-1', 'other' => 'object', 'late' => '0', 'nil' => 'n', 'false' => 'f' }.freeze

    def initialize(point, kind, side, mode)
      @point = point
      @keyed = kind == 'keyed'
      @after = side == '1'
      @mode = mode
      @rows = ["S #{kind} #{side} #{mode}"]
      @calls = []
    end

    def send_at(offset)
      @rows << "I #{offset} getlocal_WC_0"
      if @keyed
        @calls << (@calls.empty? ? 'seconds' : 'zone')
        @rows.push("I #{offset + 2} putobject object", "I #{offset + 4} send object object")
        offset + 7
      else
        @calls << 'blksize'
        @rows << "I #{offset + 2} send object"
        offset + 5
      end
    end

    def unwind(result)
      @rows.push('P', 'K method-pop')
      return result unless @point == 'method-pop'

      # The new Interrupt itself unwinds this frame again.
      @rows.push('P', 'K method-pop')
      'Interrupt'
    end

    def finish(offset, result)
      value = { 'true' => 't', 'false' => 'f', 'nil' => 'n' }.fetch(result)
      @rows.push("I #{offset} leave #{value}", 'P', 'K method-leave')
      @point == 'method-leave' ? unwind('Interrupt') : result
    end

    def predicate(offset, value)
      if @after
        @rows << "I #{offset} send #{value}"
        return unwind(@keyed ? 'missing-negative?' : 'missing-zero?') if %w[n object].include?(value)
      else
        @rows.push("I #{offset} putobject_INT2FIX_0_ #{value}", "I #{offset + 1} send 0 #{value}")
        return unwind('missing-<') if @keyed && %w[n object].include?(value)
      end
      finish(offset + (@after ? 3 : 4), (value == (@keyed ? '-1' : '0')).to_s)
    end

    def reloaded(value)
      return 'n' if @point == 'x'
      return value unless @point == 'swap'

      @mode == 'zero' ? '-1' : '0'
    end

    def simulate
      offset = send_at(0)
      return unwind('IOError') if @mode == 'early'

      value = VALUES.fetch(@mode)
      @rows.push("I #{offset} setlocal_WC_0 #{value}", "I #{offset + 2} getlocal_WC_0",
                 "I #{offset + 4} branchif #{value}")
      if %w[n f].include?(value)
        @rows << "I #{offset + 6} putnil"
        return finish(offset + 7, 'nil')
      end
      @rows.push("Q #{value}", 'B')
      return unwind('Interrupt') if @point == 'branch'

      continue_after_test(offset + 8, value)
    end

    def continue_after_test(offset, value)
      @rows << "W #{@point == 'swap' ? 'y' : @point}" if %w[x y swap].include?(@point)
      offset = send_at(offset)
      return unwind('IOError') if @mode == 'late'

      @rows.push("I #{offset} pop object", "I #{offset + 1} getlocal_WC_0")
      predicate(offset + 3, reloaded(value))
    end

    def trace
      result = simulate
      @rows << "R #{result} #{@calls.join(',')}"
    end
  end

  FIXTURE = File.join(__dir__, 'guarded_number_fixtures.rb')
  INPUTS = {
    'fileutils.rb' => 'af5e252133782dbaeec40ab32abc90c62fdae821f1728adbd353baa4fbc9428b',
    'time.rb' => GuardedNumberFixtures::TIME
  }.freeze
  POINTS = %w[normal branch method-leave method-pop x y swap].freeze
  TRACES = %w[second keyed].product(%w[0 1], %w[zero neg nil false early late other]).freeze

  def self.collect(ruby, folder, point, *lib)
    count = %w[branch x y swap].include?(point) ? 1 : 0
    env = BranchSamples.environment(count, jumps: true)
    env['QUENEAU_TEST_UNWIND'] = point
    env['QUENEAU_TEST_BRANCH_WRITE'] = { 'x' => 'x', 'y' => 'y', 'swap' => 'y' }[point]
    data, trace, status = Open3.capture3(env, ruby, '--disable-gems', FIXTURE, folder, *lib)
    abort trace unless status.success?

    rows = trace.lines(chomp: true)
    expected = TRACES.flat_map { |args| Execution.new(point, *args).trace }
    abort "unexpected #{point} execution\n#{trace}" unless rows == expected

    data.lines(chomp: true)
  end

  def self.images(list)
    list.each_slice(3).to_h do |name, left, right|
      [name, [left, right].map { |path| [File.basename(path), Digest::SHA256.file(path).hexdigest] }]
    end
  end

  # Build the experiment in the test directory. It is independent of
  # the installed checker and does not write to the project's Lake cache.
  def self.lean(dir, *)
    env = { 'LEAN_PATH' => [dir, ENV.fetch('LEAN_PATH', nil)].compact.join(File::PATH_SEPARATOR) }
    out, err, status = Open3.capture3(env, 'lake', 'env', 'lean', '-R', 'experiments',
                                      *, chdir: File.expand_path('..', __dir__))
    abort "#{err}#{out}" unless status.success? && !out.include?('sorryAx') && !err.include?('sorryAx')

    out
  end

  def self.check_module(dir, unit)
    src = "experiments/#{unit}.lean"
    count = File.foreach(File.expand_path("../#{src}", __dir__)).count { |line| line.start_with?('#print axioms ') }
    out = lean(dir, '-o', File.join(dir, "#{unit}.olean"), src)
    deps = out.scan(/depends on axioms:\s*\[([^\]]*)\]/)
    independent = out.scan('does not depend on any axioms').size
    abort "missing axiom report for #{unit}\n#{out}" unless count.positive? && deps.size + independent == count

    names = deps.flatten.flat_map { |list| list.split(',').map(&:strip) }
    unexpected = names - %w[propext Classical.choice Quot.sound]
    abort "unexpected axioms for #{unit}: #{unexpected.join(', ')}" unless unexpected.empty?
  end

  def self.clock(lib, paths, dir)
    _, left, right = paths.each_slice(3).find { |row| row.first == 'time' }
    env = { 'RUBYOPT' => nil, 'RUBYLIB' => nil, 'BUNDLER_SETUP' => nil }
    script = File.join(__dir__, 'guarded_time.rb')
    [left, right].each_with_index do |image, side|
      out, err, status = Open3.capture3(env, RbConfig.ruby, script, lib, image, side.to_s)
      abort "#{err}#{out}" unless status.success? && err.empty? && out.lines.size == GuardedTime::INPUTS.size

      File.write(File.join(dir, "clock-#{side}"), out)
    end
    2 * GuardedTime::INPUTS.size
  end

  def self.check_lean(dir, paths)
    %w[GuardedSlots GuardedReturns GuardedNumbers GuardedAccess GuardedArguments].each do |unit|
      check_module(dir, unit)
    end
    out = lean(dir, '--run', 'experiments/GuardedNumberTests.lean', dir, *paths)
    abort out unless out.lines.last == "checked guarded number origins and receiver paths\n"
  end

  def self.library(ruby)
    lib = File.join(File.dirname(File.realpath(ruby)), 'lib')
    INPUTS.each do |name, digest|
      abort "unexpected #{name}" unless Digest::SHA256.file(File.join(lib, name)).hexdigest == digest
    end
    lib
  end

  def self.check(ruby, dir)
    lib = library(ruby)
    paths = collect(ruby, dir, POINTS.first, lib)
    times = clock(lib, paths, dir)
    originals = images(paths).slice('second', 'keyed')
    POINTS.drop(1).each do |point|
      folder = File.join(dir, point)
      Dir.mkdir(folder)
      abort "changed images for #{point}" unless images(collect(ruby, folder, point)) == originals
    end
    check_lean(dir, paths)
    reads = GuardedAccess::Check.run(ruby, paths)
    puts "#{paths.size / 3} guarded number pairs, #{POINTS.size * TRACES.size} predicate, " \
         "#{reads} receiver runs, #{times} Time calls"
  end
end

Dir.mktmpdir('guarded-numbers-') { |dir| GuardedNumbers.check(ARGV.fetch(0), dir) } if $PROGRAM_NAME == __FILE__
