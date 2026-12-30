# frozen_string_literal: true

require_relative 'guarded_numbers'
require_relative 'guarded_call_fixtures'
require_relative 'guarded_files'

# Only the two-call program runs under instruction tracing. The real
# FileUtils methods run separately, with TracePoint at entry and both reads.
module GuardedCalls
  FIXTURE = File.join(__dir__, 'guarded_call_fixtures.rb')
  FILES = File.join(__dir__, 'guarded_files.rb')
  POINTS = %w[none branch method-leave method-pop].freeze

  def self.images(ruby, dir, lib)
    data, err, status = Open3.capture3(ruby, '--disable-gems', FIXTURE, dir, lib)
    abort err unless status.success? && err.empty?

    data.lines(chomp: true)
  end

  def self.traces(ruby, dir, images)
    POINTS.each do |point|
      env = BranchSamples.environment(point == 'branch' ? 1 : 0, jumps: true)
      env['QUENEAU_TEST_CALLS'] = '1'
      env['QUENEAU_TEST_UNWIND'] = point
      env['QUENEAU_TEST_BRANCH_WRITE'] = nil
      _, trace, status = Open3.capture3(env, ruby, '--disable-gems', FIXTURE, '--run', *images)
      abort trace unless status.success?

      File.write(File.join(dir, "#{point}.out"), trace)
    end
    POINTS.size * GuardedCallFixtures::DISPATCH.size * 2
  end

  def self.files(ruby, dir, lib, images)
    folder = File.join(dir, 'lib')
    Dir.mkdir(folder)
    File.binwrite(File.join(dir, GuardedFiles::SAMPLE), "0123456789abcdef\n")
    GuardedNumberFixtures.pairs(lib).fetch('fileutils').each_with_index do |source, side|
      File.binwrite(File.join(folder, 'fileutils.rb'), source)
      out, err, status = Open3.capture3(ruby, '--disable-gems', FILES, 'lib/fileutils.rb',
                                        images.fetch(side), side.to_s, chdir: dir)
      abort err unless status.success? && err.empty?

      File.write(File.join(dir, "reads-#{side}"), out)
    end
    GuardedFiles::CASES.size * 2 * 2
  end

  def self.check(ruby, dir)
    lib = GuardedNumbers.library(ruby)
    paths = images(ruby, dir, lib)
    pairs = paths.each_slice(3).to_h { |name, a, b| [name, [a, b]] }
    executions = traces(ruby, dir, pairs.fetch('twoCalls'))
    actual = files(File.realpath(ruby), dir, lib, pairs.fetch('fileutils'))
    modules = %w[GuardedSlots GuardedReturns GuardedNumbers GuardedArguments GuardedCalls GuardedStack GuardedCallVM]
    modules.each { |unit| GuardedNumbers.check_module(dir, unit) }
    out = GuardedNumbers.lean(dir, '--run', 'experiments/GuardedCallTests.lean', dir, *paths)
    abort out unless out.lines.last == "checked guarded call stack and MRI traces\n"

    puts "#{pairs.size} caller pairs, #{executions} stack traces, #{actual} FileUtils calls"
  end
end

Dir.mktmpdir('guarded-calls-') { |dir| GuardedCalls.check(ARGV.fetch(0), dir) } if $PROGRAM_NAME == __FILE__
