# frozen_string_literal: true

require 'fileutils'
require_relative 'guarded_numbers'

# Compile each side in two files with identical basenames. Use the same
# physical IBF for the instrumented VM comparison and permuted queries.
module FileNumberProbe
  SNAPSHOT = File.expand_path('snapshot.rb', __dir__)
  VIEW = File.expand_path('../.lake/build/bin/ibf-view', __dir__)
  PATHS = %w[lib/a.rb other/a.rb].freeze
  SIMPLE = 'def f(n); n < 0; end'
  STORED = 'def g(xs); m = xs.length; m == 0; end'
  MIXED = "#{SIMPLE}\n#{STORED}".freeze
  DIVISOR = 'def f(x); x % 2 == 0; end'
  SIZE = 'def g(xs); xs.size == 0; end'
  INPUTS = {
    'local' => SIMPLE,
    'outer' => 'def f(n); work { n < 0 }; end',
    'ivar' => 'def f; @n < 0; end',
    'result' => 'def f(x); x.n < 0; end',
    'remainder' => DIVISOR,
    'reversed' => 'def f(n); 0 > n; end',
    'ordered' => 'def f(x); 0 > x.n; end',
    'rescue' => 'def f(n); n < 0; rescue; nil; end',
    'stored' => MIXED,
    'moves' => "def move(x,y)\n  a, b = x, y\n  [a, b]\nend\n#{MIXED}",
    'tail' => "def split(a,b); return a, b; end\n#{MIXED}",
    'polls' => "def safe(k); k.run if k; end\n#{MIXED}",
    'size' => SIZE,
    'ordered-size' => 'def g(xs); 0 > xs.size; end',
    'separate' => "#{DIVISOR}\n#{SIZE}",
    'assignment' => "#{DIVISOR}\n#{STORED.sub('length', 'size')}"
  }.freeze

  def self.correct(source)
    source.sub('x % 2 == 0', '(x % 2).zero?').sub('0 > x.n', 'x.n.negative?')
          .sub('0 > n', 'n.negative?').sub('n < 0', 'n.negative?').sub('m == 0', 'm.zero?')
          .sub('xs.size == 0', 'xs.size.zero?').sub('0 > xs.size', 'xs.size.negative?')
          .sub('a, b = x, y', "a = x\n  b = y").sub('return a, b', '[a, b]').sub('k.run if k', 'k&.run')
  end

  def self.dump(ruby, dir, text)
    Dir.mkdir(dir)
    PATHS.each do |path|
      file = File.join(dir, path)
      FileUtils.mkdir_p(File.dirname(file))
      File.write(file, text)
    end
    env = { 'QUENEAU_SNAPSHOT_GENERIC' => '1', 'RUBYOPT' => nil, 'RUBYLIB' => nil, 'BUNDLER_SETUP' => nil }
    system(env, ruby, '--disable-gems', SNAPSHOT, dir, *PATHS, chdir: dir, exception: true)
    PATHS.each_index.map do |i|
      files = Dir["#{dir}/#{i}.*.mri"]
      raise dir unless files.one?

      files.first.delete_suffix('.mri')
    end
  end

  def self.run(ruby, dir)
    cases = INPUTS.map do |name, before|
      after = correct(before)
      raise name if before == after

      [name, *dump(ruby, File.join(dir, "#{name}-old"), before), *dump(ruby, File.join(dir, "#{name}-new"), after)]
    end
    compare(cases.flat_map { |_, *paths| paths })
    GuardedNumbers.check_module(dir, 'FileNumberAudit')
    GuardedNumbers.check_module(dir, 'FileNumberReport')
    out = GuardedNumbers.lean(dir, '--run', 'experiments/FileNumberTests.lean', *cases.flatten)
    abort out unless out.lines.last == "verified #{INPUTS.size} scoped numeric examples\n"

    puts out
  end

  def self.compare(images)
    system(VIEW, *images, exception: true)
    images.each do |stem|
      mri = "#{stem}.mri"
      raise stem unless File.size?(mri) && FileUtils.compare_file(mri, "#{stem}.lean")
    end
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.mktmpdir('queneau-file-number-') { |dir| FileNumberProbe.run(File.realpath(ARGV.fetch(0)), dir) }
end
