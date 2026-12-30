# frozen_string_literal: true

require_relative 'guarded_numbers'
require_relative 'offset_runs'

# Keep the tested images and Lean modules in a private test directory.
module MatchOffsets
  def self.images(ruby, root, dir)
    hash = Digest::SHA256.hexdigest(OffsetFixtures.original(root))
    abort 'unexpected shellwords.rb' unless hash == OffsetFixtures::SOURCE

    builder = File.join(__dir__, 'offset_fixtures.rb')
    out, err, status = Open3.capture3(ruby, '--disable-gems', builder, root, dir)
    abort "#{err}#{out}" unless status.success? && err.empty?

    out.lines(chomp: true)
  end

  def self.observe(ruby, root, dir, paths)
    abort 'missing shellwords' unless paths.first == 'shell'

    runner = File.join(__dir__, 'offset_runs.rb')
    paths[1, 2].each_with_index do |image, side|
      out, err, status = Open3.capture3(ruby, '--disable-gems', runner, root, image, side.to_s)
      abort "#{err}#{out}" unless status.success? && err.empty?

      File.write(File.join(dir, "rows-#{side}"), out)
    end
  end

  def self.check(ruby, dir)
    root = File.dirname(File.realpath(ruby))
    paths = images(ruby, root, dir)
    observe(ruby, root, dir, paths)
    %w[GuardedSlots GuardedReturns GuardedNumbers Collected IndexedNumbers MatchOffsets MatchDispatch].each do |unit|
      GuardedNumbers.check_module(dir, unit)
    end
    out = GuardedNumbers.lean(dir, '--run', 'experiments/OffsetTests.lean', dir, *paths)
    abort out unless out.lines.last == "checked indexed numbers and match offsets\n"

    puts "#{paths.size / 3} indexed pairs, #{OffsetRuns::INPUTS.size * OffsetRuns::MODES.size * 2} Shellwords calls"
  end
end

Dir.mktmpdir('match-offsets-') { |dir| MatchOffsets.check(ARGV.fetch(0), dir) } if $PROGRAM_NAME == __FILE__
