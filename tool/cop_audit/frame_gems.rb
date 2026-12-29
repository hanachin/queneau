# frozen_string_literal: true

# Run with RubyGems outside Bundler to include installed extension gems.
# No file in the survey is required or evaluated.
require 'fileutils'

abort 'Usage: ruby frame_gems.rb [NEW_DIRECTORY]' if ARGV.size > 1
target = ARGV.first
Dir.mkdir(target) if target
File.foreach(File.join(__dir__, 'frame-gems.txt'), chomp: true) do |name|
  lib = Gem.path.map { |dir| File.join(dir, 'gems', name, 'lib') }.find { |dir| File.directory?(dir) }
  abort "Missing #{name} in Gem.path" unless lib
  puts lib
  next unless target

  Dir.glob('**/*.rb', base: lib).each do |relative|
    file = File.join(target, name, 'lib', relative)
    FileUtils.mkdir_p(File.dirname(file))
    FileUtils.cp(File.join(lib, relative), file)
  end
end
