# frozen_string_literal: true

require 'open3'
require 'tmpdir'

def compare(mri, lean)
  return if mri == lean

  observed = mri.lines
  predicted = lean.lines
  index = [observed.size, predicted.size].max.times.find { |i| observed[i] != predicted[i] }
  first = [index - 3, 0].max
  abort "Trace mismatch on line #{index + 1}\nMRI\n#{observed[first, 6].join}Lean\n#{predicted[first, 6].join}"
end

Dir.mktmpdir do |dir|
  env = { 'QUENEAU_TEST_VM' => '1', 'QUENEAU_TEST_BRANCH_INTERRUPT' => nil,
          'QUENEAU_SNAPSHOT' => nil, 'RUBYOPT' => nil }
  script = File.join(__dir__, 'fixtures.rb')
  data, mri, result = Open3.capture3(env, ARGV.fetch(0), '--disable-gems', script, dir)
  abort mri unless result.success?

  values, *files = data.lines(chomp: true)
  driver = File.expand_path('../.lake/build/bin/vm-trace', __dir__)
  trace, errors, result = Open3.capture3(driver, values, *files)
  abort errors unless result.success?

  compare(mri, trace)
  counts = mri.each_line.map { |row| row[0] }.tally
  abort 'missing observations' unless counts['R'] == files.size * (values.split(',').size**2) && counts.key?('P')

  puts "#{files.size} methods, #{counts['R']} returns, #{counts['I']} instructions, #{counts['P']} interrupt checks"
end
