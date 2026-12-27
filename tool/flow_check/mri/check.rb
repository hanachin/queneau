# frozen_string_literal: true

require 'tmpdir'

# The C and Lean projections share a line format, not a parser or encoder.
def compare(stem, path, counts)
  File.open("#{stem}.lean", 'rb') do |actual|
    File.foreach("#{stem}.mri").with_index(1) do |expected, row|
      line = actual.gets
      abort "#{path}, row #{row}\nMRI  #{expected[0, 240]}\nLean #{line.to_s[0, 240]}" unless expected == line
      counts[expected[0]] += 1
      counts[:edges] += expected.split(' ', 6)[4].to_i if expected.start_with?('G ')
    end
    abort "#{path}: trailing Lean data" unless actual.eof?
  end
end

ruby = ARGV.fetch(0)
encodings = Dir[File.join(File.dirname(ruby), '.ext/*/enc/euc_jp.so')].map { |file| "-I#{File.dirname(file, 2)}" }
command = [ruby, '--disable-gems', *encodings, File.join(__dir__, 'snapshot.rb')]
view = File.expand_path('../.lake/build/bin/ibf-view', __dir__)
paths = ARGV.drop(1)
if paths == ['--corpus']
  dir = File.dirname(ruby)
  lib = Gem::Specification.find_by_name('rubocop').gem_dir
  paths = Dir["#{dir}/{lib,test}/**/*.rb", "#{lib}/lib/**/*.rb"].sort
  paths.select! { |path| File.read(path, encoding: 'UTF-8').valid_encoding? }
elsif paths.empty?
  paths = Dir[File.join(__dir__, 'samples/*.rb.txt')]
end
abort 'no inputs' if paths.empty?
counts = Hash.new(0)
paths.each_slice(40) do |batch|
  Dir.mktmpdir do |dir|
    system({ 'QUENEAU_SNAPSHOT' => nil, 'RUBYOPT' => nil }, *command, dir, *batch, exception: true)
    stems = batch.each_index.map { |i| Dir[File.join(dir, "#{i}.*.mri")].fetch(0).delete_suffix('.mri') }
    system(view, *stems, exception: true)
    stems.zip(batch) { |stem, path| compare(stem, path, counts) }
  end
end
abort 'incomplete snapshot' unless counts['S'] == paths.length && counts.values_at('I', 'B', 'T').all?(&:positive?)

puts "#{counts['S']} inputs, #{counts['B']} bodies, #{counts['I']} instructions, #{counts['T']} objects"
puts "#{counts['F']} flow graphs, #{counts['G']} graph nodes, #{counts[:edges]} ordered edges"
