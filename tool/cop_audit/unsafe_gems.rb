# frozen_string_literal: true

require_relative 'pristine'

module CopAudit
  # Freeze the split before inspecting any corrections. File paths are
  # relative to the same layout used for the three-cop distribution test.
  class UnsafeGems
    GEMS = File.readlines(File.join(__dir__, 'frame-gems.txt'), chomp: true).freeze
    GROUPS = %w[discovery validation].freeze

    def initialize(group, roots)
      raise 'unknown group' unless GROUPS.include?(group)

      paths = File.readlines(roots, chomp: true)
      raise 'expected the frame_gems.rb inventory' unless paths.map { |path| name(path) } == GEMS

      @roots = paths.each_with_index.filter_map do |root, index|
        File.realpath(root) if (index % 3 == 1) == (group == 'validation')
      end
      @seen = Set.new
      @pairs = Set.new
    end

    def run(&)
      Dir.mktmpdir do |dir|
        Dir.chdir(dir) do
          File.write('.rubocop.yml', Pristine::CONFIG)
          @inputs = InitialOffenses.new
          @roots.each { |root| survey(root, &) }
        end
      end
    end

    private

    def name(root)
      raise "expected a lib directory: #{root}" unless File.basename(root) == 'lib'

      File.basename(File.dirname(root))
    end

    def survey(root, &)
      start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      files = Dir.glob('**/*.rb', base: root)
      raise "no files: #{root}" if files.empty?

      @excluded = []
      @counts = Hash.new(0)
      files.each do |file|
        path = File.join(name(root), 'lib', file)
        scan(path, File.read(File.join(root, file), encoding: 'UTF-8'), &)
      end
      seconds = Process.clock_gettime(Process::CLOCK_MONOTONIC) - start
      report = { gem: name(root), files: files.size, excluded: @excluded, counts: @counts, seconds: seconds }
      $stderr.write(JSON.generate(report), "\n")
    end

    def scan(path, source)
      return unless supported?(path, source)

      @inputs.each_source(path, source) do |row|
        raise 'missing safety flag' unless [true, false].include?(row[:safe])
        next if row[:safe]
        raise 'duplicate correction ID' unless @seen.add?(row.fetch(:id))
        raise 'wrong versions' unless row[:versions].first == source && row[:versions].last != source

        hashes = row.fetch(:versions).map { |text| Digest::SHA256.hexdigest(text) }
        @counts[:repeated] += 1 unless @pairs.add?(hashes)
        @counts[:unsafe] += 1
        yield row
      end
    end

    def supported?(path, text)
      Queneau::Verifier.parse(text, path)
      true
    rescue Queneau::Unsupported => e
      @excluded << [path, e.message]
      false
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby unsafe_gems.rb discovery|validation ROOTS' unless ARGV.size == 2
  $VERBOSE = nil
  raise 'expected RuboCop 1.93.0' unless RuboCop::Version::STRING == '1.93.0'

  CopAudit::UnsafeGems.new(*ARGV).run { |row| puts JSON.generate(row) }
end
