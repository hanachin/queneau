# frozen_string_literal: true

require 'tmpdir'
require_relative 'assumptions'
require_relative 'initial_offenses'

module CopAudit
  # Individual corrections to whole files, including files rejected by
  # an older IBF reader. Use one isolated config for every source tree.
  class FileSurvey
    RDOC = 'fa5b9f727ad4cc988195b458d6a35cf13f72b2db8fbb2b2cd37a4be0fd94d2c7'
    CONFIG = "AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n"
    FRAME_COPS = %w[Style/GuardClause Style/ParallelAssignment Style/RedundantReturn].freeze
    NAVIGATION = /&\.|\b(?:if|unless|and)\b|&&/

    def initialize(binary)
      @binary = File.expand_path(binary)
      @seen = Set.new
    end

    def rdoc(file)
      source = File.read(file, encoding: 'UTF-8')
      raise 'expected rdoc 8.1.0 lib/rdoc/parser/ruby.rb' unless Digest::SHA256.hexdigest(source) == RDOC

      inspect_files([]) { |inputs| inputs.each_source('ruby.rb', source) { |row| yield report(row) } }
    end

    def navigation(roots, &)
      names = RuboCop::Cop::Registry.global.names.grep(/Navigation/)
      raise 'no navigation cops' if names.empty?

      survey(roots, names, NAVIGATION, &)
    end

    def frames(roots, &)
      survey(roots, FRAME_COPS, nil, &)
    end

    private

    def survey(roots, names, pattern)
      paths = roots.map { |path| File.realpath(path) }.uniq
      inspect_files(names) do |inputs|
        paths.each { |root| candidates(root, inputs, pattern) { |row| yield report(row) } }
      end
    end

    def report(row)
      raise "duplicate #{row[:id]}" unless @seen.add?(row[:id])

      pair = SourceBenchmark::Pair.new(row[:path], *row.fetch(:versions), row[:safe])
      summary = row.except(:versions).merge(before: Digest::SHA256.hexdigest(pair.before),
                                            after: Digest::SHA256.hexdigest(pair.after))
      @audit.decision(@pool, pair) { |step| return summary.merge(step) }
      raise 'missing explanation'
    rescue Queneau::Error => e
      raise unless e.message == "#{row[:path]}: Lean checker rejected IBF: handler"

      summary.merge(status: 'unreadable', reason: 'handler')
    end

    def inspect_files(names)
      Dir.mktmpdir do |dir|
        Dir.chdir(dir) do
          File.write('.rubocop.yml', CONFIG)
          Queneau::VerificationPool.open(1, lean: @binary, explain: true) do |pool|
            @pool = pool
            @audit = Assumptions.new(pool, pool, lean: @binary)
            yield InitialOffenses.new(only: names)
          end
        end
      end
    end

    def candidates(root, inputs, pattern, &)
      prefix = File.dirname(root)
      Dir.glob('**/*.rb', base: root).each do |relative|
        source = File.read(File.join(root, relative), encoding: 'UTF-8')
        next unless source.valid_encoding? && (!pattern || source.match?(pattern))

        path = File.join(File.basename(prefix), File.basename(root), relative)
        inputs.each_source(path, source, &)
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  usage = 'Usage: ruby file_survey.rb FLOW_CHECK rdoc RDOC_PARSER | FLOW_CHECK (navigation|frames) ROOT...'
  abort usage unless ARGV.size >= 3
  $VERBOSE = nil
  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  audit = CopAudit::FileSurvey.new(ARGV.shift)
  write = ->(row) { puts JSON.generate(row) }
  case ARGV.shift
  when 'rdoc'
    abort usage unless ARGV.one?
    audit.rdoc(ARGV.first, &write)
  when 'navigation'
    audit.navigation(ARGV, &write)
  when 'frames'
    audit.frames(ARGV, &write)
  else
    abort usage
  end
end
