# frozen_string_literal: true

require_relative '../../lib/queneau'

module CopAudit
  # Each correction is based on the same post -a revision. A successful
  # comparison here need not imply that a chain of corrections succeeds.
  class InitialOffenses
    def initialize(only: [])
      @inspector = Queneau::Inspector.new(only)
    end

    def each(&)
      return enum_for(__method__) unless block_given?

      @inspector.targets.each { |path| each_source(path, File.read(path), &) }
    end

    def each_source(path, source, &)
      return unless supported?(path, source)

      @inspector.discover(path, source).each do |cop|
        corrections(path, source, cop, &)
      end
    end

    private

    def supported?(path, source)
      Queneau::Verifier.parse(source, path)
      true
    rescue Queneau::Unsupported => e
      warn "skipped #{path}: #{e.message}"
      false
    end

    def corrections(path, source, cop)
      _, fixes = @inspector.send(:investigate, path, source, [cop])
      fixes.each_with_index do |fix, index|
        raise "unexpected cop in #{path}" unless fix.cop_name == cop

        yield({ id: [path, cop, index].join(':'), path: path, cop: cop, line: 'all_mode',
                location: [fix.line, fix.column + 1], safe: fix.correction_safe,
                versions: [source, fix.corrector.rewrite] })
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby initial_offenses.rb' unless ARGV.empty?

  CopAudit::InitialOffenses.new.each { |row| puts JSON.generate(row) }
end
