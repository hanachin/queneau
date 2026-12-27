# frozen_string_literal: true

require_relative '../../../lib/queneau'

# Run from a copy of the project with its own .rubocop.yml. No writes.
module Navigation
  COPS = %w[Lint/RedundantSafeNavigation Lint/SafeNavigationChain
            Lint/SafeNavigationConsistency Style/SafeNavigation].freeze

  def self.report(paths)
    inspector = Queneau::Inspector.new(COPS)
    files = inspector.targets(paths: paths)
    warn "files=#{files.size}"
    files.each do |path|
      source = File.read(path)
      Queneau::Verifier.parse(source, path)
      inspector.discover(path, source).each do |cop|
        fixes = inspector.propose(path, source, cop)
        fixes.pending.times do |i|
          puts JSON.generate(path: path, cop: cop, safe: !fixes.unsafe,
                             versions: [source, fixes.rewrite.call(i)])
        end
      end
    rescue Queneau::Unsupported => e
      warn "#{path} #{e.message}"
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby navigation.rb PATH [...]' if ARGV.empty?
  Navigation.report(ARGV)
end
