# frozen_string_literal: true

require_relative 'counterexamples'

module CopAudit
  # Run only the small, reviewed fixtures under test/fixtures. We keep
  # controls with equal observations alongside the observed differences.
  class ExtensionCounterexamples < Counterexamples
    CASES = 'extensions'
    EXPECTED = 'extension_observations'
    CONFIG = <<~YAML
      plugins:
        - rubocop-rspec
        - rubocop-rails
      AllCops:
        TargetRubyVersion: 4.1
        TargetRailsVersion: 8.1
        NewCops: enable
    YAML

    private

    def check_corrections
      correct('-a')
      correct('-A')
    end

    def observations
      data = observe_pair
      raise "unexpected #{@row[:id]} observations: #{data}" unless data == @row.fetch(:observations)

      data
    end

    def observe_pair
      Dir.mkdir('sample')
      File.write('sample/entry.txt', '')
      [@source, @corrected].map do |text|
        File.write(@file, text)
        @cop.start_with?('RSpec/') ? examples : output
      end
    end

    def output
      out, err, status = Open3.capture3({ 'RUBYOPT' => nil }, RbConfig.ruby, @file)
      raise "#{@row[:id]}: #{err}" unless status.success?

      { output: out.lines(chomp: true) }
    end

    def examples
      rspec = Gem.bin_path('rspec-core', 'rspec')
      args = [RbConfig.ruby, rspec, '--format', 'json', '--out', 'examples.json', '--order', 'defined', @file]
      _, err, status = Open3.capture3({ 'RUBYOPT' => nil, 'SPEC_OPTS' => nil }, *args)
      report = JSON.parse(File.read('examples.json'))
      items = report.fetch('examples')
      failed = items.count { |item| item.fetch('status') == 'failed' }
      unless items.any? && report.fetch('summary').fetch('errors_outside_of_examples_count').zero? &&
             status.exitstatus == (failed.zero? ? 0 : 1)
        raise "RSpec failed for #{@row[:id]}: #{err}"
      end

      { examples: items.map { |item| [item.fetch('status'), item.dig('exception', 'class')].compact } }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  observe = ARGV.delete('--observe')
  check = ARGV.delete('--check-explanations')
  abort 'usage: extension_counterexamples.rb [--observe] [--check-explanations] FLOW_CHECK' unless ARGV.size == 1

  $stdout.sync = true
  CopAudit::ExtensionCounterexamples.each(binary: File.expand_path(ARGV.first), observe: observe,
                                          check_explanations: check) do |record|
    puts JSON.generate(record)
  end
end
