# frozen_string_literal: true

# Run from a trusted RuboCop checkout, under its own RSpec dependencies.
# Use the expanded strings from the helpers, including shared examples,
# substitutions, file encodings, chomp and successive correction passes.
require 'json'
require 'rspec/core'
require 'rubocop'

# Standalone RSpec adapter. It runs outside the Queneau bundle.
module CopAudit
  # Capture the real source seen by RuboCop, before each investigation.
  module Capture
    def expect_correction(correction, **options)
      @audit_steps = options[:source] ? [] : [@processed_source.raw_source]
      result = super
      remember_correction(@audit_steps, correction)
      result
    ensure
      @audit_steps = nil
    end

    def _investigate(cop, processed_source)
      @audit_steps&.push(processed_source.raw_source)
      super
    end

    def autocorrect_source(source, ...)
      super.tap { |output| remember_correction([source], output) unless output == source }
    end

    private

    def remember_correction(steps, correction)
      steps << correction unless steps.last == correction
      example = RSpec.current_example
      rows = example.metadata[:queneau_corrections] ||= []
      rows << { id: example.id, line: example.metadata[:line_number], number: rows.size + 1,
                cop: cop.cop_name, safe: cop.safe_autocorrect?, engine: parser_engine,
                target: ruby_version, versions: steps }
    end
  end

  # An example can fail after a successful assertion. Publish only on success.
  class Writer
    def initialize(io)
      @io = io
    end

    def example_passed(notification)
      notification.example.metadata.delete(:queneau_corrections)&.each do |row|
        # A few fixtures intentionally contain non-UTF-8 bytes.
        if row[:versions].any? { |text| !text.dup.force_encoding('UTF-8').valid_encoding? }
          row[:versions_b64] = row.delete(:versions).map { |text| [text].pack('m0') }
        else
          row[:versions] = row[:versions].map { |text| text.dup.force_encoding('UTF-8') }
        end
        @io.puts JSON.generate(row)
      end
    end
  end

  def self.extract(output, paths)
    # Discover shipped departments before spec_helper loads development-only cops.
    if paths.empty?
      paths = RuboCop::Cop::Registry.global.departments.map { |d| "spec/rubocop/cop/#{d.to_s.downcase}" }.sort
    end
    # Some helpers call srand(config.seed) before the runner parses --seed.
    # Keep fixture generation separate from the fixed example order.
    RSpec.configuration.seed = Integer(ENV['QUENEAU_SPEC_SEED']) if ENV.key?('QUENEAU_SPEC_SEED')
    require 'spec_helper'
    File.open(output, 'wx') do |io|
      RSpec.configure do |config|
        config.prepend Capture
        config.reporter.register_listener(Writer.new(io), :example_passed)
      end
      RSpec::Core::Runner.run(['--seed', '12345', *paths])
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby -Ilib -Ispec extract.rb NEW.jsonl [spec paths...]' if ARGV.empty?
  exit CopAudit.extract(ARGV.shift, ARGV)
end
