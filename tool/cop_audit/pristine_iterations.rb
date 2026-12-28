# frozen_string_literal: true

require 'digest/sha2'
require 'rubocop'

module CopAudit
  # Preloaded only in the RuboCop subprocess on the temporary distribution.
  # Its final JSON report deduplicates across iterations and omits the version
  # each offense applied to. Capture counts before that deduplication.
  module PristineIterations
    private

    def inspect_iteration(source)
      team, offenses, changed = super
      text = source.raw_source
      row = { path: source.path.delete_prefix("#{Dir.pwd}/"), before: Digest::SHA256.hexdigest(text),
              after: Digest::SHA256.hexdigest(changed ? team.updated_source : text),
              corrected: offenses.count(&:corrected?) }
      File.open('iterations.jsonl', 'a') { |out| out.puts JSON.generate(row) }
      [team, offenses, changed]
    end
  end
end

RuboCop::Runner.prepend(CopAudit::PristineIterations)
