# frozen_string_literal: true

require 'json'

module CopAudit
  # Predict a reference explanation for the same edits under a different
  # scope for number:%. Keep all other evidence, even when the new policy
  # lacks it (the caller then expects verification to fail).
  class NumberReference
    NUMERIC = 'numeric-predicates'
    BROAD = [NUMERIC, 'number:%'].freeze

    def initialize(enabled)
      @enabled = enabled
    end

    def translate(row)
      row.to_h do |path, steps|
        local = ["file-number:#{path}:%"]
        mapped = if @enabled.include?(BROAD.last)
                   steps.map { |step| rewrite(step, local, BROAD) }
                 elsif @enabled.include?(local.first)
                   steps.map { |step| rewrite(step, BROAD, local) }
                 else
                   steps
                 end
        [path, mapped]
      end
    end

    private

    def rewrite(step, from, to)
      proof = step['proof']
      return step unless proof&.dig('assume')&.include?(from.last)

      contracts = validate(proof, from)
      sites = proof.fetch('sites').map { |site| replace_site(site, from, to) }
      needed = names(sites)
      terms = (@enabled & needed) | needed
      labels = terms.map { |term| contracts.fetch(term) { contract(term) } }
      step.merge('proof' => proof.merge('sites' => sites, 'assume' => terms, 'contracts' => labels))
    end

    def replace_site(site, from, to)
      return site unless site.fetch('requires').include?(from.last)
      raise 'unexpected remainder evidence' unless site['subject'] == '%' && site['requires'] == from

      site.merge('requires' => to)
    end

    def validate(proof, from)
      terms = proof.fetch('assume')
      laws = proof.fetch('contracts')
      raise 'inconsistent sites' unless names(proof.fetch('sites')).sort == terms.sort
      raise 'inconsistent contracts' unless laws.map { |law| law.fetch('name') } == terms

      contracts = laws.to_h { |law| [law.fetch('name'), law] }
      from.each do |term|
        raise 'unexpected remainder contract' unless contracts.fetch(term) == contract(term)
      end
      contracts
    end

    def names(sites)
      sites.flat_map { |site| site.fetch('requires') }.uniq
    end

    def contract(term)
      { 'name' => term, 'origin' => term == NUMERIC ? 'builtin' : 'user' }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'usage: ruby number_reference.rb POLICY EXPLANATIONS' unless ARGV.size == 2
  reference = CopAudit::NumberReference.new(File.readlines(ARGV.first, chomp: true))
  File.foreach(ARGV.last) { |line| puts JSON.generate(reference.translate(JSON.parse(line))) }
end
