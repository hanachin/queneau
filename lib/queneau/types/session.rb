# frozen_string_literal: true

require_relative 'resolution'
require_relative 'workspace'

module Queneau
  module Types
    # Queries are serialized on the Ractor that owns the Lean process.
    # A missing report can only lose this optional route to a match.
    class Session
      attr_reader :workspace, :analysis

      def initialize(checker, options, analysis: Analysis.new)
        @checker = checker
        @options = options
        @analysis = analysis
        @workspace = Workspace.new
      end

      def stats
        { type_processes: analysis.runner.starts, type_cache_hits: analysis.hits }
      end

      def compare(packet, path, before, after, rejection)
        inputs = Lean::Inputs.identify(path, before, after)
        question = @checker.conditions(packet, inputs)
        unless question['status'] == 'pending'
          return rejection if rejection.evidence.is_a?(Lean::Pending)

          return rejection.with(evidence: { status: 'unsupported' })
        end

        sites = question.fetch('conditions')
        versions = workspace.versions(path, before, after)
        contexts = versions.map { |project| analysis.context(project, @options) }
        resolutions = sites.map { |q| Resolution.new(q, versions, Project.relative(path)) }
        authorize(question, resolutions, contexts, rejection)
      rescue Unavailable => e
        rejection.with(evidence: { status: 'pending', reason: e.message, conditions: sites,
                                   internal: question['internal'] }.compact)
      end

      private

      def authorize(question, resolutions, contexts, rejection)
        ticket = question.fetch('ticket')
        policy = { grants: @options.grants, before: contexts.first, after: contexts.last,
                   targets: resolutions.map(&:target) }
        raise Error, 'Lean rejected the type policy' unless @checker.bind_evidence(ticket, **policy)

        resolutions.each { |r| r.resolve(analysis, @options, contexts) }
        details = { contexts: contexts, conditions: resolutions.map(&:detail), internal: question['internal'] }.compact
        claims = resolutions.map(&:claim)
        if claims.all? && @checker.accept_evidence?(ticket, claims, internal: question.fetch('internal', []))
          Verifier::Result.new(nil, 'prism_scoped', details.merge(status: 'conditional'))
        else
          rejection.with(evidence: details.merge(status: 'pending'))
        end
      end
    end
  end
end
