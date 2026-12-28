# frozen_string_literal: true

require_relative 'analysis'

module Queneau
  module Types
    # Check each provider independently on each side. All participating
    # reports must support the requested property. Pick just one grant.
    class Resolution
      attr_reader :claim, :detail

      def initialize(question, versions, path)
        @site = question.fetch('site')
        @need = question.fetch('required')
        @projects = versions
        @before = Site.locate(versions.first, path, @site, 'Before')
        @after = Site.locate(versions.last, path, @site, 'After')
        check_binding!
      end

      def target
        { site: @site, owner: @before.owner }
      end

      def resolve(analysis, options, contexts)
        @detail = target.merge(required: @need, caller: @before.caller,
                               before: location(@before), after: location(@after))
        grants = applicable(options)
        origins = (options.hints | grants.map { |g| g[:origin] }).sort
        reports = origins.to_h { |origin| [origin, findings(analysis, origin)] }
        grant = select_grant(grants, reports)
        return hold(reports, grants) unless grant

        record(grant, contexts, reports)
      rescue Unavailable => e
        @detail[:reason] = e.message
      end

      private

      def record(grant, contexts, reports)
        @claim = { site: @site, before: { context: contexts.first, grant: grant },
                   after: { context: contexts.last, grant: grant } }
        @detail[:grant] = grant
        @detail[:version] = Analysis::VERSIONS.fetch(grant[:origin])
        @detail[:reports] = reports.fetch(grant[:origin]).map(&:detail)
      end

      def location(site)
        { span: site.span, definition: site.definition, file: site.source }
      end

      def check_binding!
        return if @before.owner == @after.owner && @before.caller == @after.caller &&
                  @before.source == @after.source && @before.name == @after.name &&
                  @before.arguments == @after.arguments

        raise Unavailable, 'receiver or definition changed'
      end

      def applicable(options)
        key = @before.arguments.key(@before.name)
        options.grants.select do |g|
          g[:owner] == @before.owner && g[:method] == key && [@need, 'truthy'].include?(g[:property])
        end
      end

      def findings(analysis, origin)
        [analysis.lookup(origin, @projects.first, @before), analysis.lookup(origin, @projects.last, @after)]
      end

      def select_grant(grants, reports)
        return if reports.empty? || !consistent?(reports)

        grants.sort_by { |g| [g[:property] == @need ? 0 : 1, g[:origin]] }.find do |g|
          reports.fetch(g[:origin]).all? { |finding| finding.supports?(g[:property]) }
        end
      end

      def consistent?(reports)
        reports.values.transpose.all? do |side|
          side.all? { |finding| finding.supports?(@need) } && !side.map(&:values).reduce(:&).empty?
        end
      end

      def hold(reports, grants)
        @detail[:considered] = reports.transform_values { |pair| pair.map(&:to_h) }
        @detail[:reason] = if grants.empty?
                             'no applicable grant'
                           else
                             'insufficient or conflicting type evidence'
                           end
      end
    end
  end
end
