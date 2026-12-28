# frozen_string_literal: true

module Queneau
  # Adapters can only propose premises for a particular call. They cannot
  # establish a match, change comparison sources or issue grants.
  module Types
    class Unavailable < StandardError; end

    # Querying a provider does not imply permission to rely on it.
    class Options
      ORIGINS = %w[rbs spinel typeprof].freeze
      SHAPE = %r{/(?:[1-9]\d*(?:/block)?|(?:0|[1-9]\d*)(?:/block)?/kw(?:/[a-z_]\w*)+)}
      GRANT = /\A([a-z]+):([A-Z]\w*)#([a-zA-Z_]\w*[?!]?(?:#{SHAPE})?):(non-nil|non-false|truthy)\z/

      attr_reader :origins, :grants, :hints

      def initialize
        @origins = []
        @grants = []
        @hints = []
      end

      def register(cli)
        cli.on('--types=LIST', String, 'Query rbs, spinel or typeprof for hints only (requires --lean)') do |list|
          entries(list).each { |origin| enable(origin) }
          @hints = (@hints | entries(list)).sort.freeze
        end
        cli.on('--trust=LIST', String, 'Allow a return premise at calls to the selected method on self',
               'Example: rbs:Session#current_user:non-nil (enables rbs, requires --lean)',
               'Forwarded positional arguments: rbs:Session#lookup/1:non-nil',
               'Forwarded keywords: rbs:Session#lookup/0/kw/id:non-nil',
               'With a literal block: rbs:Session#lookup/1/block:non-nil',
               'Properties: non-nil, non-false, truthy') do |list|
          entries(list).each { |item| allow(item) }
        end
      end

      def enabled?
        origins.any?
      end

      def validate(lean, policy)
        return unless enabled?
        raise Error, '--types and --trust require --lean' unless lean
        return unless policy[:compare_node_ids] || policy[:compare_trace_events]

        raise Error, '--types and --trust cannot be combined with node-ids or trace-events'
      end

      def mode
        return {} unless enabled?

        trust = grants.map { |g| "#{g[:origin]}:#{g[:owner]}##{g[:method]}:#{g[:property]}" }
        { types: origins, hints: hints, trust: trust }
      end

      private

      def entries(list)
        raise Error, 'expected a list for --types or --trust' if list.empty?

        list.split(',', -1).map(&:strip)
      end

      def enable(origin)
        raise Error, "unknown --types provider: #{origin}" unless ORIGINS.include?(origin)

        @origins = (@origins | [origin.freeze]).sort.freeze
      end

      def allow(item)
        match = GRANT.match(item)
        raise Error, "invalid --trust grant: #{item}" unless match && ORIGINS.include?(match[1])

        origin, owner, name, property = match.captures.map(&:freeze)
        keys = name.partition('/kw/').last.split('/')
        raise Error, "duplicate keyword in --trust grant: #{item}" if keys.uniq != keys

        enable(origin)
        @grants |= [{ origin: origin, owner: owner, method: name, property: property }.freeze]
        @grants.freeze
      end
    end
  end
end
