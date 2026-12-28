# frozen_string_literal: true

require_relative 'types/options'

module Queneau
  # Preserve first occurrence order across repeated lists.
  class ComparisonOptions
    CHECKS = %w[warnings node-ids trace-events comment-whitespace
                empty-comments line-numbers local-variable-names].freeze

    def initialize
      @sources = []
      @parsers = []
      @checks = []
      @ignored = []
      @assume = []
      @types = Types::Options.new
    end

    attr_reader :lean, :assume, :types

    def register(cli)
      cli.on('--lean[=PATH]', 'Require Lean for every match (Prism, local names, __LINE__ and VCALL)',
             'Defaults to iseq,flow. No AST, parse.y or --ignore',
             'Build on first use with Lake, or specify a checker executable') do |path|
        raise Error, 'empty --lean path' if path == ''

        @lean = path ? File.expand_path(path) : true
      end
      cli.on('--assume=LIST', String, 'Try additional Lean proofs under explicit assumptions',
             *Lean::Assumptions::HELP) do |list|
        @assume |= Lean::Assumptions.parse(list)
      end
      @types.register(cli)
      register_sources(cli)
    end

    def register_sources(cli)
      cli.separator 'Try each source with each parser in order. Stop at the first match.'
      cli.on('--sources=LIST', String, 'Ordered sources: ast, iseq, flow, guards (default: ast,iseq)',
             'flow compares reachable instructions, including jumps (experimental)',
             'guards checks branches, local writes and returns (experimental, requires --lean)') do |list|
        @sources |= names('--sources', list, Verifier::ALL_SOURCES)
      end
      cli.on('--parsers=LIST', String, 'Ordered parsers: prism, parse.y (default: prism)') do |list|
        @parsers |= names('--parsers', list, Verifier::PARSERS + ['parsey']).map { |p| p == 'parsey' ? 'parse.y' : p }
      end
      cli.on('--compare=CHECKS', String, 'Require every listed check (comma-separated)',
             *CHECKS.each_slice(4).map { |group| group.join(', ') },
             'node-ids and trace-events restrict sources to iseq',
             'line-numbers checks __LINE__ values only',
             'local-variable-names preserves local names in every scope') do |list|
        @checks |= names('--compare', list, CHECKS)
      end
      cli.on('--ignore=CHECKS', String, 'Skip listed bytecode checks (comma-separated)',
             'vcall (may change NoMethodError to NameError)') do |list|
        @ignored |= names('--ignore', list, %w[vcall])
      end
    end

    def register_legacy(cli)
      cli.on('--iseq[=prism|parsey]', /\A(?:prism|parsey)\z/) do |name|
        raise Error, 'choose one ISeq parser' if @legacy_parser && name && @legacy_parser != name

        @legacy_parser ||= name
        @sources |= ['iseq']
        @parsers |= [name == 'parsey' ? 'parse.y' : name] if name
      end
      cli.on('--[no-]ast') do |enabled|
        @sources.delete('ast') unless enabled
        @sources |= [enabled ? 'ast' : 'iseq']
      end
      %w[node-ids warnings].each { |name| cli.on("--#{name}") { @checks |= [name] } }
    end

    def policy
      raise Error, 'guards requires --lean' if !@lean && @sources.include?('guards')

      extra = @checks.to_h { |name| [:"compare_#{name.tr('-', '_')}", true] }
      extra[:sources] = @sources unless @sources.empty?
      extra[:parsers] = @parsers unless @parsers.empty?
      extra.merge!(lean_policy) if @lean
      result = Verifier.policy(compare_vcall: !@ignored.include?('vcall'), **extra)
      validate_assumptions(result) if @assume.any?
      @types.validate(@lean, result)
      result
    end

    private

    def validate_assumptions(policy)
      Lean::Assumptions.validate(@assume)
      if policy[:compare_node_ids] || policy[:compare_trace_events]
        raise Error, '--assume cannot be combined with node-ids or trace-events'
      end
      return if policy[:parsers].include?('prism') && policy[:sources].intersect?(%w[iseq flow guards])

      raise Error, '--assume requires Prism with iseq, flow or guards'
    end

    def lean_policy
      unless (@sources - %w[iseq flow guards]).empty? && (@parsers - %w[prism]).empty? && @ignored.empty?
        raise Error, '--lean requires Prism with iseq, flow or guards and does not allow --ignore'
      end

      sources = @sources.empty? ? %w[iseq flow] : @sources
      { sources: sources, compare_line_numbers: true, compare_local_variable_names: true }
    end

    def names(option, list, allowed)
      values = list.split(',', -1).map(&:strip)
      raise Error, "empty entry in #{option}" if values.empty? || values.include?('')

      unknown = (values - allowed).first
      return values unless unknown

      if option == '--compare' && Verifier::ALL_SOURCES.include?(unknown)
        raise Error, "move #{unknown} from --compare to --sources"
      end
      if unknown.start_with?('iseq:', 'ast:') || %w[parse.y parsey prism].include?(unknown)
        raise Error, "unknown #{option} entry: #{unknown}. Use --sources and --parsers separately"
      end

      raise Error, "unknown #{option} entry: #{unknown}"
    end
  end
end
