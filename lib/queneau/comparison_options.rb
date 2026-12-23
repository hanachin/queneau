# frozen_string_literal: true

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
    end

    def register(cli)
      cli.separator 'Try each source with each parser in order. Stop at the first match.'
      cli.on('--sources=LIST', String, 'Ordered sources (default: ast,iseq)') do |list|
        @sources |= names('--sources', list, Verifier::SOURCES)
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
      extra = @checks.to_h { |name| [:"compare_#{name.tr('-', '_')}", true] }
      extra[:sources] = @sources unless @sources.empty?
      extra[:parsers] = @parsers unless @parsers.empty?
      Verifier.policy(compare_vcall: !@ignored.include?('vcall'), **extra)
    end

    private

    def names(option, list, allowed)
      values = list.split(',', -1).map(&:strip)
      raise Error, "empty entry in #{option}" if values.empty? || values.include?('')

      unknown = (values - allowed).first
      return values unless unknown

      if option == '--compare' && Verifier::SOURCES.include?(unknown)
        raise Error, "move #{unknown} from --compare to --sources"
      end
      if unknown.start_with?('iseq:', 'ast:') || %w[parse.y parsey prism].include?(unknown)
        raise Error, "unknown #{option} entry: #{unknown}. Use --sources and --parsers separately"
      end

      raise Error, "unknown #{option} entry: #{unknown}"
    end
  end
end
