# frozen_string_literal: true

require_relative 'assumption_help'
require_relative 'return_types'

module Queneau
  module Lean
    # Only these ASCII declarations can enter an IBF header or Git trailer.
    # A scoped declaration can select a checker without granting the
    # corresponding assumption across the project.
    module Assumptions
      CAPTURES = 'closed-captures'
      POLLS = %w[unobserved-forward-jumps unobserved-branch-polls].freeze
      SYNC_YIELD = 8192
      BRANCH_POLLS = 134_217_728
      PRESERVED_STACK = 268_435_456
      MODES = { 'string-conversion' => 16, 'returns' => 32, 'exception-construction' => 64,
                'numeric-predicates' => 128, 'string-concatenation' => 256, 'program-name-alias' => 512,
                'hash-key-alias' => 1024, 'endless-slice' => 2048, 'sync-yield' => SYNC_YIELD,
                'boolean-negation' => 32_768, 'nil-comparison' => 65_536,
                'method-alias' => 131_072, 'repeated-read' => 262_144, 'identity' => 2_097_152,
                'global-alias' => 4_194_304, 'integer-order' => 8_388_608,
                'array-index' => 16_777_216, 'literal-interpolation' => 33_554_432,
                'unobserved-forward-jumps' => 67_108_864, 'unobserved-branch-polls' => BRANCH_POLLS,
                'preserved-stack' => PRESERVED_STACK }.freeze
      REQUIRES = { 'exception' => 'exception-construction', 'number' => 'numeric-predicates',
                   'block-number' => 'numeric-predicates',
                   'stable-read' => 'unobserved-branch-polls',
                   'utf8' => 'string-concatenation', 'string' => 'string-concatenation' }.freeze
      METHOD = /[a-zA-Z_]\w*[!?]?/
      COMPONENT = %r{(?!\.{1,2}(?:/|:))[a-zA-Z0-9_.+-]+}
      PATH = %r{#{COMPONENT}(?:/#{COMPONENT})*}
      NUMERIC_NAME = /(?:@?#{METHOD}|\[\]|%)/
      FILE_NUMBER = /\Afile-number:(#{PATH}):(#{NUMERIC_NAME})\z/
      BLOCK_NUMBER = /\Ablock-number:(#{PATH}):#{METHOD}:
                      [a-z_]\w*\.#{METHOD}:[1-9]\d*:([a-z_]\w*)\z/x
      NIL_RESULT = %r{\Anil-result:(#{METHOD})(?:/sym/(#{METHOD}))?:(true|false|nil)\z}
      POSITIONAL = %r{(?:#{METHOD}|\[\])/[1-9]\d*}
      OPERATOR = %r{(?:\[\]=?|[-+]@?|\*\*?|/|%|[&|^~]|<<|>>|<=>|[<>]=?|===?|!=|[=!]~|!)}
      CALL = %r{(?:#{METHOD}|(?:#{METHOD}|#{OPERATOR})/(?:[1-9]\d*(?:/block(?:arg)?)?|0/block(?:arg)?))}
      TYPE = /(?!(?:NilClass|TrueClass|FalseClass)\b)[A-Z]\w*/
      IDENTITY = /\Aidentity:#{TYPE}:#{METHOD}\z/
      KEY = /[a-zA-Z_]\w*(?:=(?:true|false|nil))?/
      OWNER = /(?:::)?[A-Z]\w*(?:::[A-Z]\w*)*/
      SIGNATURE = %r{(?:#{OWNER}\.)?(?:#{METHOD}|\[\])/(?:0|[1-9]\d*)(?:/block)?(?:/kw(?:/#{KEY})+)?}
      RESULT = /\Areturns:(#{METHOD}|#{SIGNATURE}):(#{TYPE})\z/
      GLOBAL = %r{\$(?:[a-zA-Z_]\w*|-[a-zA-Z0-9_]|[0!@;,/.><$?~*:&`'+"=\\])}
      GLOBAL_ALIAS = /\Aglobal-alias:(#{GLOBAL}):(#{GLOBAL})\z/
      ALIAS = /\Amethod-alias:(?:Integer|Float|String|Array):(#{METHOD}):(#{METHOD})\z/
      EXTERNAL = /(?:@{1,2}[a-zA-Z_]\w*|\$[a-zA-Z_]\w*|const:#{OWNER})/
      READ = /\A(?:unobserved-repeat:#{METHOD}|pure:(?:#{EXTERNAL}|#{METHOD}|#{POSITIONAL})|
              (?:non-false|non-nil|truthy):(?:local:[a-z_]\w*|#{EXTERNAL}))\z/x
      PARAMETER = /\A(?:yield-non-false|yield-truthy):(#{METHOD}):[a-z_]\w*\z/
      ENTRY = /\A(?:(?:non-false|non-nil|truthy|boolean):#{CALL}|
                stable-read:(?:local:[a-z_]\w*|#{EXTERNAL}|(?!self\z)#{METHOD})|
                sync-yield:#{METHOD}|
                exception:#{OWNER}|
                (?:number|string|utf8|integer-order):#{NUMERIC_NAME})\z/x

      NAMED = [ENTRY, FILE_NUMBER, BLOCK_NUMBER, NIL_RESULT, PARAMETER, READ, IDENTITY, RESULT].freeze

      module_function

      def named?(value)
        NAMED.any? { |pattern| pattern.match?(value) } ||
          (ALIAS.match(value) || GLOBAL_ALIAS.match(value))&.then { |match| match[1] != match[2] }
      end

      def parse(list)
        # In a global name, $, is a single Ruby token. The following
        # comma still separates declarations, including after $$.
        values = list.split(/(?<!:\$),/, -1).map(&:strip)
        raise Error, 'empty entry in --assume' if values.empty? || values.include?('')

        values.each do |value|
          next if value == CAPTURES
          next if MODES.key?(value) && !%w[returns sync-yield method-alias repeated-read identity
                                           global-alias integer-order].include?(value)
          next if named?(value)

          raise Error, "unknown --assume entry: #{value}"
        end
      end

      def validate(values)
        if values.include?(CAPTURES) && !values.intersect?(POLLS)
          raise Error, "--assume=#{CAPTURES} requires #{POLLS.join(' or ')}"
        end

        results = result_types(values)
        validate_nil_results(values, results)
        validate_number_scopes(values)
        values.each do |value|
          validate_identity(value, results) if IDENTITY.match?(value)
          param = PARAMETER.match(value)
          required = param ? "sync-yield:#{param[1]}" : REQUIRES[value.partition(':').first]
          raise Error, "--assume=#{value} requires --assume=#{required}" if required && !values.include?(required)
        end
      end

      def validate_number_scopes(values)
        values.each do |term|
          match = FILE_NUMBER.match(term) || BLOCK_NUMBER.match(term)
          next unless match

          path, name = match.captures
          scopes = ["number:#{name}", "file-number:#{path}:#{name}"]
          wide = scopes.find { |entry| entry != term && values.include?(entry) }
          raise Error, "overlapping --assume entries: #{wide} and #{term}" if wide
        end
      end

      def modes(values)
        validate(values)
        # Keep the order of explicit modes when both forms are present.
        numeric = MODES.fetch('numeric-predicates') unless values.include?('numeric-predicates')
        values.filter_map do |value|
          next numeric if FILE_NUMBER.match?(value)
          next if value == CAPTURES || PARAMETER.match?(value) || NIL_RESULT.match?(value)
          next MODES.fetch('repeated-read') if READ.match?(value)
          next MODES.fetch('identity') if RESULT.match?(value)

          name = value.partition(':').first
          MODES.fetch(name, 32) unless REQUIRES.key?(name)
        end.uniq
      end
    end
  end
end
