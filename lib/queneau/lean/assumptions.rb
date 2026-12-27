# frozen_string_literal: true

module Queneau
  module Lean
    # Only these ASCII declarations can enter an IBF header or Git trailer.
    # A typed operand refines a law, and never enables one implicitly.
    module Assumptions
      SYNC_YIELD = 8192
      MODES = { 'string-conversion' => 16, 'returns' => 32, 'exception-construction' => 64,
                'numeric-predicates' => 128, 'string-concatenation' => 256, 'program-name-alias' => 512,
                'hash-key-alias' => 1024, 'endless-slice' => 2048, 'sync-yield' => SYNC_YIELD,
                'boolean-negation' => 32_768, 'nil-comparison' => 65_536,
                'method-alias' => 131_072, 'repeated-read' => 262_144, 'identity' => 2_097_152,
                'global-alias' => 4_194_304, 'integer-order' => 8_388_608 }.freeze
      REQUIRES = { 'exception' => 'exception-construction', 'number' => 'numeric-predicates',
                   'utf8' => 'string-concatenation', 'string' => 'string-concatenation' }.freeze
      METHOD = /[a-zA-Z_]\w*[!?]?/
      TYPE = /(?!(?:NilClass|TrueClass|FalseClass)\b)[A-Z]\w*/
      IDENTITY = /\Aidentity:#{TYPE}:#{METHOD}\z/
      RESULT = /\Areturns:(#{METHOD}):(#{TYPE})\z/
      GLOBAL = %r{\$(?:[a-zA-Z_]\w*|-[a-zA-Z0-9_]|[0!@;,/.><$?~*:&`'+"=\\])}
      GLOBAL_ALIAS = /\Aglobal-alias:(#{GLOBAL}):(#{GLOBAL})\z/
      ALIAS = /\Amethod-alias:(?:Integer|Float|String|Array):(#{METHOD}):(#{METHOD})\z/
      EXTERNAL = /(?:@{1,2}[a-zA-Z_]\w*|\$[a-zA-Z_]\w*|const:(?:::)?[A-Z]\w*(?:::[A-Z]\w*)*)/
      READ = /\A(?:unobserved-repeat:#{METHOD}|pure:(?:#{EXTERNAL}|#{METHOD})|
              (?:non-false|non-nil|truthy):(?:local:[a-z_]\w*|#{EXTERNAL}))\z/x
      PARAMETER = /\A(?:yield-non-false|yield-truthy):(#{METHOD}):[a-z_]\w*\z/
      ENTRY = /\A(?:(?:non-false|non-nil|truthy):#{METHOD}|
                sync-yield:#{METHOD}|
                exception:(?:::)?[A-Z]\w*(?:::[A-Z]\w*)*|
                (?:number|string|utf8|integer-order):(?:@?#{METHOD}|\[\]|%))\z/x
      HELP = ['string-conversion: to_s returns String and is identity on plain strings',
              'exception-construction: standard raise and exception protocol (extend with exception:Class)',
              'non-false:method, non-nil:method, truthy:method: normal return of a zero-argument call',
              'sync-yield:method: synchronous, non-escaping block calls with no reentry or interception of exits',
              'yield-non-false:method:param or yield-truthy:method:param: on every entry, including retry and redo',
              'numeric-predicates: ordinary numeric comparisons (extend with number:NAME)',
              'integer-order:NAME: an integer operand compared with a literal uses ordinary integer order',
              'string-concatenation: ordinary concatenation (extend with utf8:NAME or string:NAME)',
              'global-alias:$NAME:$OTHER: both names select the same global at every read',
              'program-name-alias: $0 and $PROGRAM_NAME read the same global',
              'hash-key-alias: has_key? and key? call the same Hash implementation',
              'endless-slice: ordinary Array or String slicing from an integer index',
              'boolean-negation: ! is pure and returns the boolean inverse of Ruby truthiness',
              'nil-comparison: nil?, == nil, === nil and != nil are pure boolean tests for nil',
              'method-alias:CLASS:NAME:NAME: same dispatch independent of the called name',
              '  for Integer, Float, String or Array literal receivers',
              'identity:CLASS:METHOD: on that exact class, a zero-argument send has no effects or polls',
              '  and returns its receiver. It cannot raise. TrueClass, FalseClass and NilClass are excluded.',
              'returns:METHOD:CLASS: a successful blockless positional call returns that exact class',
              'pure:NAME: a repeated read or zero-argument call returns the same value without effects',
              'unobserved-repeat:NAME: after a truthy result, a second call on self returns the same value',
              '  with no further effects. Both read contracts exclude observable polls inside the repeated call.',
              '  combine with non-false:NAME or truthy:NAME. A pure read also accepts non-nil:NAME',
              '  names include foo, @foo, @@foo, $FOO, const:Foo::Bar and (for results only) local:x'].freeze

      module_function

      def named?(value)
        ENTRY.match?(value) || PARAMETER.match?(value) || READ.match?(value) ||
          IDENTITY.match?(value) || RESULT.match?(value) ||
          (ALIAS.match(value) || GLOBAL_ALIAS.match(value))&.then { |match| match[1] != match[2] }
      end

      def parse(list)
        # In a global name, $, is a single Ruby token. The following
        # comma still separates declarations, including after $$.
        values = list.split(/(?<!:\$),/, -1).map(&:strip)
        raise Error, 'empty entry in --assume' if values.empty? || values.include?('')

        values.each do |value|
          next if MODES.key?(value) && !%w[returns sync-yield method-alias repeated-read identity
                                           global-alias integer-order].include?(value)
          next if named?(value)

          raise Error, "unknown --assume entry: #{value}"
        end
      end

      def result_types(values)
        results = {}
        values.each do |value|
          kind, name, type = value.split(':')
          next unless %w[returns integer-order].include?(kind)

          type ||= 'Integer'
          previous = results[name] ||= type
          raise Error, "conflicting --assume return classes for #{name}" unless previous == type
        end
        results
      end

      def validate(values)
        results = result_types(values)
        values.each do |value|
          if IDENTITY.match?(value)
            _, type, name = value.split(':')
            if results[name] && results[name] != type
              raise Error, "conflicting --assume identity and return class for #{name}"
            end
          end
          param = PARAMETER.match(value)
          required = param ? "sync-yield:#{param[1]}" : REQUIRES[value.partition(':').first]
          raise Error, "--assume=#{value} requires --assume=#{required}" if required && !values.include?(required)
        end
      end

      def modes(values)
        validate(values)
        values.filter_map do |value|
          next if PARAMETER.match?(value)
          next MODES.fetch('repeated-read') if READ.match?(value)
          next MODES.fetch('identity') if RESULT.match?(value)

          name = value.partition(':').first
          MODES.fetch(name, 32) unless REQUIRES.key?(name)
        end.uniq
      end
    end
  end
end
