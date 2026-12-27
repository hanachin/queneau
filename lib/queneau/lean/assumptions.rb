# frozen_string_literal: true

module Queneau
  module Lean
    # Only these ASCII declarations can enter an IBF header or Git trailer.
    # A typed operand refines a law, and never enables one implicitly.
    module Assumptions
      MODES = { 'string-conversion' => 16, 'returns' => 32, 'exception-construction' => 64,
                'numeric-predicates' => 128, 'string-concatenation' => 256, 'program-name-alias' => 512,
                'hash-key-alias' => 1024, 'endless-slice' => 2048 }.freeze
      REQUIRES = { 'exception' => 'exception-construction', 'number' => 'numeric-predicates',
                   'utf8' => 'string-concatenation', 'string' => 'string-concatenation' }.freeze
      METHOD = /[a-zA-Z_]\w*[!?]?/
      ENTRY = /\A(?:(?:non-false|non-nil|truthy):#{METHOD}|
                exception:(?:::)?[A-Z]\w*(?:::[A-Z]\w*)*|
                (?:number|string|utf8):(?:@?#{METHOD}|\[\]|%))\z/x
      HELP = ['string-conversion: to_s returns String and is identity on plain strings',
              'exception-construction: standard raise and exception protocol (extend with exception:Class)',
              'non-false:method, non-nil:method, truthy:method: normal return of a zero-argument call',
              'numeric-predicates: ordinary numeric comparisons (extend with number:NAME)',
              'string-concatenation: ordinary concatenation (extend with utf8:NAME or string:NAME)',
              'program-name-alias: $0 and $PROGRAM_NAME read the same global',
              'hash-key-alias: has_key? and key? call the same Hash implementation',
              'endless-slice: ordinary Array or String slicing from an integer index'].freeze

      module_function

      def parse(list)
        values = list.split(',', -1).map(&:strip)
        raise Error, 'empty entry in --assume' if values.empty? || values.include?('')

        values.each do |value|
          next if (MODES.key?(value) && value != 'returns') || ENTRY.match?(value)

          raise Error, "unknown --assume entry: #{value}"
        end
      end

      def validate(values)
        values.each do |value|
          required = REQUIRES[value.partition(':').first]
          raise Error, "--assume=#{value} requires --assume=#{required}" if required && !values.include?(required)
        end
      end

      def modes(values)
        validate(values)
        values.filter_map do |value|
          name = value.partition(':').first
          MODES.fetch(name, 32) unless REQUIRES.key?(name)
        end.uniq
      end
    end
  end
end
