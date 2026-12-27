# frozen_string_literal: true

module Queneau
  module Lean
    # Check overlapping declarations before submitting a batch. The
    # binary checker also verifies the declarations used in the proof.
    module Assumptions
      module_function

      def result_types(values)
        results = {}
        values.each do |value|
          name, type = result_type(value)
          next unless name

          previous = results[name] ||= type
          raise Error, "conflicting --assume return classes for #{name}" unless previous == type
        end
        if values.include?('string-conversion') && results['to_s/0'] == :boolean
          raise Error, 'conflicting --assume string and boolean results for to_s'
        end

        results.each { |name, type| validate_signature(name, type, results) if name.include?('/') }
        results
      end

      def result_type(value)
        case value
        when RESULT then Regexp.last_match.captures
        when /\Ainteger-order:/ then [value.delete_prefix('integer-order:'), 'Integer']
        when /\Aboolean:/
          # The bare boolean spelling means exactly zero arguments.
          call = value.delete_prefix('boolean:')
          [call.include?('/') ? call : "#{call}/0", :boolean]
        end
      end

      def validate_signature(name, type, results)
        keys = name.partition('/kw/').last.split('/').map { |key| key.partition('=').first }
        raise Error, "repeated keyword in --assume return class for #{name}" unless keys.uniq == keys

        results.each do |other, klass|
          next if type == klass || !overlapping?(other, name)

          raise Error, "conflicting --assume return classes for #{name}"
        end
      end

      def overlapping?(broad, narrow)
        # A bare method excludes literal blocks and keyword arguments.
        call = broad.include?('.') ? narrow : narrow.split('.').last
        return call.count('/') == 1 && call.start_with?("#{broad}/") unless broad.include?('/')

        left = broad.split('/')
        right = call.split('/')
        left.size == right.size && left.zip(right).all? do |a, b|
          a == b || a.start_with?("#{b}=") || b.start_with?("#{a}=")
        end
      end

      def validate_nil_results(values, results)
        chosen = {}
        values.grep(NIL_RESULT).each do |item|
          unless values.include?('unobserved-branch-polls')
            raise Error, "--assume=#{item} requires unobserved-branch-polls"
          end

          name, arg, value = NIL_RESULT.match(item).captures
          previous = chosen[[name, arg]] ||= value
          next if previous == value && compatible_nil_result?(values, results, name, arg, value)

          raise Error, "conflicting --assume results for #{item}"
        end
      end

      def compatible_nil_result?(values, results, name, arg, value)
        key = arg ? "#{name}/1" : name
        return false if conflicting_postcondition?(values, key, value)

        signature = arg ? key : "#{key}/0"
        type = results[signature] || results[name]
        !type || (type == :boolean && value != 'nil')
      end

      def conflicting_postcondition?(values, key, value)
        return true if key == 'to_s' && values.include?('string-conversion')
        return false if value == 'true'
        return true if key == 'nil?' && values.include?('nil-comparison')
        return true if values.include?("truthy:#{key}")

        values.include?("non-#{value}:#{key}")
      end

      def validate_identity(value, results)
        _, type, name = value.split(':')
        results.each do |call, klass|
          next if klass == type || (call != name && call.split('.').last != "#{name}/0")

          raise Error, "conflicting --assume identity and return class for #{name}"
        end
      end
    end
  end
end
