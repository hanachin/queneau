# frozen_string_literal: true

require_relative 'process'
require_relative 'site'

module Queneau
  module Types
    # The same small vocabulary for every source. Unknown includes all
    # possible return values. Absence of a type never rules out nil.
    Finding = Data.define(:values, :detail) do
      def supports?(property)
        return false unless values && !values.empty? && (values - %w[nil false truthy]).empty?

        case property
        when 'non-nil' then !values.include?('nil')
        when 'non-false' then !values.include?('false')
        when 'truthy' then values == ['truthy']
        else false
        end
      end
    end

    # Only trust method signatures that apply to this particular call.
    # A human declaration and TypeProf's generated RBS stay distinct.
    class SignaturesReport
      READER = File.expand_path('signatures.rb', __dir__).freeze
      RBS = '4.2.0'
      TYPEPROF = '0.33.2'

      def initialize(project, runner, origin)
        @inferred = origin == 'typeprof'
        files = @inferred ? project.ruby_files : project.signatures
        raise Unavailable, 'no signatures' if files.empty?

        @rows = runner.open(files) do |dir|
          paths = @inferred ? infer(runner, dir, files.keys) : files.keys
          File.write(File.join(dir, '.classes.json'), JSON.generate(project.index.classes.keys))
          output = runner.run(dir, RbConfig.ruby, READER, 'read', *paths)
          decode(output)
        end
      end

      def lookup(site)
        matches = @rows.select { |r| r['owner'] == site.owner && r['name'] == site.name }
        raise Unavailable, 'missing or ambiguous signature' unless matches.one?

        row = matches.first
        validate_location(row, site) if @inferred
        cases = applicable(row.fetch('overloads'), site.arguments)
        detail = row.slice('file', 'line').merge('results' => cases.map { |entry| entry.fetch('text') })
        detail = detail.merge('defined' => row['defined']) if @inferred
        Finding.new(possible(row, cases), detail)
      end

      private

      # An unknown overload remains a candidate. Never discard one by
      # assuming a nominal type for a value read from an argument.
      def applicable(rows, args)
        rows.select do |entry|
          next true unless entry.key?('min')

          max = entry.fetch('max')
          block = args.block ? entry.fetch('accepts_block') : !entry.fetch('needs_block')
          block && entry.fetch('min') <= args.count && (!max || args.count <= max) &&
            accepts_keywords?(entry, args.keywords)
        end
      end

      def accepts_keywords?(entry, keys)
        required = entry.fetch('required')
        (required - keys).empty? && (entry.fetch('rest') || (keys - required - entry.fetch('optional')).empty?)
      end

      def possible(row, cases)
        return unless row.fetch('complete') == true && cases.any?

        values = cases.map { |entry| entry.fetch('values') }
        values.flatten.uniq if values.all? { |list| list.is_a?(Array) && !list.empty? }
      end

      def infer(runner, dir, paths)
        options = %w[-q --no-collection --show-source-locations --show-errors]
        signature = runner.run(dir, RbConfig.ruby, READER, 'typeprof', *options, *paths)
        raise Unavailable, 'unsupported TypeProf version' unless signature.start_with?("# TypeProf #{TYPEPROF}\n")
        raise Unavailable, 'TypeProf diagnostic' if signature.match?(/^\s*#\s*\(\d+,\d+\)-/)

        File.write(File.join(dir, 'inferred.rbs'), signature)
        ['inferred.rbs']
      end

      def decode(output)
        result = JSON.parse(output, freeze: true)
        raise Unavailable, 'unsupported RBS report' unless result['version'] == RBS && result['rows'].is_a?(Array)

        result['rows']
      end

      def validate_location(row, site)
        line, col = site.definition
        return if row['defined'] == "#{site.source}:#{line}:#{col + 1}"

        raise Unavailable, 'TypeProf definition mismatch'
      end
    end

    # Shape of the output is pinned to the tested --emit-types version.
    # A CallNode's rbs field can still say User with nullable: true.
    class SpinelReport
      REVISION = 'a04a6953'
      DRIVER = '.queneau-entry.rb'
      OUTPUT = 'out.json'

      def initialize(project, runner, executable)
        @rows = runner.open(project.ruby_files) do |dir|
          driver = project.ruby_files.keys.map { |path| "require_relative #{path.dump}" }
          File.write(File.join(dir, DRIVER), driver.join("\n"))
          output = runner.run(dir, executable, DRIVER, '--emit-types', '-o', OUTPUT, output: OUTPUT)
          self.class.decode(output)
        end
      end

      def self.decode(output)
        result = JSON.parse(output, freeze: true)
        unless result.is_a?(Hash) && result['diagnostics'] == [] && result['types'].is_a?(Array)
          raise Unavailable, 'Spinel diagnostic or unsupported output'
        end

        result['types']
      end

      def lookup(site)
        expr = one('CallNode', site.name, site.path, site.span)
        definition = one('DefNode', site.name, site.source, site.definition)
        raise Unavailable, 'Spinel definition mismatch' unless definition['owner'] == site.owner
        raise Unavailable, 'Spinel receiver mismatch' if expr.key?('owner') && expr['owner'] != site.owner

        check_shape(expr, definition, site.arguments)
        finding(expr, definition)
      end

      private

      def finding(expr, definition)
        values = ['truthy']
        values << 'nil' if expr['nullable'] || definition['return_nullable']
        Finding.new(values, { type: expr['rbs'], nullable: expr['nullable'], signature: definition['signature'],
                              return_nullable: definition['return_nullable'] })
      end

      def check_shape(expr, definition, args)
        unless [expr['nullable'], definition['return_nullable']].all? { |value| [true, false].include?(value) }
          raise Unavailable, 'missing Spinel nullability'
        end

        name = expr['rbs']
        signature = definition['signature']
        unless name.is_a?(String) && name.match?(/\A[A-Z]\w*\z/) &&
               !%w[Object BasicObject FalseClass NilClass].include?(name) &&
               signature.is_a?(String) && matches?(signature, name, args) &&
               signature.end_with?('?') == definition['return_nullable']
          raise Unavailable, 'unsupported Spinel result'
        end
      end

      def matches?(signature, name, args)
        parameters, _, result = signature.rpartition(' -> ')
        return false unless [name, "#{name}?"].include?(result)

        parameters = block_parameters(parameters) if args.block
        return false unless parameters&.start_with?('(') && parameters.end_with?(')')

        matches_inputs?(parameters[1...-1].split(', ', -1), args)
      end

      def matches_inputs?(items, args)
        return false unless items.size == args.count + args.keywords.size

        items.each_with_index.all? do |item, i|
          key = i < args.count ? '' : "#{args.keywords.fetch(i - args.count)}: "
          item.start_with?(key) && /\A(?:[A-Z]\w*|bool)\??\z/.match?(item.delete_prefix(key))
        end
      end

      # The invocation count and block return type are not premises.
      # Require a block position in the pinned provider's actual output.
      def block_parameters(parameters)
        [' ?{ () -> untyped }', ' { () -> untyped }'].each do |suffix|
          return parameters.delete_suffix(suffix) if parameters.end_with?(suffix)
        end
        nil
      end

      def one(kind, name, path, span)
        matches = @rows.select do |row|
          row['kind'] == kind && row['file'] == path && row['name'] == name &&
            row.values_at('line', 'col', 'end_line', 'end_col') == span
        end
        raise Unavailable, 'missing or ambiguous Spinel location' unless matches.one?
        raise Unavailable, 'unresolved Spinel type' if matches.first.values_at('singleton', 'widened').any?

        matches.first
      end
    end
  end
end
