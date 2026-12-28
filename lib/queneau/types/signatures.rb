# frozen_string_literal: true

# This helper runs in a separate Ruby process, outside the target bundle.
# It reads copied inputs. No project Ruby file is required or evaluated.
module Queneau
  module Types
    # Return only the distinctions used by the current proof. No nominal
    # type here can establish an exact runtime class or pure dispatch.
    class Signatures
      CLASSES = %w[String Integer Float Array Hash Range Symbol Regexp Time Proc Rational Complex].freeze

      def initialize(paths)
        @files = paths.to_h do |path|
          _, directives, declarations = RBS::Parser.parse_signature(File.read(path))
          raise 'unsupported signature directives' unless directives.empty?
          raise 'unsupported declaration' unless declarations.all?(RBS::AST::Declarations::Class)

          [path, declarations]
        end
        @classes = CLASSES | JSON.parse(File.read('.classes.json'))
      end

      def rows
        @files.flat_map do |path, declarations|
          declarations.flat_map { |decl| entries(path, decl) }
        end
      end

      private

      def entries(path, decl)
        decl.members.filter_map do |member|
          case member
          when RBS::AST::Members::MethodDefinition
            # A self?. declaration also covers the instance method. Keep
            # it in the ambiguity check even though we cannot rely on it.
            next if member.kind == :singleton

            signature(path, decl, member)
          when RBS::AST::Members::Public, RBS::AST::Members::Private, RBS::AST::Members::InstanceVariable
            next
          else
            raise 'unsupported class member'
          end
        end
      end

      def signature(path, decl, member)
        { file: path, line: member.location.start_line, owner: decl.name.to_s.delete_prefix('::'),
          name: member.name, defined: member.comment&.string&.strip,
          complete: member.kind == :instance && !member.overloading?,
          overloads: member.overloads.map { |item| overload(item.method_type) } }
      end

      # The same cached declaration can serve several different sites.
      # Keep every candidate until the exact call shape is known.
      def overload(signature)
        params = signature.type
        return { text: signature.to_s, values: nil } unless params.is_a?(RBS::Types::Function)

        min, max = arity(params)
        block = signature.block
        { text: signature.to_s, values: possible(params.return_type), min: min, max: max,
          needs_block: block&.required == true, accepts_block: !block.nil?,
          required: params.required_keywords.keys,
          optional: params.optional_keywords.keys, rest: !params.rest_keywords.nil? }
      end

      def arity(params)
        min = params.required_positionals.size + params.trailing_positionals.size
        max = min + params.optional_positionals.size unless params.rest_positionals
        [min, max]
      end

      def possible(type)
        case type
        when RBS::Types::Bases::Nil then ['nil']
        when RBS::Types::Bases::Bool then %w[false truthy]
        when RBS::Types::Literal then [type.literal == false ? 'false' : 'truthy']
        when RBS::Types::ClassInstance then nominal(type)
        when RBS::Types::Union then combine(type.types)
        when RBS::Types::Optional then possible(type.type)&.union(['nil'])
        end
      end

      def combine(types)
        values = types.map { |t| possible(t) }
        values.flatten.uniq if values.none?(&:nil?)
      end

      def nominal(type)
        name = type.name.to_s.delete_prefix('::')
        case name
        when 'NilClass' then ['nil']
        when 'FalseClass' then ['false']
        when 'TrueClass' then ['truthy']
        when 'Object', 'BasicObject', 'Kernel' then nil
        else ['truthy'] if @classes.include?(name)
        end
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  gem 'rbs', '= 4.2.0'
  if ARGV.shift == 'typeprof'
    load Gem.bin_path('typeprof', 'typeprof', '= 0.33.2')
  else
    require 'json'
    require 'rbs'
    puts JSON.generate(version: RBS::VERSION, rows: Queneau::Types::Signatures.new(ARGV).rows)
  end
end
