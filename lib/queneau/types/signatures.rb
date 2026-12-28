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
        types = member.overloads.map(&:method_type).select { |t| applicable?(t) }
        { file: path, line: member.location.start_line, owner: decl.name.to_s.delete_prefix('::'),
          name: member.name, defined: member.comment&.string&.strip,
          results: types.map(&:to_s), values: values(member, types) }
      end

      def values(member, types)
        return unless member.kind == :instance
        return if member.overloading? || types.empty? || !types.all? { |t| t.type.is_a?(RBS::Types::Function) }

        combine(types.map { |t| t.type.return_type })
      end

      def applicable?(signature)
        params = signature.type
        return true unless params.is_a?(RBS::Types::Function)
        return false if signature.block&.required

        params.required_positionals.empty? && params.trailing_positionals.empty? && params.required_keywords.empty?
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
