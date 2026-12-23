# frozen_string_literal: true

module Queneau
  module Bytecode
    # A local symbol can also be a method name, a keyword or a literal. Assign
    # stable indices on first use outside ignored slots, retaining object sharing.
    # References in literal containers are visited in the same deterministic order.
    class Objects
      def initialize(entries)
        @entries = entries
        @indices = { 0 => 0 } # IBF reserves index zero for nil.
        @order = [0]
        @locals = {}
      end

      def reference(index)
        raise Error, 'invalid MRI 4.1 object reference' unless index.between?(0, @entries.size - 1)

        @indices[index] ||= @order.push(index).length - 1
      end

      def local(index)
        # ibf_dump_local_table uses integers for compiler-generated identifiers.
        entry = @entries.fetch(index) { raise Error, 'invalid MRI 4.1 local identifier' }
        type = entry.first & 31
        raise Error, 'unexpected MRI 4.1 local identifier' unless [20, 21].include?(type)

        @locals[index] = true
      end

      def read
        objects = []
        # Array#each also visits children appended by Literal#read.
        @order.each do |index|
          header, bytes = @entries.fetch(index)
          objects << [header, Literal.new(bytes, self).read(header)]
        end
        unless @entries.each_index.all? { |i| @indices.key?(i) || @locals.key?(i) }
          raise Error, 'unaccounted MRI 4.1 object'
        end

        objects
      end
    end

    # MRI compile.c:ibf_dump_object_*. Replace embedded object indices while
    # keeping flags, string bytes, numeric bit patterns and hash iteration order.
    class Literal < Reader
      BUILTIN_ENCODINGS = 12 # RUBY_ENCINDEX_BUILTIN_MAX in MRI 4.1 encindex.h

      def initialize(bytes, table)
        super(bytes, 0)
        @table = table
      end

      def read(header)
        result = if header.anybits?(32) # special_const
                   value
                 else
                   body(header & 31)
                 end
        padding = @bytes.byteslice(@pos..)
        raise Error, 'invalid MRI 4.1 object size' unless padding&.match?(/\A\x00{0,3}\z/n)

        result
      end

      private

      def body(type)
        case type
        when 2 then value # class index
        when 4, 10 then take(@bytes.bytesize) # Float or Bignum
        when 5, 20 then string
        when 6 then [take(1), reference] # Regexp options and source
        when 7, 8 then collection(type)
        when 9 then range
        when 12 then encoding
        when 14, 15 then word_references # Complex or Rational
        when 26 then imemo
        else raise Error, "unknown MRI 4.1 literal type #{type}"
        end
      end

      def take(length)
        raise Error, 'truncated MRI 4.1 literal' if length > @bytes.bytesize - @pos

        start = @pos
        @pos += length
        @bytes.byteslice(start, length)
      end

      def reference
        @table.reference(value)
      end

      def collection(type)
        count = value * (type == 7 ? 1 : 2) # Array entries or Hash key/value pairs
        raise Error, 'invalid MRI 4.1 object count' if count > @bytes.bytesize - @pos

        Array.new(count) { reference }
      end

      def string
        packed = value
        index = packed >> 2
        index = BUILTIN_ENCODINGS + @table.reference(index - BUILTIN_ENCODINGS) if index > BUILTIN_ENCODINGS
        [index, packed & 3, take(value)]
      end

      def encoding
        fields = take(2 * WORD_SIZE)
        [fields, take(fields.unpack1('J', offset: WORD_SIZE))]
      end

      def word_references
        take(2 * WORD_SIZE).unpack('J2').map { |id| @table.reference(id) }
      end

      def range
        [take(2 * WORD_SIZE), word_references, take(WORD_SIZE)]
      end

      def imemo
        kind = value
        return [kind] if kind == 16 # imemo_once_storage

        raise Error, 'unknown MRI 4.1 internal object' unless kind == 15 # imemo_cdhash

        count = value
        raise Error, 'invalid MRI 4.1 case table size' if count > (@bytes.bytesize - @pos) / 2

        [kind, Array.new(count) { [reference, value] }]
      end
    end
  end
end
