# frozen_string_literal: true

module Queneau
  module Bytecode
    # The tables after the node ID stream are variable-length. Check their
    # boundaries separately so changes to compact object indices are harmless.
    class Tables < Reader
      def initialize(bytes, objects, scopes, compare_vcall)
        super(bytes, 0)
        @objects = objects
        @scopes = scopes
        @compare_vcall = compare_vcall
      end

      def read(offset, fields)
        @pos = offset - fields[22]
        locals = values(fields[32])
        check @pos == offset - fields[23]
        states = section(offset - fields[25])
        handlers = section(offset - fields[29])
        calls, captures, paths = tail(offset, fields)
        names = @scopes.record(fields[26], locals, captures)
        [names, states, handlers, calls, captures, paths]
      end

      private

      def tail(offset, fields)
        calls = CallTable.new(section(offset - fields[30]), 0).read(fields[-4], @objects, @compare_vcall)
        captures = pairs
        check @pos == offset - fields[36] if fields[35].positive?
        paths = constants(fields[35])
        check @pos == offset
        [calls, captures, paths]
      end

      def check(valid)
        raise Error, 'invalid MRI 4.1 ISeq tables' unless valid
      end

      def section(limit)
        check limit.between?(@pos, @bytes.bytesize)
        start = @pos
        @pos = limit
        @bytes.byteslice(start...limit)
      end

      def values(size)
        check size <= @bytes.bytesize - @pos
        Array.new(size) { value }
      end

      def pairs
        count = value
        check count <= (@bytes.bytesize - @pos) / 2
        Array.new(count) { [value, value] }
      end

      def constants(size)
        check size <= @bytes.bytesize - @pos
        Array.new(size) do
          header = value
          [header, values(header >> 1).map { |id| @objects.reference(id) }]
        end
      end
    end
  end
end
