# frozen_string_literal: true

module Queneau
  module Bytecode
    # Decode one pair of graphs per changed ISeq index. An unsupported
    # record or mismatched table rules out the whole comparison.
    module ControlFlow
      class Unsupported < StandardError; end

      def self.decode(before, after, cycles: true)
        left, objects = before
        right, other = after
        return :iseq_count unless left.size == right.size
        return :objects unless objects == other

        pairs = {}
        left.zip(right).each_with_index do |(a, b), index|
          next if a == b

          pairs[index] = [record(a, cycles), record(b, cycles)]
        end
        return :frame unless pairs.values.all? { |a, b| a.first == b.first }

        pairs.transform_values { |a, b| [a.last, b.last] }
      rescue Unsupported
        :unsupported
      end

      def self.record(data, cycles)
        meta, code, params, ids, tables = data
        # Keep all frame fields except code size and call count, checked below.
        raise Unsupported unless meta[4].zero? && tables[2].empty? && params.first.empty?

        frame = [meta[0].first, meta[1..6], meta.last.drop(1), params, ids, tables.values_at(0, 1, 2, 4, 5)]
        nodes = Decoder.new(code, tables[3]).read(meta[0].last, meta.last.first, cycles: cycles)
        [frame, nodes]
      end
      private_class_method :record

      # Bytecode::Code omits CALLDATA slots. Like ibf_load_code, consume
      # them in instruction order, preserving flags, arity and keywords.
      class Decoder
        # No implicit control transfers, nested ISeq operands, or once slots.
        STRAIGHT = %w[putself putnil putobject putobject_INT2FIX_0_ putobject_INT2FIX_1_
                      getlocal getlocal_WC_0 getlocal_WC_1 setlocal setlocal_WC_0 setlocal_WC_1
                      getinstancevariable getglobal getspecial opt_getconstant_path
                      pop dup swap topn adjuststack duparray duphash newarray newhash newrange
                      objtostring anytostring concatstrings
                      dupstring dupchilledstring checkmatch opt_send_without_block opt_eq opt_aref
                      opt_length opt_plus opt_and opt_minus opt_mult opt_mod opt_le opt_lt opt_gt
                      opt_ge opt_empty_p opt_or opt_nil_p opt_not opt_size opt_ltlt opt_regexpmatch2
                      opt_reverse opt_newarray_send opt_succ].freeze

        def initialize(code, calls)
          @code = code.each
          @calls = calls.each
          @count = 0
          @pc = 0
        end

        def read(size, count, cycles:)
          graph = {}
          while @pc < size
            position = @pc
            graph[position] = instruction
          end
          raise Unsupported unless @pc == size && @count == count && exhausted?(@calls) && exhausted?(@code)

          check_edges(graph, cycles)
          graph
        rescue StopIteration
          raise Unsupported
        end

        private

        def check_edges(graph, cycles)
          graph.each do |pc, (_, edges)|
            raise Unsupported unless edges.all? { |dst| graph.key?(dst) && (cycles || dst > pc) }
          end
        end

        def exhausted?(stream)
          stream.peek
          false
        rescue StopIteration
          true
        end

        def instruction
          name = RubyVM::INSTRUCTION_NAMES.fetch(@code.next)
          event = @code.next
          types = Code::OPERANDS.fetch(name)
          @pc += 1 + types.length
          label = [name, event]
          return [label, []] if name == 'leave'
          return [label, branch(name)] if %w[jump branchif branchunless branchnil].include?(name)

          raise Unsupported unless STRAIGHT.include?(name)

          types.each_char { |type| label << (type == 'C' ? call : @code.next) }
          [label, [@pc]]
        end

        def branch(name)
          # ibf_dump_code writes the signed displacement as an unsigned VALUE.
          # The base is the PC just past the branch and its operand.
          offset = [@code.next].pack('J').unpack1('j')
          dst = @pc + offset
          name == 'jump' ? [dst] : [dst, @pc]
        end

        def call
          @count += 1
          mid = @calls.next
          raise Unsupported if mid.zero?

          [mid, @calls.next, @calls.next, Array.new(@calls.next) { @calls.next }]
        end
      end
    end
  end
end
