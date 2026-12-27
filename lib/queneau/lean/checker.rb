# frozen_string_literal: true

require_relative 'controls'

module Queneau
  module Lean
    # One persistent process. Each numbered request contains a short ASCII
    # header followed by two length-delimited strings from ISeq#to_binary.
    class Checker
      STRING_CONVERSION = 16
      RETURNS = 32
      COMBINED = 4096
      YIELD_GUARDS = 16_384
      RETURN_GUARDS = 524_288
      CONVERSION_GUARDS = 1_048_576
      KINDS = { 4 => 'flow', 8 => 'guards', COMBINED => 'combined',
                YIELD_GUARDS => 'yield-guards', RETURN_GUARDS => 'return-guards',
                CONVERSION_GUARDS => 'conversion-guards' }
              .merge(Assumptions::MODES.invert).freeze

      def initialize(binary, timeout: 30, assume: [])
        @args = assume.flat_map { |value| Assumptions.parse(value) }
        @extra = additional_checks
        @timeout = timeout
        @sequence = @checks = @changed = 0
        @input, @output, @process = Open3.popen2([binary, 'flow-check'], '--ibf', pgroup: true)
        @input.binmode.timeout = @output.binmode.timeout = timeout
        probe!
        @extra.each { |flag| flag == STRING_CONVERSION ? probe_string_conversion! : probe_law!(flag) }
        if @args.include?('unobserved-branch-polls')
          probe_law!(COMBINED, 'unobserved-branch-polls')
          probe_law!(COMBINED, 'boolean-result') if @args.any? { |arg| arg.start_with?('boolean:') }
        end
      rescue StandardError
        close
        raise
      end

      def compare(packet)
        generic = nil
        modes_for(packet).each do |flags|
          left, right = generic_instructions?(flags) ? (generic ||= yield) : [packet.before, packet.after]
          @checks += 1
          changed = query(left, right, flags)
          next unless changed

          @changed += changed
          source = changed.zero? ? packet.sources.first : KINDS.fetch(flags).tr('-', '_')
          return Verifier::Result.new(nil, "prism_#{source}")
        end
        reason = packet.sources.include?('iseq') ? 'ISeq' : packet.sources.find { |s| s != 'ast' }
        Verifier::Result.new(reason, nil)
      end

      def stats
        { lean_checks: @checks, lean_changed_iseqs: @changed }
      end

      def finish!
        return if @finished

        @input.close
        raise Error, 'Lean checker shutdown timed out' unless @process.join(@timeout)
        raise Error, 'Lean checker exited unsuccessfully' unless @process.value.success?
        raise Error, 'unexpected trailing Lean output' unless @output.eof?

        @finished = true
      end

      def close
        return unless @process

        @input.close
        @output.close
        return if @process.join(0.1)

        Process.kill('KILL', -@process.pid)
        @process.join
      rescue Errno::ESRCH
        @process.join
      end

      private

      def additional_checks
        checks = Assumptions.modes(@args)
        # A branch poll is removable only together with a proof of
        # which edge is taken. It has no stand-alone wire operation.
        projected = checks.delete(Assumptions::BRANCH_POLLS)
        checks << COMBINED if projected || (checks - [Assumptions::SYNC_YIELD]).size > 1
        # Prefer proofs that link every changed region to the surrounding
        # frames. The specialized single-record checks remain fallbacks.
        checks.insert(checks.index(RETURNS), RETURN_GUARDS) if checks.include?(RETURNS)
        checks.insert(checks.index(STRING_CONVERSION), CONVERSION_GUARDS) if checks.include?(STRING_CONVERSION)
        checks.unshift(YIELD_GUARDS) if checks.include?(Assumptions::SYNC_YIELD)
        checks
      end

      def generic_instructions?(flag)
        flag >= 64 && flag != YIELD_GUARDS
      end

      def modes_for(packet)
        modes = [packet.flags].compact
        modes << 8 if packet.flags == 4 && packet.sources.include?('guards')
        modes | @extra
      end

      def probe!
        version, *names = reply(4096).split
        expected = RubyVM::INSTRUCTION_NAMES.take_while { |name| !name.start_with?('trace_') }
        unless version == 'ibf-v1' && !names.empty? && names == expected
          raise Error, 'Lean checker protocol or MRI opcode table mismatch'
        end

        a, b, c, d = ['return 1', '1', '2', ' 1'].map { |s| Binary.compile("def f; #{s}; end", 'probe.rb') }
        raise Error, 'Lean checker failed positive control' unless query(b, d, 0)&.zero?
        raise Error, 'Lean checker failed negative control' if query(b, c, 4)
        raise Error, 'Lean checker failed flow control' unless query(a, b, 4) == 1
      end

      def probe_string_conversion!
        a, b, c, d = ["'x'.to_s", "'x'", 'x.to_s&.strip', 'x.to_s.strip'].map { |s| Binary.compile(s, 'probe.rb') }
        return if query(a, b, STRING_CONVERSION) == 1 && query(c, d, STRING_CONVERSION) == 1 &&
                  !query(a, d, STRING_CONVERSION)

        raise Error, 'Lean checker failed string-conversion controls'
      end

      def probe_law!(flag, law = KINDS.fetch(flag))
        before, after, *args = Controls::PAIRS.fetch(law)
        options = generic_instructions?(flag) ? { specialized_instruction: false } : {}
        a, b, c = [before, after, "#{after}; other"].map { |s| Binary.compile(s, 'probe.rb', **options) }
        paired = [Assumptions::SYNC_YIELD, YIELD_GUARDS, COMBINED].include?(flag) && args.size > 1
        if paired && args.any? { |arg| query(a, b, flag, [arg]) }
          raise Error, "Lean checker accepted an incomplete #{law} contract"
        end
        return if query(a, b, flag, args) == 1 && !query(a, c, flag, args)

        raise Error, "Lean checker failed #{law} controls"
      end

      def reply(limit)
        line = @output.gets(limit)
        raise Error, 'missing or invalid Lean checker reply' unless line&.end_with?("\n")

        line.chomp
      rescue IO::TimeoutError
        raise Error, 'Lean checker timed out'
      end

      def query(left, right, flags, args = @args)
        raise Error, 'unrequested Lean assumption' if flags >= 16 && !@extra.include?(flags)

        id = @sequence += 1
        header = [id, flags, left.bytes.bytesize, left.stamp, right.bytes.bytesize, right.stamp]
        header.concat(args) if flags >= 32
        @input.write("#{header.join(' ')}\n", left.bytes, right.bytes)
        parse_reply(id, flags, reply(128))
      rescue IO::TimeoutError
        raise Error, 'Lean checker timed out'
      rescue SystemCallError, IOError => e
        raise Error, "Lean checker failed: #{e.message}"
      end

      def parse_reply(id, flags, response)
        return 0 if response == "#{id}:iseq:0" && flags < STRING_CONVERSION

        case response
        when "#{id}:no" then nil
        when /\A#{id}:([a-z-]+):([1-9]\d*)\z/
          kind, count = Regexp.last_match.captures
          single = [STRING_CONVERSION, Assumptions::SYNC_YIELD].include?(flags)
          raise Error, "unexpected Lean checker #{kind} reply" unless kind == KINDS[flags] && (!single || count == '1')

          count.to_i
        when /\A#{id}:error:(\w+)\z/ then raise Error, "Lean checker rejected IBF: #{Regexp.last_match(1)}"
        else raise Error, 'missing or invalid Lean checker reply'
        end
      end
    end
  end
end
