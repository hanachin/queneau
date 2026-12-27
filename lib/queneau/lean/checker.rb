# frozen_string_literal: true

module Queneau
  module Lean
    # One persistent process. Each numbered request contains a short ASCII
    # header followed by two length-delimited strings from ISeq#to_binary.
    class Checker
      STRING_CONVERSION = 16
      COMBINED = 4096
      KINDS = { 4 => 'flow', 8 => 'guards', COMBINED => 'combined' }.merge(Assumptions::MODES.invert).freeze
      YIELD_PROBE = <<~RUBY
        # frozen_string_literal: true
        def check
          result = visit do |x, arg|
            begin
              v = x && x.ok?
              if v
                raise ArgumentError.new("bad: " + arg)
              else
                nil
              end
            rescue ArgumentError
              retry if recover
            ensure
              cleanup
            end
          end
          finish(result)
        end
      RUBY
      CONTROLS = {
        32 => ['def f(x); x.a&.b; end', 'def f(x); x.a.b; end', 'non-nil:a'],
        64 => ['raise ArgumentError.new("a")', 'raise ArgumentError, "a"'],
        128 => ['def f(x); x == 0; end', 'def f(x); x.zero?; end', 'number:x'],
        256 => ['def f(x); "a" + x; end', "def f(x); \"a\#{x}\"; end", 'utf8:x'],
        512 => ['p $0', 'p $PROGRAM_NAME'],
        1024 => ['def f(x); x.has_key?(:a); end', 'def f(x); x.key?(:a); end'],
        2048 => ['def f(x,i); x[i..-1]; end', 'def f(x,i); x[i..]; end'],
        Assumptions::SYNC_YIELD => [YIELD_PROBE, YIELD_PROBE.sub('x && x.', 'x&.').freeze,
                                    'sync-yield:visit', 'yield-non-false:visit:x'],
        COMBINED => ['x.has_key?($0)', 'x.key?($PROGRAM_NAME)', 'program-name-alias', 'hash-key-alias']
      }.transform_values(&:freeze).freeze

      def initialize(binary, timeout: 30, assume: [])
        @args = assume.flat_map { |value| Assumptions.parse(value) }
        @extra = Assumptions.modes(@args)
        @extra << COMBINED if (@extra - [Assumptions::SYNC_YIELD]).size > 1
        @timeout = timeout
        @sequence = @checks = @changed = 0
        @input, @output, @process = Open3.popen2([binary, 'flow-check'], '--ibf', pgroup: true)
        @input.binmode.timeout = @output.binmode.timeout = timeout
        probe!
        @extra.each { |flag| flag == STRING_CONVERSION ? probe_string_conversion! : probe_law!(flag) }
      rescue StandardError
        close
        raise
      end

      def compare(packet)
        generic = nil
        modes_for(packet).each do |flags|
          left, right = flags >= 64 ? (generic ||= yield) : [packet.before, packet.after]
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

      def probe_law!(flag)
        before, after, *args = CONTROLS.fetch(flag)
        options = flag >= 64 ? { specialized_instruction: false } : {}
        a, b, c = [before, after, "#{after}; other"].map { |s| Binary.compile(s, 'probe.rb', **options) }
        if flag == Assumptions::SYNC_YIELD && args.any? { |arg| query(a, b, flag, [arg]) }
          raise Error, 'Lean checker accepted an incomplete sync-yield contract'
        end
        return if query(a, b, flag, args) == 1 && !query(a, c, flag, args)

        raise Error, "Lean checker failed #{KINDS.fetch(flag)} controls"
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
