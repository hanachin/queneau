# frozen_string_literal: true

module Queneau
  module Lean
    # Fixed examples shared by the control checks.
    module Probes
      BLOCK_PROBE = 'def check(x); if x; return 42 if x&.respond_to?(audit { x = nil; :itself }); end; 0; end'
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
      PAIRS = {
        'preserved-stack' => ['def f(x); y = x ? false : 1; y&.name; end',
                              'def f(x); y = x ? false : 1; y.name; end', 'preserved-stack'],
        'returns' => ['def f(x); x.a&.b; end', 'def f(x); x.a.b; end', 'non-nil:a'],
        'exception-construction' => ['raise ArgumentError.new("a")', 'raise ArgumentError, "a"'],
        'numeric-predicates' => ['def f(x); x == 0; end', 'def f(x); x.zero?; end',
                                 'numeric-predicates', 'number:x'],
        'file-number' => ['def f(n); n % 2 == 0; end', 'def f(n); (n % 2).zero?; end',
                          'file-number:probe.rb:%'],
        'block-number' => ['def check(xs); xs.each { |n| n == 0 }; end',
                           'def check(xs); xs.each { |n| n.zero? }; end',
                           'numeric-predicates', 'block-number:probe.rb:check:xs.each:1:n'],
        'string-concatenation' => ['def f(x); "a" + x; end', "def f(x); \"a\#{x}\"; end", 'utf8:x'],
        'program-name-alias' => ['p $0', 'p $PROGRAM_NAME', 'program-name-alias'],
        'integer-order' => ['def f(x); 12 <= x; end', 'def f(x); x >= 12; end', 'integer-order:x'],
        'global-alias' => ['p $!', 'p $ERROR_INFO', 'global-alias:$!:$ERROR_INFO'],
        'hash-key-alias' => ['def f(x); x.has_key?(:a); end', 'def f(x); x.key?(:a); end'],
        'literal-interpolation' => ["def f(x); \"\#{x}/\#{42}\"; end",
                                    "def f(x); \"\#{x}/42\"; end", 'literal-interpolation'],
        'closed-captures' => ['def f(c); if c; x = 1; else; x = 2; end; x; end',
                              'def f(c); x = if c; 1; else; 2; end; x; end',
                              'unobserved-forward-jumps', 'closed-captures'],
        'closed-branch' => ['def f; if source; x = source; else; x = 2; end; end',
                            'def f; x = source || 2; end',
                            'unobserved-branch-polls', 'closed-captures', 'pure:source'],
        'stable-read' => ['if flag; amount + 1; else; amount + 2; end', 'amount + (if flag; 1; else; 2; end)',
                          'stable-read:amount', 'unobserved-branch-polls', 'unobserved-forward-jumps'],
        'nil-result' => ['def f(x); if x&.respond_to?(:work); 1; else; 2; end; end',
                         'def f(x); if x.respond_to?(:work); 1; else; 2; end; end',
                         'unobserved-branch-polls', 'nil-result:respond_to?/sym/work:false'],
        'boolean-result' => ['def f(x); x.ready? ? true : false; end', 'def f(x); x.ready?; end',
                             'boolean:ready?', 'unobserved-branch-polls'],
        'unobserved-branch-polls' => ['def f(x); x.ready || fallback; end', 'def f(x); x.ready; end',
                                      'truthy:ready', 'unobserved-branch-polls'],
        'unobserved-forward-jumps' => ['def f(c,x); if c; x = 1; else; x = 2; end; end',
                                       'def f(c,x); x = if c; 1; else; 2; end; end', 'unobserved-forward-jumps'],
        'array-index' => ['def f(x); x[0...x.size - 2]; end', 'def f(x); x[0...-2]; end', 'array-index'],
        'endless-slice' => ['def f(x,i); x[i..-1]; end', 'def f(x,i); x[i..]; end'],
        'boolean-negation' => ['def f(x); !!!x; end', 'def f(x); !x; end', 'boolean-negation'],
        'conversion-guards' => ["'x'.to_s", "'x'", 'string-conversion'],
        'return-guards' => ['source&.work', 'source.work', 'non-nil:source'],
        'identity' => ['42.to_i', '42', 'identity:Integer:to_i'],
        'repeated-read' => ['def f(x); x && x.f; end', 'def f(x); x&.f; end', 'non-false:local:x'],
        'method-alias' => ['1.days', '1.day', 'method-alias:Integer:day:days'],
        'nil-comparison' => ['def f(x); x == nil; end', 'def f(x); x.nil?; end', 'nil-comparison'],
        'yield-guards' => ['xs.map { |x| x && x.foo }', 'xs.map { |x| x&.foo }',
                           'sync-yield:map', 'yield-non-false:map:x'],
        'block-guards' => [BLOCK_PROBE, BLOCK_PROBE.sub('&.', '.').freeze, 'sync-yield:audit'],
        'sync-yield' => [YIELD_PROBE, YIELD_PROBE.sub('x && x.', 'x&.').freeze,
                         'sync-yield:visit', 'yield-non-false:visit:x'],
        'combined' => ['x.has_key?($0)', 'x.key?($PROGRAM_NAME)', 'program-name-alias', 'hash-key-alias'],
        'scoped-polls' => ['def f(x); x.run if x; end; def g(xs); n = xs.length; n == 0; end',
                           'def f(x); x&.run; end; def g(xs); n = xs.length; n.zero?; end',
                           'unobserved-branch-polls', 'non-false:local:x', 'numeric-predicates'],
        'composed-move' => ['def f(x); a,b = x,nil; [a,b]; end; def g(n); n == 0; end',
                            'def f(x); a = x; b = nil; [a,b]; end; def g(n); n.zero?; end',
                            'numeric-predicates', 'number:n'],
        'composed-body' => ['def f(xs); n = xs.length; return n == 0; end',
                            'def f(xs); n = xs.length; n.zero?; end', 'numeric-predicates'],
        'composed' => ['def f(a,b); return a,b; end; def g(xs); n = xs.length; n == 0; end',
                       'def f(a,b); [a,b]; end; def g(xs); n = xs.length; n.zero?; end', 'numeric-predicates']
      }.transform_values(&:freeze).freeze
    end

    # Compile a positive and a negative example before trusting a checker
    # with a requested law. Extra arguments belong only to this probe.
    module Controls
      include Probes

      private

      def probe_requested!
        (@extra - [Checker::COMPOSED]).each do |flag|
          flag == Checker::STRING_CONVERSION ? probe_string_conversion! : probe_law!(flag)
        end
        probe_number_scope!('file-number') if @args.grep(Assumptions::FILE_NUMBER).any?
        probe_number_scope!('block-number') if @args.grep(Assumptions::BLOCK_NUMBER).any?
        probe_captures! if @args.include?(Assumptions::CAPTURES)
        probe_branch_polls! if @args.include?('unobserved-branch-polls')
      end

      # This fallback also needs guards in the source list. Probe it
      # only when a comparison or explanation actually needs the route.
      def probe_composed!
        return if @composed_probed

        probe_law!(Checker::COMPOSED)
        probe_law!(Checker::COMPOSED, 'composed-body')
        probe_law!(Checker::COMPOSED, 'composed-move')
        @composed_probed = true
      end

      def probe_branch_polls!
        probe_law!(Checker::COMBINED, 'unobserved-branch-polls')
        probe_law!(Checker::COMBINED, 'scoped-polls') if @args.include?('numeric-predicates')
        probe_law!(Checker::COMBINED, 'stable-read') if @args.any? { |arg| arg.start_with?('stable-read:') }
        probe_law!(Checker::COMBINED, 'nil-result') if @args.grep(Assumptions::NIL_RESULT).any?
        probe_law!(Checker::COMBINED, 'boolean-result') if @args.any? { |arg| arg.start_with?('boolean:') }
      end

      def probe_number_scope!(law)
        flag = Assumptions::MODES.fetch('numeric-predicates')
        probe_law!(flag, law)
        before, after, *args = PAIRS.fetch(law)
        pair = [before, after].map { |s| Binary.compile(s, 'other.rb', specialized_instruction: false) }
        raise Error, "Lean checker accepted #{law} in another file" if query(*pair, flag, args)
        return unless law == 'file-number'

        size = ['def f(xs); xs.size == 0; end', 'def f(xs); xs.size.zero?; end']
        pair = size.map { |s| Binary.compile(s, 'probe.rb', specialized_instruction: false) }
        raise Error, 'Lean checker assumed a numeric size without permission' if query(*pair, flag, args)
      end

      def probe_string_conversion!
        a, b, c, d = ["'x'.to_s", "'x'", 'x.to_s&.strip', 'x.to_s.strip'].map { |s| Binary.compile(s, 'probe.rb') }
        return if query(a, b, Checker::STRING_CONVERSION) == 1 && query(c, d, Checker::STRING_CONVERSION) == 1 &&
                  !query(a, d, Checker::STRING_CONVERSION)

        raise Error, 'Lean checker failed string-conversion controls'
      end

      def probe_captures!
        flag = Assumptions::MODES.fetch('unobserved-forward-jumps')
        flag, law = @extra.include?(flag) ? [flag, 'closed-captures'] : [Checker::COMBINED, 'closed-branch']
        probe_law!(flag, law)
        before, after, *args = PAIRS.fetch(law)
        captured = [before, after].map do |source|
          Binary.compile(source.sub(/(?:; x)?; end\z/, '; -> { x }; end'), 'probe.rb', specialized_instruction: false)
        end
        raise Error, 'Lean checker accepted a captured reassignment' if query(*captured, flag, args)
      end

      def probe_law!(flag, law = Checker::KINDS.fetch(flag))
        before, after, *args = PAIRS.fetch(law)
        options = generic_instructions?(flag) ? { specialized_instruction: false } : {}
        a, b, c = [before, after, "#{after}; other"].map { |s| Binary.compile(s, 'probe.rb', **options) }
        probe_sync!(a, b) if flag == Checker::BLOCK_GUARDS
        probe_required!(flag, args, a, b, law)
        expected = %w[composed composed-move scoped-polls].include?(law) ? 2 : 1
        return if query(a, b, flag, args) == expected && !query(a, c, flag, args)

        raise Error, "Lean checker failed #{law} controls"
      end

      def probe_sync!(before, after)
        [[], ['sync-yield:other']].each do |args|
          next unless query(before, after, Checker::BLOCK_GUARDS, args)

          raise Error, 'Lean checker accepted a block without its synchronous contract'
        end
      end

      def probe_required!(flag, args, before, after, law)
        paired = [Assumptions::SYNC_YIELD, Checker::YIELD_GUARDS, Checker::COMBINED, Checker::COMPOSED].include?(flag)
        paired ||= args.include?(Assumptions::CAPTURES)
        return unless paired && args.any? { |arg| query(before, after, flag, args - [arg]) }

        raise Error, "Lean checker accepted an incomplete #{law} contract"
      end
    end
  end
end
