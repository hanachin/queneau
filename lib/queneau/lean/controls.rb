# frozen_string_literal: true

module Queneau
  module Lean
    # Compile a positive and a negative example before trusting a checker
    # with a requested law. Extra arguments belong only to this probe.
    module Controls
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
        'returns' => ['def f(x); x.a&.b; end', 'def f(x); x.a.b; end', 'non-nil:a'],
        'exception-construction' => ['raise ArgumentError.new("a")', 'raise ArgumentError, "a"'],
        'numeric-predicates' => ['def f(x); x == 0; end', 'def f(x); x.zero?; end', 'number:x'],
        'string-concatenation' => ['def f(x); "a" + x; end', "def f(x); \"a\#{x}\"; end", 'utf8:x'],
        'program-name-alias' => ['p $0', 'p $PROGRAM_NAME', 'program-name-alias'],
        'integer-order' => ['def f(x); 12 <= x; end', 'def f(x); x >= 12; end', 'integer-order:x'],
        'global-alias' => ['p $!', 'p $ERROR_INFO', 'global-alias:$!:$ERROR_INFO'],
        'hash-key-alias' => ['def f(x); x.has_key?(:a); end', 'def f(x); x.key?(:a); end'],
        'literal-interpolation' => ["def f(x); \"\#{x}/\#{42}\"; end",
                                    "def f(x); \"\#{x}/42\"; end", 'literal-interpolation'],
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
        'sync-yield' => [YIELD_PROBE, YIELD_PROBE.sub('x && x.', 'x&.').freeze,
                         'sync-yield:visit', 'yield-non-false:visit:x'],
        'combined' => ['x.has_key?($0)', 'x.key?($PROGRAM_NAME)', 'program-name-alias', 'hash-key-alias']
      }.transform_values(&:freeze).freeze
    end
  end
end
