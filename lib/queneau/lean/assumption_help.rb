# frozen_string_literal: true

module Queneau
  module Lean
    # Descriptions of the contracts shown in --help.
    module Assumptions
      HELP = ['string-conversion: to_s returns String and is identity on plain strings',
              'exception-construction: standard raise and exception protocol (extend with exception:Class)',
              'non-false:method, non-nil:method, truthy:method: normal return of a call with no arguments or block',
              'boolean:method: a normal call returns exactly true or false. The call can raise or have effects',
              '  use method/2 for two positional arguments, method/0/block or method/2/block with a literal block',
              '  use method/0/blockarg for an explicit & argument, +/1 for a binary operator',
              'sync-yield:method: synchronous, non-escaping block calls with no reentry or interception of exits',
              'yield-non-false:method:param or yield-truthy:method:param: on every entry, including retry and redo',
              'numeric-predicates: ordinary numeric comparisons (extend with number:NAME)',
              'integer-order:NAME: an integer operand compared with a literal uses ordinary integer order',
              'string-concatenation: ordinary concatenation (extend with utf8:NAME or string:NAME)',
              'global-alias:$NAME:$OTHER: both names select the same global at every read',
              'program-name-alias: $0 and $PROGRAM_NAME read the same global',
              'hash-key-alias: has_key? and key? call the same Hash implementation',
              'literal-interpolation: ordinary constant formatting with private temporaries and compatible strings',
              'unobserved-branch-polls: unmatched conditional polls are silent',
              '  paired polls deliver the same interrupt independently of a duplicate test operand',
              'unobserved-forward-jumps: unmatched forward jumps never deliver interrupts or change state',
              '  their extra interrupt checks may be omitted from the observed history',
              'nil-result:method:false or nil-result:method/sym/name:false: on nil, a silent call returns false',
              '  use true or nil for other exact results. Requires unobserved-branch-polls.',
              'stable-read:NAME: a silent, total read gives the same object across the condition',
              '  use a getter, local:name, @name, @@name, $name or const:NAME. Requires unobserved-branch-polls.',
              'closed-captures: only captures in this file can expose local reassignment to Proc sharing',
              '  requires unobserved-forward-jumps or unobserved-branch-polls',
              'array-index: ordinary Array indexing with stable length and unobservable offset calculations',
              '  extra receiver reads require pure:NAME. Reject offsets that differ for any array length.',
              'endless-slice: ordinary Array or String slicing from an integer index',
              'boolean-negation: ! is pure and returns the boolean inverse of Ruby truthiness',
              'nil-comparison: nil?, == nil, === nil and != nil are pure boolean tests for nil',
              'method-alias:CLASS:NAME:NAME: same dispatch independent of the called name',
              '  for Integer, Float, String or Array literal receivers',
              'identity:CLASS:METHOD: on that exact class, a zero-argument send has no effects or polls',
              '  and returns its receiver. It cannot raise. TrueClass, FalseClass and NilClass are excluded.',
              'returns:METHOD:CLASS: a successful blockless positional call returns that exact class',
              '  returns:Hash.new/1:Hash requires the exact spelling Hash and one positional argument',
              '  returns:::Hash.new/1:Hash applies to ::Hash. Constant paths may resolve to other objects at runtime',
              '  use /0/block for a literal block or /0/kw/name for a single keyword and no positional arguments',
              '  returns:Integer/1/kw/exception=true:Integer also checks a literal true (false and nil work too)',
              'pure:NAME: a repeated read returns the same value without effects',
              '  use pure:fetch/1 or pure:[]/1 for blockless calls. Each nested call needs its own declaration',
              'unobserved-repeat:NAME: after a truthy result, a second call on self returns the same value',
              '  with no further effects. Both read contracts exclude observable polls inside the repeated call.',
              '  combine with non-false:NAME or truthy:NAME. A pure read also accepts non-nil:NAME',
              '  names include foo, @foo, @@foo, $FOO, const:Foo::Bar and (for results only) local:x'].freeze
    end
  end
end
