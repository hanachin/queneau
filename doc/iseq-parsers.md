# When Prism and parse.y give different ISeq matches on MRI 4.1.0preview2

[日本語](iseq-parsers.ja.md) · [Queneau](../README.md) · [Measurements (Japanese)](../docs/validation.md)

On **24 December 2026** we checked 12,657 pairs of original and corrected sources from RuboCop 1.93.0’s specs. **For 77 pairs, the instruction sequences (ISeq) matched under Queneau’s comparison rules with only one of the two parsers.** For example, removing a final `return` from a method removed two instructions after `leave` with Prism. The same edit left the instructions unchanged with parse.y.

| Before and after the correction | Pairs |
| --- | ---: |
| Match with both | 4,493 |
| Match only with parse.y | 74 |
| Match only with Prism | 3 |
| Accepted by neither | 8,087 |

We compiled both versions with the same parser and checked whether the two parsers agreed on the outcome of that comparison. This count does not cover every difference between the bytecode the two compilers emit for a single source. The last row includes pairs rejected by common checks and 91 unsupported pairs.

RuboCop classified all 77 corrections as safe. Different instructions can produce the same result. The first two examples below include runtime observations. The other examples describe compiler output.

## Differences observed at runtime

### The string passed to a backtick method

This example adapts the [Layout/HeredocIndentation spec](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/heredoc_indentation_spec.rb#L148). It defines the backtick method to inspect the string it receives. No external command runs.

```ruby
class Example
  def `(text)
    [text, text.frozen?]
  end

  def run
    <<-`TEXT`
hello
world
TEXT
  end
end

p Example.new.run
```

Both `rubocop -a --only Layout/HeredocIndentation` and `queneau --parsers=prism,parse.y --only Layout/HeredocIndentation` changed `run` to the following.

```ruby
  def run
    <<~`TEXT`
      hello
      world
    TEXT
  end
```

| Command | Output before | Output after |
| --- | --- | --- |
| `ruby --parser=prism example.rb` | `["hello\nworld\n", true]` | `["hello\nworld\n", false]` |
| `ruby --parser=parse.y example.rb` | `["hello\nworld\n", true]` | `["hello\nworld\n", true]` |

The contents stayed the same. Prism changed `putobject` to `dupchilledstring` and the argument’s `frozen?` changed. With parse.y, both versions used `putobject`. With a single line of text in the heredoc, both parsers produced `true` before and after the correction.

The correction took two steps. With both parsers in the order shown above, the parse.y AST matched when `<<-` changed to `<<~`. The Prism AST matched when the indentation changed. The log reports `matched_by: "prism_ast"` for that last step. With the default Prism-only comparison, Queneau held back the first step and left the file unchanged.

### A warning when appending to a heredoc string

We added an append and a print to the [Layout/TrailingWhitespace spec](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/trailing_whitespace_spec.rb#L229). The cop’s `AllowInHeredoc` was `false`. Each `·` below represents one space.

```ruby
x = <<~EXAMPLE
  has trailing····
  no trailing
EXAMPLE
x << "!"
p x
```

With this cop alone, both `rubocop -a` and `queneau --parsers=prism,parse.y` changed the second line to `  has trailing#{'    '}`. Standard output was `"has trailing    \nno trailing\n!"` in all four runs.

| Running `ruby -W:deprecated` | Before | After |
| --- | --- | --- |
| `--parser=prism` | `dupchilledstring`, warning | `dupstring`, no warning |
| `--parser=parse.y` | `dupchilledstring`, warning | `dupchilledstring`, warning |

Ruby issued `literal string will be frozen in the future` when it executed `x << "!"`. Queneau’s `--compare=warnings` checks the warnings Prism reports at parse time. With `--parsers=prism,parse.y`, Queneau accepted the edit even with `--compare=warnings` enabled. By default Queneau held it back because both the Prism AST and Prism bytecode changed.

## Differences observed in compiler output

We compiled the original and corrected sources from the specs below without running them. The excerpts omit locations, events and unchanged instructions.

### The three pairs that matched only with Prism

One pair came from [Lint/LiteralInInterpolation](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_in_interpolation_spec.rb#L337).

```diff
-%I[this #{"interpolation"} is not significant]
+%I[this interpolation is not significant]
```

Prism emitted `duparray` and `leave` for both versions. With parse.y, the original included `dupstring "interpolation"`, `intern` and `newarray 5`. The corrected version used `duparray` and `leave`.

Two pairs came from [Style/SymbolArray](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/symbol_array_spec.rb#L336).

```diff
-%I(#{foo} #{foo}bar foo#{bar} foo)
+[:"#{foo}", :"#{foo}bar", :"foo#{bar}", :foo]

-%I(#@foo bar)
+[:"#{@foo}", :bar]
```

For the first element, Prism emitted `putobject ""` and `concatstrings 2` in both versions. With parse.y, these two instructions appeared only before the correction.

### Examples from the 74 pairs that matched only with parse.y

[Style/RedundantReturn](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L25) removed the final `return` in this method.

```diff
 def Test.func
-  return something
+  something
 end
```

| Instructions following the call to `something` | Before | After |
| --- | --- | --- |
| Prism | `leave` → `putnil` → `leave` | `leave` |
| parse.y | `leave` | `leave` |

In [Style/TernaryParentheses](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L151), the instruction names stayed the same and an operand changed.

```diff
-foo = defined?(bar) ? a : b
+foo = (defined?(bar)) ? a : b
```

Prism changed `defined func, :bar, true` to `defined func, :bar, "method"`. With parse.y, the last operand was `true` in both versions.

In [Lint/RedundantSplatExpansion](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L343), the instructions for building an array changed.

```diff
-[1, 2, *[3, 4, 5], 6, 7]
+[1, 2, 3, 4, 5, 6, 7]
```

With Prism the original included `newarray 2`, `concattoarray` and `pushtoarray 2`. The corrected version used `duparray`. With parse.y both versions used `duparray`.

[Naming/BlockForwarding](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/naming/block_forwarding_spec.rb#L299) changed the table of references to variables in enclosing scopes.

```diff
-def foo(&block)
+def foo(&)
   block_method do
-    bar(&block)
+    bar(&)
   end
 end
```

Both parsers emitted `getblockparamproxy` in the block. In MRI’s serialized [outer_variables table](https://github.com/ruby/ruby/blob/v4_1_0_preview2/compile.c#L13964), the entry for the outer parameter disappeared with Prism. With parse.y, both versions had one entry.

## Method

We used Linux x86_64, MRI 4.1.0preview2 (`30054fe83a`), built-in Ruby::Prism 2.1.0, RuboCop 1.93.0 and rubocop-ast 1.54.0. The runtime examples used `TargetRubyVersion: 4.1` and `NewCops: disable`, with no frozen string literal directive.

For each pair we compared the original and final versions independently with `--sources=iseq --parsers=prism` and `--sources=iseq --parsers=parse.y`. Queneau’s defaults ignore locations, node IDs, line trace events and local variable names, among other fields. We confirmed all 77 outcomes using `Queneau::Bytecode.capture` directly.

On the side that did not match, 60 pairs had a different sequence of instruction names, including nested ISeqs. Of the other 17, 13 had differences in operands such as strings, and four differed only in the table of references to outer variables.

```ruby
require "queneau"

before = "def Test.func\n  return something\nend\n"
after = before.sub("return ", "")

%i[prism parsey].each do |parser|
  images = [before, after].map do |source|
    Queneau::Bytecode.capture(source, "example.rb", parser: parser)
  end
  p [parser, images.first == images.last]
  [before, after].each do |source|
    puts RubyVM::InstructionSequence.public_send(:"compile_#{parser}", source).disasm
  end
end
# [:prism, false]
# [:parsey, true]
```

## Sources of the 77 pairs

The links point to the corresponding examples in RuboCop v1.93.0. Some shared examples generated several inputs at the same line.

| Cop | Prism only | parse.y only | Spec lines |
| --- | ---: | ---: | --- |
| `Layout/HeredocIndentation` | 0 | 1 | [148](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/heredoc_indentation_spec.rb#L148) |
| `Layout/LineContinuationLeadingSpace` | 0 | 4 | [152](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_continuation_leading_space_spec.rb#L152), [165](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_continuation_leading_space_spec.rb#L165), [336](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_continuation_leading_space_spec.rb#L336), [349](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_continuation_leading_space_spec.rb#L349) |
| `Layout/LineLength` | 0 | 10 | [921](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L921), [1274](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1274), [1288](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1288), [1301](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1301), [1315](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1315), [1329](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1329), [1343](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1343), [1403](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1403), [1426](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1426), [1440](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1440) |
| `Layout/RedundantLineBreak` | 0 | 1 | [342](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/redundant_line_break_spec.rb#L342) |
| `Layout/TrailingWhitespace` | 0 | 2 | [229](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/trailing_whitespace_spec.rb#L229), [270](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/trailing_whitespace_spec.rb#L270) |
| `Lint/LiteralAsCondition` | 0 | 7 | [18](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L18), [79](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L79), [95](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L95), [116](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L116), [159](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L159), [192](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L192), [207](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L207) |
| `Lint/LiteralInInterpolation` | 1 | 0 | [337](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_in_interpolation_spec.rb#L337) |
| `Lint/RedundantSplatExpansion` | 0 | 5 | [259](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L259), [343](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L343), [354](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L354), [365](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L365), [450](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L450) |
| `Lint/TripleQuotes` | 0 | 1 | [82](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/triple_quotes_spec.rb#L82) |
| `Lint/Void` | 0 | 2 | [768](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/void_spec.rb#L768), [1209](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/void_spec.rb#L1209) |
| `Naming/BlockForwarding` | 0 | 4 | [299](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/naming/block_forwarding_spec.rb#L299), [319](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/naming/block_forwarding_spec.rb#L319), [341](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/naming/block_forwarding_spec.rb#L341), [364](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/naming/block_forwarding_spec.rb#L364) |
| `Style/HashSyntax` | 0 | 1 | [211](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/hash_syntax_spec.rb#L211) |
| `Style/IfWithSemicolon` | 0 | 1 | [26](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/if_with_semicolon_spec.rb#L26) |
| `Style/OneLineConditional` | 0 | 4 | [116](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/one_line_conditional_spec.rb#L116) × 3, [284](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/one_line_conditional_spec.rb#L284) |
| `Style/ParenthesesAroundCondition` | 0 | 2 | [408](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/parentheses_around_condition_spec.rb#L408), [427](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/parentheses_around_condition_spec.rb#L427) |
| `Style/RedundantReturn` | 0 | 14 | [25](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L25), [40](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L40), [181](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L181), [239](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L239), [260](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L260) × 2, [287](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L287), [302](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L302), [317](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L317), [336](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L336), [355](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L355), [371](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L371), [387](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L387), [444](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L444) |
| `Style/SymbolArray` | 2 | 0 | [336](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/symbol_array_spec.rb#L336), [347](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/symbol_array_spec.rb#L347) |
| `Style/TernaryParentheses` | 0 | 15 | [118](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L118), [151](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L151), [162](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L162), [173](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L173), [184](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L184), [273](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L273), [318](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L318), [533](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L533), [800](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L800), [811](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L811), [822](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L822), [857](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L857), [970](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L970), [981](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L981), [992](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L992) |
