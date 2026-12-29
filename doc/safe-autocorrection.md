# What changed after `rubocop -a` in RuboCop 1.93.0

[日本語](safe-autocorrection.ja.md) · [Queneau](../README.md) · [Rechecking the 62 examples with Lean (Japanese)](evidence-progress.ja.md)

This record covers **62 examples across 35 RuboCop core cops**. With default settings, Queneau held back 50 edits, accepted 11 and skipped one file. See also [the RSpec and Rails results](extensions.md).

A separate [study of `optparse.rb` (Japanese)](stdlib-observations.ja.md#optparserb-で多重代入の値を返すブロック) found that splitting a parallel assignment changed a block’s return value. At another site, [a line hook could change a value between assignments (Japanese)](stdlib-observations.ja.md#optparserb-の補完中に代入の途中を観測する). The 62 examples above exclude both observations.

[Additional experiments with released gems](#additional-experiments-with-released-gems) cover reads during initialization and exceptions at method return.

We ran `rubocop -a` on **34 examples across 23 cops** on **24 December 2026**. RuboCop reported each correction as safe. In one example, a method modified an array before forwarding its arguments. The next method received `[1]` before the correction and `[1, 2]` afterwards.

These are selected examples, including deliberately unusual uses of Ruby. They describe the versions and settings below. They give no estimate of how often a change affects an application. The last section covers diagnostics and documentation separately from program results.

| Examples from 24 December | What changed | Count |
| --- | --- | ---: |
| [Calls and arguments](#calls-and-arguments) | Values, exceptions and method calls | 10 |
| [Name collisions](#name-collisions) | Which value a name refers to, or which key a hash contains | 8 |
| [Dynamic lookup](#dynamic-lookup) | Names visible to `eval`, `binding` and reflection | 6 |
| [Source text](#source-text) | Line numbers, file offsets, literals, syntax and comments | 6 |
| [Tool output](#tool-output) | Traces, coverage, diagnostic messages and RDoc pages | 4 |

| Further checks | Count |
| --- | ---: |
| [Additional examples from 26 December](#six-additional-examples) | 6 |
| [Overridden predicates](#overriding-predicates-and-negation) | 3 |
| [Nested conditions](#nested-conditions) and [operator results](#operator-results) | 4 |
| [Conditional results](#the-value-of-a-conditional) and [repeated calls](#a-repeated-call) | 2 |
| [Constant lookup and return types](#constant-lookup-and-return-types) | 3 |
| [Method lookup](#refinements-and-to_s) and [frozen strings](#interpolation-and-frozen-strings) | 2 |
| [Array and hash interpolation](#arrays-of-symbols-and-hashes-in-interpolation) | 3 |
| [Sharing a Proc](#sharing-a-proc) | 2 |
| [Test and read order](#when-the-test-changes-what-an-assignment-reads) | 3 |

## How we reproduced the results

We used MRI 4.1.0preview2 (`30054fe83a`, Prism, x86_64 Linux), RuboCop 1.93.0, rubocop-ast 1.54.0 and Prism 2.1.0. Each example started in a fresh directory with a separate UTF-8 file named `example.rb`, LF line endings and this `.rubocop.yml`.

```yaml
AllCops:
  TargetRubyVersion: 4.1
  NewCops: enable
```

Each Ruby block shows the original file. We ran one cop at a time, in a separate process for each execution. The commands below use a bundle with the versions listed above, selected via `BUNDLE_GEMFILE`. The first example used these commands.

```sh
ruby example.rb
bundle exec rubocop -a --only Style/ArgumentsForwarding --format json --cache false example.rb
ruby example.rb
```

For the other examples we replaced `Style/ArgumentsForwarding` with the cop named in the heading. Additional settings and measurement commands appear alongside the relevant examples. For reports that depend on line numbers, the first line inside the code block is line 1.

[RuboCop’s guide for this version](https://github.com/rubocop/rubocop/blob/v1.93.0/docs/modules/ROOT/pages/usage/autocorrect.adoc#safe-vs-unsafe) distinguishes the safety of an offense detection (`Safe`) from that of its correction (`SafeAutoCorrect`). We included an edit only when the JSON report from `-a` recorded both `corrected: true` and `correction.safe: true`. A cop’s activation is a separate setting. For example, [the configuration for this version](https://github.com/rubocop/rubocop/blob/v1.93.0/config/default.yml) marks `Style/ArgumentsForwarding` as pending.

We also ran `queneau --diff --only COP example.rb` on each original file in the first set. With its default comparisons, the Queneau development build held back 22 of these 34 examples, accepted 11 and skipped one file containing `__END__`. Queneau compares bytecode, syntax trees and comments. The results below come from running the examples separately.

## Additional experiments with released gems

On 29 December 2026 we ran `rubocop -a --only COP` on copies of the released files in the environment above. The JSON report marked each edit below with `corrected: true` and `correction.safe: true`. We supplied arguments and hooks that make the difference observable. We did not measure how often those conditions arise in applications. These experiments are separate from the 62 examples.

### Reading the target of a parallel assignment

In ast 2.4.3, `Style/ParallelAssignment` split `@type, @children = type.to_sym, children.to_a.freeze` into two statements at line 73 of `lib/ast/node.rb`. Here `to_a` reads the type of the node during initialization.

```ruby
node = AST::Node.allocate
children = Object.new
children.define_singleton_method(:to_a) { [node.type] }
node.send(:initialize, :call, children)
p [node.type, node.children]
```

The original printed `[:call, [nil]]`. The edited version printed `[:call, [:call]]`. With two statements, `@type` already holds `:call` when `children.to_a` runs.

In benchmark 0.5.0, `label.to_s` can read `real` during the initialization of a `Benchmark::Tms` at line 457 of `lib/benchmark.rb`. The method returns a string in both versions.

```ruby
times = Benchmark::Tms.allocate
label = Object.new
label.define_singleton_method(:to_s) { times.real.inspect }
times.send(:initialize, 1, 2, 3, 4, 5, label)
p [times.real, times.label]
```

The output changed from `[5, "nil"]` to `[5, "5"]`. The cop edited four locations in this file. Applying only the correction at line 457 produced the same difference.

### Raising an exception at a return event

In resolv-replace 0.2.0, `Style/RedundantReturn` removed `return` from `return Resolv.getaddress(host).to_s` at line 12 of `lib/resolv-replace.rb`. We made `Resolv.getaddress` return its argument to avoid a network lookup. Normally, both versions of `IPSocket.getaddress('127.0.0.1')` returned the same string.

We used `TracePoint.new(:return)` to raise `Resolv::ResolvError` only at the first return from `IPSocket.getaddress`. The caller caught `SocketError` before the edit and `Resolv::ResolvError` afterwards. This is another instance of [a return moving outside a protected region](#an-exception-at-method-return).

Queneau held all three edits with its defaults and with `--lean --sources=iseq,flow,guards`. The [reproduction script](../tool/cop_audit/frame_examples.rb) checks the file digests and runs three versions in separate processes, covering the original file, the output of `-a` and the isolated correction. [Reproduction instructions (Japanese)](../tool/cop_audit/README.md#別の-gem-で代入と-return-を調べる)

## Overriding predicates and negation

On 27 December 2026 we ran each file with only the named cop enabled for the check. We used the versions and settings above. The `-a` JSON report recorded `corrected: true` and `correction.safe: true` for each edit. These examples rely on Ruby allowing an object to override individual methods.

### Style/NilComparison

```ruby
x = Object.new
def x.==(other) = true
p(x == nil)
```

The expression became `p(x.nil?)`. The output changed from `true` to `false`. The object defines its own `==` and inherits `nil?`.

### Style/NonNilCheck

```ruby
x = Object.new
def x.!=(other) = false
p(x != nil)
```

The expression became `p(!x.nil?)`. The output changed from `false` to `true`. This object’s `!=` returns a different value from the negation of `nil?`.

### Lint/Void

```ruby
def probe = @probe
@probe = Object.new
def @probe.! = puts('negated')
!probe
puts 'done'
```

The expression `!probe` became `probe`. The original printed `negated` followed by `done`. The corrected version printed only `done`. The return value of `!` was unused, but the call produced output.

Queneau held back all three edits with the defaults and with `--lean` alone. It accepted all three with `--lean --assume=nil-comparison,boolean-negation`. The overrides violate the [assumptions that these operations are pure and return the usual booleans](predicate-observations.ja.md) (Japanese).

## Nested conditions

On 27 December 2026 we ran `-a` on each file with only the named cop. In both files `unless flag` treats the instance of `Flag` as truthy. The new expression `!flag` calls `Flag#!`, which returns `true` here.

### Style/NestedModifier

```ruby
class Flag
  def ! = true
end

flag = Flag.new
enabled = true
p(:called) unless flag if enabled
```

RuboCop reported line 7, column 12. The last line became `p(:called) if enabled && !flag`.

### Style/SoleNestedConditional

```ruby
class Flag
  def ! = true
end

flag = Flag.new
enabled = true
if enabled
  p(:called) unless flag
end
```

RuboCop reported line 8, column 14. The edited file calls `p(:called)` inside `if enabled && !flag`.

Neither original file printed anything. Both edited files printed `:called`. With the default settings Queneau held back both edits. With `--lean --assume=boolean-negation,unobserved-branch-polls` it accepted both. The definition of `!` here violates the assumption of standard negation.

## Operator results

On 27 December 2026 we ran `rubocop -a --only Style/RedundantConditional` with the configuration above on two separate files. RuboCop reported one correction in each. Queneau held both edits with its default settings because the instruction sequences differ.

```ruby
x = Object.new
def x.==(other) = :same
p(x == :y ? true : false)
```

The correction was on line 3, column 3. The result of `==` is `:same`, so the conditional evaluates to `true`. The corrected expression, `p(x == :y)`, prints `:same`.

```ruby
x = Object.new
def x.==(other) = self
def x.! = :called
p(x == 0 ? false : true)
```

The correction was on line 4, column 3. The result of `==` is `x`, a truthy value. The original prints `false`. The corrected expression, `p(!(x == 0))`, calls `!` on `x` and prints `:called`.

## The value of a conditional

On 27 December 2026 we ran `rubocop -a --only Style/RedundantCondition` with the configuration above. RuboCop reported one correction on line 3, column 15.

```ruby
probe = Object.new
def probe.zero? = :yes
p(probe.zero? ? true : 5)
```

Here `zero?` returns `:yes`. The original expression treats that result as truthy and prints `true`. The corrected expression, `p(probe.zero? || 5)`, prints the value of the left operand, `:yes`. Both versions call the method once. Queneau held the edit with its default settings. The instruction sequences differ.

## A repeated call

On 27 December 2026 we ran `rubocop -a --only Style/RedundantCondition` with the configuration above. RuboCop reported one correction on line 5, column 9.

```ruby
def value
  @count = (@count || 0) + 1
end

p(value ? value : 0)
```

The original prints `2`. The first call returns `1`, which selects the first arm. That arm calls `value` again. The corrected expression, `p(value || 0)`, prints `1` because `||` returns the first result. Queneau held the edit with its default settings. The instruction sequences differ.

Queneau also held this edit with `--assume=unobserved-branch-polls,truthy:value`. Replacing `truthy:value` with either `pure:value` or `unobserved-repeat:value` made it accept the edit. The second increment violates both [assumptions about repeating a call](branch-polls.ja.md#真偽の両方があり得る場合) (Japanese).

## Constant lookup and return types

On 27 December 2026, we ran `rubocop -a --only Lint/RedundantTypeConversion` on each of these three files with the configuration above. RuboCop corrected one offense per file. Queneau held all three edits with its default settings. Each pair had different instruction sequences.

```ruby
module App
  class Hash < ::Hash; end
  def self.table
    Hash.new(0).to_h
  end
end
p App.table.class
```

RuboCop removed `.to_h` on line 4. The printed class changed from `Hash` to `App::Hash`. In the body of `App`, the constant `Hash` resolves to the subclass. Calling `to_h` on an instance of that subclass returns a plain hash.

```ruby
module App
  class Array < ::Array; end
  def self.list
    Array[1, 2].to_a
  end
end
p App.list.class
```

Removing `.to_a` on line 4 changed the printed class from `Array` to `App::Array`. As in the first example, an explicit root qualifier (`::Array`) would select a different receiver.

```ruby
class Item
  def inspect = 123
end
p Item.new.inspect.to_s
```

Removing `.to_s` on line 4 changed the output from `"123"` to `123`. This example deliberately uses an `inspect` implementation that returns an integer, outside the usual convention for that method.

A declaration about a call's return type is a promise about the actual result. A constant path or method name alone cannot establish that promise.

## Refinements and `to_s`

On 26 December 2026, we checked `Lint/RedundantTypeConversion` with a refinement in scope during the [string experiment (Japanese)](string-effects.ja.md).

```ruby
module Decorated
  refine String do
    def to_s
      upcase
    end
  end
end
using Decorated
p 'hello'.to_s
```

Both `-a` and `-A` changed line 9 to `p 'hello'` and reported `correction.safe: true` in JSON. The original called the `to_s` method defined in `Decorated` and printed `"HELLO"`. The edited program printed `"hello"`. Queneau held back the edit with the default settings and with `--lean --sources=iseq,flow,guards`.

The refined `to_s` returns a `String`. Its return type alone cannot tell us whether the contents stay the same or whether the call can be omitted. [Assumptions for individual edits (Japanese)](assumptions.ja.md) compares this case with an edit that keeps the call.

## Interpolation and frozen strings

On 26 December 2026, we checked `Lint/LiteralInInterpolation` while [investigating changes in call sites (Japanese)](effects.ja.md).

```ruby
# frozen_string_literal: true
s = "#{1}"
p s << "!"
```

Both `-a` and `-A` changed line 2 to `s = "1"` and reported `correction.safe: true` in JSON. The interpolated string allowed the append and the program printed `"1!"`. The replacement literal was frozen, so line 3 raised `FrozenError`. Queneau held back the edit with the default settings and with `--lean --sources=iseq,flow,guards`.

## Arrays of symbols and hashes in interpolation

On 27 December 2026 we ran three examples separately on MRI 4.1.0preview2 (`30054fe83a`) with RuboCop 1.93.0. For the next two examples we replaced `#{%i[s1 s2]}` with each of the hash interpolations in the table.

```ruby
def label(a)
  "this is #{a} with #{%i[s1 s2]} now"
end
puts label("A")
```

Both `rubocop -a --only Lint/LiteralInInterpolation` and `-A` produced the same edits. The JSON report reported `correction.safe` as `true` in all three cases. The table shows the part printed between `with` and `now`.

| Interpolation | Before | After |
| --- | --- | --- |
| `#{%i[s1 s2]}` | `[:s1, :s2]` | `["s1", "s2"]` |
| `#{{foo: 1}}` | `{foo: 1}` | `{:foo=>1}` |
| `#{{"a" => "b"}}` | `{"a" => "b"}` | `{"a"=>"b"}` |

The first array contains symbols. In the second example this Ruby version prints a symbol key followed by a colon. The replacement text uses a leading colon and `=>`. With a string key, the two spaces surrounding `=>` disappeared. All three results still interpolate `a` and produce mutable strings. Queneau held back all three edits with its defaults.

## When the test changes what an assignment reads

On December 27, 2026, with the versions above, `--only Style/ConditionalAssignment` produced the same edits with `-a` and `-A` for the three inputs below. Both JSON reports had `corrected: true` and `correction.safe: true` for each input. Queneau held all three by default.

```ruby
def ready?
  @count = 10
  true
end

@count = 1
if ready?
  @count += 1
else
  @count += 2
end
p @count
```

This printed `11`. In the corrected form, `@count += if ready? … end` reads `@count` before calling `ready?`. The addition uses `1` and the program prints `2`. Reading an instance variable has no side effect in this example. Its value changes during the test.

```ruby
def ready?
  puts :checked
  true
end

value = 1
if ready?
  value ||= 2
else
  value ||= 3
end
p value
```

This printed `checked` and `1`. The corrected form, `value ||= if ready? … end`, printed only `1`. In the third input we set `value = nil` and used `&&=` in both arms. It printed `checked` and `nil` before correction and only `nil` afterwards. In both cases the short circuit skips the test, even though the test never changes `value`.

With `unobserved-branch-polls,unobserved-forward-jumps,closed-captures`, adding `pure:@count` still held the first input. Adding `stable-read:@count` instead accepted it. This input violates that assumption. Adding `stable-read:local:value` held both short-circuit examples.

## Sharing a Proc

On 27 December 2026, both `-a` and `-A` with `--only Style/ConditionalAssignment` moved the assignment outside the branches. RuboCop 1.93.0 reported `correction.safe: true`. Queneau held the edit back with its default settings.

```ruby
class Choice
  def self.pick(flag)
    if flag
      value = 1
    else
      value = 2
    end
    Ractor.make_shareable(-> { value }).call
  end
end

p Choice.pick(true)
```

On MRI 4.1.0preview2 (`30054fe83a`), `Ractor.make_shareable` raised `Ractor::IsolationError` saying that `value` may be reassigned. After the edit, `value = if flag … end`, the program printed `1`. Each path still assigns `value` once.

The [compiler](https://github.com/ruby/ruby/blob/30054fe83a/compile.c#L1941) records the assignment sites in the local variable state. In the original method it marks `value` as `lvar_reassigned`. In the edited method it records `lvar_initialized`. [MRI consults this state when sharing the captured variable](https://github.com/ruby/ruby/blob/30054fe83a/vm.c#L1609).

A [separate experiment with an instrumented MRI](forward-jumps.ja.md) injected an interrupt at a new forward jump after the same cop moved an assignment to a global variable. That experiment is outside the count above.

On 27 December 2026 we also tried `--only Style/RedundantCondition` on the file below. Both `-a` and `-A` replaced lines 5–9 with `value = source || 0`. The JSON report recorded `correction.safe: true`.

```ruby
class Probe
  def self.source = 1

  def self.run
    if source
      value = source
    else
      value = 0
    end
    Ractor.make_shareable(-> { value }).call
  rescue Ractor::IsolationError
    :isolated
  end
end

p Probe.run
```

The original printed `:isolated` after rescuing `Ractor::IsolationError`. The edited file printed `1`. Both calls to `source` in the original return the same integer. The change in `value`'s local variable state was the same as above. Queneau held this edit with the default settings and with `--lean --assume=pure:source,unobserved-branch-polls,unobserved-forward-jumps`.

## Six additional examples

On 26 December 2026 we tested six more examples from three cops with the same setup. We ran `-a` and `-A` on separate copies of each original file. Both modes produced the same edits and reported `correction.safe: true` in the JSON output. Queneau held back all six with its defaults and with `--sources=ast,iseq,flow`.

### Style/RedundantReturn

```ruby
def f(x)
  return *x
end
p [f(nil), f(1), f([1, 2])]
a = [1, 2]
p f(a).equal?(a)
```

Changing `return *x` to `x` removed the MRI instruction `splatarray true`. The [upstream spec](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L164-L179) checks the resulting source for this form of correction.

| Expression | Before | After |
| --- | --- | --- |
| `f(nil)` | `[]` | `nil` |
| `f(1)` | `[1]` | `1` |
| `f([1, 2])` | `[1, 2]` | `[1, 2]` |
| `f(a).equal?(a)` | `false` | `true` |

For comparison, the same cop also changed `return x` to `x`. Both versions had the same reachable instructions, `getlocal_WC_0` and `leave`, so that edit passed the [control flow check](control-flow.md#cli-での再検証).

#### An exception at method return

This additional observation from December 28, 2026 is separate from the 62 examples above. On MRI 4.1.0preview2 with Prism and RuboCop 1.93.0, `rubocop -a --only Style/RedundantReturn` changed `return true` to `true` in this method.

```ruby
def probe
  return true
rescue Interrupt
  :caught
end
```

Both versions returned `true` on an ordinary call. A `TracePoint.new(:return)` hook raised `Interrupt` just once, on the first return from `probe`. Before the edit, `probe` caught the exception and returned `:caught`. After the edit, the caller caught it. The original first `leave` was inside the protected range of the rescue handler. The remaining `leave` after the edit was outside it.

The [fixture](../tool/flow_check/mri/return_interrupt.rb) also reproduced this difference without a trace hook by raising a single `Interrupt` at the `leave` interrupt check on an instrumented MRI. This experiment gives no estimate of how often a signal would arrive at that point. [Both Queneau checks](../test/lean_frames_check.rb) held the edit back, with default settings and with `--lean --sources=iseq,flow,guards`.

### Style/RedundantAssignment

```ruby
def f(x)
  yield -> { x }
  x = 42
  x
end
reader = nil
result = f(0) { |r| reader = r }
p [result, reader.call]
```

The last two expressions, `x = 42` and `x`, became `42`. Both methods returned 42. The closure read a different value after the method returned, changing the output from `[42, 42]` to `[42, 0]`.

```ruby
def f
  x = binding.local_variables
  x
end
p f
```

The body became `binding.local_variables`. The output changed from `[:x]` to `[]`. In the original method, the local variable table already includes `x` when Ruby evaluates the right-hand side.

### Style/ConditionalAssignment

In each of the next three examples, the assignment target moved from inside the branches to the left of the `if` expression.

```ruby
def x = true
def f
  if x
    x = 1
  else
    x = 2
  end
  x
end
p f
```

In `x = if x`, the condition reads a local variable whose initial value is `nil`. The original condition called the method `x`. The output changed from `1` to `2`.

```ruby
def f(a)
  if a.shift
    a.first[0] = 1
  else
    a.first[0] = 2
  end
end
a = [[], []]
f(a)
p a
```

In `a.first[0] = if a.shift`, Ruby selects the array that `shift` is about to remove. The output changed from `[[1]]` to `[[]]`.

```ruby
def obj
  p :receiver
  Struct.new(:x).new
end
def f(ok)
  if (p ok)
    obj.x = 1
  else
    obj.x = 2
  end
end
p [f(true), f(false)]
```

In `obj.x = if (p ok)`, Ruby calls `obj` first. The first four lines changed from `true`, `:receiver`, `false`, `:receiver` to `:receiver`, `true`, `:receiver`, `false`. The last line was `[1, 2]` in both versions.

## Calls and arguments

Queneau held back all the edits in this section.

### Style/ArgumentsForwarding

```ruby
def collect(*values) = values
def options_for(**values) = values

def f(items, *args)
  items << 2
  collect(*args)
end

def k(hash, **kwargs)
  hash[:two] = 2
  options_for(**kwargs)
end

items = [1]
p f(items, *items)
hash = { one: 1 }
p k(hash, **hash)
```

RuboCop replaced both occurrences of `*args` with `*` and both occurrences of `**kwargs` with `**`.

| Call | Before | After |
| --- | --- | --- |
| `f(items, *items)` | `[1]` | `[1, 2]` |
| `k(hash, **hash)` | `{one: 1}` | `{one: 1, two: 2}` |

Each method changes a collection through its first parameter before forwarding the remaining arguments. On this MRI build, the anonymous form can reuse the caller’s collection. The mutation reached the receiving method only in that form. MRI records the distinction in the [`anon_rest`](https://github.com/ruby/ruby/blob/v4_1_0_preview2/vm_args.c#L647) and [`anon_kwrest`](https://github.com/ruby/ruby/blob/v4_1_0_preview2/vm_args.c#L537) flags. Queneau compares those flags.

### Style/RedundantSelf and Style/MethodCallWithoutArgsParentheses

```ruby
def price
  self.catalog_price
rescue NoMethodError
  :fallback
end

p price
```

We tested two starting expressions in the body of `price`. Neither file defined `catalog_price`.

| Cop | Before | After |
| --- | --- | --- |
| `Style/RedundantSelf` | `self.catalog_price` | `catalog_price` |
| `Style/MethodCallWithoutArgsParentheses` | `catalog_price()` | `catalog_price` |

Both original files printed `:fallback`. The method rescued `NoMethodError`. Both corrected files raised `NameError`, which that rescue clause did not catch. MRI uses the [VCALL flag](https://github.com/ruby/ruby/blob/v4_1_0_preview2/vm_eval.c#L1029) when reporting a missing name. Queneau accepted both edits with `--ignore=vcall`.

### Style/RescueStandardError

```ruby
class Order
  StandardError = ArgumentError

  def price
    raise RuntimeError
  rescue
    :fallback
  end
end

p Order.new.price
```

The original `rescue` handled `RuntimeError` and printed `:fallback`. RuboCop added `StandardError` after `rescue`. In this class the name resolves to `Order::StandardError`, an alias for `ArgumentError`. The corrected file raised `RuntimeError`. MRI uses the [built-in exception class](https://github.com/ruby/ruby/blob/v4_1_0_preview2/prism_compile.c#L8603) when the name is omitted.

### Lint/UselessAssignment and a shareable Proc

```ruby
module Example
  def self.make
    x = x = 1
    Ractor.make_shareable(proc { x })
  end
end

p Example.make.call
```

RuboCop changed `x = x = 1` to `x = 1`. The original raised `Ractor::IsolationError` because the captured variable might be reassigned. The corrected file printed `1`. [MRI checks the reassignment state](https://github.com/ruby/ruby/blob/v4_1_0_preview2/vm.c#L1604) when copying the environment of a shareable Proc.

### Style/CaseEquality

The two files below define one of the methods involved in the comparison.

```ruby
class Ticket
  def self.===(value) = value == :ticket
end

p(Ticket === :ticket)
```

`Ticket === :ticket` printed `true`. The replacement `:ticket.is_a?(Ticket)` printed `false`.

```ruby
value = Object.new
def value.is_a?(type) = true

p(String === value)
```

`String === value` printed `false`. The replacement `value.is_a?(String)` called the method on `value` and printed `true`.

In a [separate standard library run (Japanese)](stdlib-observations.ja.md#ruby-同梱のテストでの確認), `::Delegator === obj` in `pp.rb` became `obj.is_a?(::Delegator)`. Ruby’s `test_basic_object` then raised `NoMethodError` because instances of `BasicObject` have no `is_a?` method. The 62 examples above exclude this separate measurement.

### Style/NegatedIf

```ruby
value = Object.new
def value.! = true

puts 'ran' if !value
```

`if !value` called the object’s `!` method and printed `ran`. The corrected `unless value` tested the object directly and printed nothing.

### Style/AccessorGrouping

```ruby
class Record
  def self.attr_reader(*names)
    p names
    super
  end

  attr_reader :name
  attr_reader :email
end
```

This class logs the arguments to each call of `attr_reader`. Originally it printed `[:name]` and `[:email]` on separate lines. With `attr_reader :name, :email` it printed `[:name, :email]` once. Both versions defined both readers.

### Style/PerlBackrefs

```ruby
def Regexp.last_match(index) = :custom
/(a)/.match('a')
p $1
```

This example deliberately defines a singleton method on `Regexp`. Reading `$1` printed `"a"`. The corrected `Regexp.last_match(1)` invoked that method and printed `:custom`.

## Name collisions

Queneau held back the following edits. In each example the new name already has a meaning in the same code, or also determines a hash key.

### Naming/BinaryOperatorParameterName

```ruby
class Box
  def other = 10
  def +(amount) = amount + other
end

p(Box.new + 3)
```

The parameter became `other`. The original `amount + other` called the method `other` and printed `13`. The corrected `other + other` read the argument twice and printed `6`.

Two more runs used the same file with just the body of `+` replaced.

| Original body | Corrected body | Before | After |
| --- | --- | --- | --- |
| `{ amount: }` | `{ other: }` | `{amount: 3}` | `{other: 3}` |
| `[1].map { \|other\| amount + other }` | `[1].map { \|other\| other + other }` | `[4]` | `[2]` |

In the first case the shorthand ties the key to the local name. In the second, both reads inside the block refer to its own parameter.

### Naming/RescuedExceptionsVariableName

```ruby
def report(e)
  begin
    raise 'oops'
  rescue => err
    puts err.message
  end
  puts e
end

report(:original)
```

RuboCop changed `rescue => err` to `rescue => e` and `err.message` to `e.message`. The method printed `oops` followed by `original` before the change and `oops` twice afterwards. The exception was assigned to the parameter `e`.

```ruby
e = :before
[1].each do
  raise 'oops'
rescue => err
  puts err.message
end
p e
```

With the same edit inside a block, the first line remained `oops`. The final `p e` printed `:before` originally and `#<RuntimeError: oops>` afterwards. The assignment reached the outer variable.

### Lint/UnusedMethodArgument

```ruby
def _x = :method
def read(x) = _x

p read(42)
```

`read(x)` became `read(_x)`. The body previously called the method `_x` and printed `:method`. It then read the argument and printed `42`.

### Lint/UnusedBlockArgument

```ruby
_x = :outer
p [42].map { |x| _x }
```

The block changed from `|x| _x` to `|_x| _x`. The result changed from `[:outer]` to `[42]`.

### Style/SingleLineBlockParams

For this example only, the configuration also enabled the cop explicitly.

```yaml
Style/SingleLineBlockParams:
  Enabled: true
```

```ruby
def acc = 10
p [3].reduce(0) { |a, b| a + b + acc }
```

RuboCop changed the block to `{ |acc, elem| acc + elem + acc }`. The last `acc` originally called the method returning `10`. After the edit it read the accumulator, whose initial value was `0`. The output changed from `13` to `3`.

## Dynamic lookup

The first five cases here depend on the names of local variables. Queneau accepted them by default and held them back with `--compare=local-variable-names`.

### Lint/UnusedMethodArgument

```ruby
def lookup(x)
  p local_variables
  eval('x')
end

p method(:lookup).parameters
p lookup(42)
```

| Observation | Before | After `x` became `_x` |
| --- | --- | --- |
| `method(:lookup).parameters` | `[[:req, :x]]` | `[[:req, :_x]]` |
| `local_variables` | `[:x]` | `[:_x]` |
| `eval('x')` | `42` | `NameError` |

The string passed to `eval` stayed the same.

### Lint/UnusedBlockArgument

```ruby
def build
  proc { |x| local_variables }
end

p build.parameters
p build.call(42)
```

The block parameter became `_x`. The first line changed from `[[:opt, :x]]` to `[[:opt, :_x]]` and the second from `[:x]` to `[:_x]`.

### Naming/RescuedExceptionsVariableName

```ruby
def report
  raise 'oops'
rescue => err
  p binding.local_variable_defined?(:err)
  p local_variables
end

report
```

`err` became `e` in the rescue clause. The symbol `:err` in the call to `binding` stayed the same. The two lines changed from `true` and `[:err]` to `false` and `[:e]`.

### Naming/BinaryOperatorParameterName

```ruby
class Box
  def other = 10
  def +(amount) = binding.local_variable_get(:amount)
end

p(Box.new + 3)
```

The parameter became `other`. The code still looked up `:amount`. It printed `3` originally and raised `NameError` afterwards. A second run with `eval('amount')` as the body of `+` produced the same results.

### Lint/UselessAssignment and eval

```ruby
def run
  token = 42
  eval('token')
end

p run
```

RuboCop replaced `token = 42` with `42`. The original printed `42` and the corrected file raised `NameError`. Queneau held this edit back because the assignment itself disappeared.

## Source text

Some programs read their line number, the file or their own syntax tree. The last example in this section concerns comments in the file.

### Layout/EmptyLines

```ruby
p __LINE__


p __LINE__
```

Removing one of the two blank lines changed the second printed line number from `4` to `3`. The first stayed `1`. Queneau accepted the change by default and with `--sources=iseq`. It held it back with `--compare=line-numbers`.

### Layout/SpaceAroundOperators

```ruby
x=1
p DATA.pos
__END__
foo
```

When run as the main script, this file printed `23`. After `x=1` became `x = 1`, it printed `25`. The bytes after `__END__` were unchanged. `DATA.pos` measures the offset from the start of the file. Queneau skipped this file because it contains `__END__`.

### Layout/TrailingWhitespace

This command writes the original file so the last character on line 1 survives copying. It is an ideographic space (U+3000) immediately after `:a`.

```sh
ruby -e 'File.write("example.rb", "key = :a\u3000\np key.to_s.codepoints\n")'
```

MRI included U+3000 in the symbol name. The output was `[97, 12288]`. RuboCop removed the character and the output became `[97]`. Queneau held back this edit.

### Style/RedundantRegexpEscape

```ruby
p /\!/.source
```

RuboCop changed the pattern to `/!/`. The string returned by `Regexp#source` originally contained a backslash followed by `!`. Afterwards it contained only `!`. Queneau held back this edit.

### Style/HashSyntax

```ruby
def defaults
  { :limit => 10 }
end

entry = Ruby::Prism.find(method(:defaults)).body.body.first.elements.first
p entry.operator.length
```

`defaults` returned the same hash after `{ :limit => 10 }` became `{ limit: 10 }`. The program also reads the syntax tree of that method. The value of `entry.operator` changed from `"=>"` to `nil`. The original printed `2`. The corrected file raised `NoMethodError`. Queneau accepted this edit by default and held it back with `--sources=ast --parsers=prism`.

### Lint/RedundantSplatExpansion

```ruby
case 'linux'
when *[
  # See RFC 6056, Appendix A
  /linux/,
  /darwin/ # same group
] then
  puts 'matched'
end
```

RuboCop replaced the entire `when` clause up to `then` with `when /linux/, /darwin/ then`. Both versions printed `matched`. Both comments were absent from the corrected file. Queneau held back the edit when comparing comments.

## Tool output

In these four examples the observed differences concern tracing, coverage, diagnostics or generated documentation. Queneau accepted all four edits by default. Each example lists one way to detect the difference.

### Style/IfUnlessModifier

```ruby
def active? = true
def run = 42

if active?
  run
end
```

We recorded line events before and after the edit with this command.

```sh
ruby -e "
  lines = []
  trace = TracePoint.new(:line) { |e| lines << e.lineno if e.path.end_with?('example.rb') }
  trace.enable { load './example.rb' }
  p lines
"
```

After the conditional became `run if active?`, the sequence changed from `[1, 2, 4, 5]` to `[1, 2, 4]`. Queneau held back the edit with `--compare=trace-events`.

### Style/UnlessElse

```ruby
def pick(flag)
  unless flag
    :no
  else
    :yes
  end
end

p pick(true)
```

We measured branch coverage on both files.

```sh
ruby -rcoverage -e "
  Coverage.start(branches: true)
  load './example.rb'
  p Coverage.result.values.first[:branches]
"
```

RuboCop changed `unless flag` to `if flag` and exchanged the branches. Both versions printed `:yes`. The branch with one execution was `:else` under `:unless` originally and `:then` under `:if` afterwards. Queneau held back the edit with `--compare=node-ids`.

### Style/RedundantSelf

```ruby
def run
  self.missing(1)
end

begin
  run
rescue NoMethodError => error
  frame = error.backtrace_locations.first
  p RubyVM::AbstractSyntaxTree.node_id_for_backtrace_location(frame)
  puts error.detailed_message(highlight: false)
end
```

`self.missing(1)` became `missing(1)`. Both versions rescued `NoMethodError`. The node ID printed for the first frame changed from `3` to `1`. The diagnostic underlined `.missing` originally and `missing` afterwards. Queneau held back the edit with `--compare=node-ids`.

### Lint/LiteralAsCondition

```ruby
# Documentation for Example
module Example end if false
```

We generated documentation with RDoc 8.1.0 in two fresh output directories.

```sh
rdoc -q --no-search-index -o doc1 example.rb
bundle exec rubocop -a --only Lint/LiteralAsCondition --format json --cache false example.rb
rdoc -q --no-search-index -o doc2 example.rb
```

The condition was false, so running the original file did not define `Example`. The corrected file retained the comment and omitted the module declaration. RDoc generated `doc1/Example.html` for the original. There was no `doc2/Example.html` for the corrected file. Queneau held back this edit with `--sources=ast --parsers=prism`.
