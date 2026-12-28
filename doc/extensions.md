# Checking rubocop-rspec and rubocop-rails corrections

[日本語](extensions.ja.md) · [Queneau](../README.md) · [RuboCop core examples](safe-autocorrection.md)

On 26 December 2026 we ran `-a` and `-A` on code from both plugins’ upstream specs. **Queneau’s default checks accepted 79 RSpec edits that adjusted blank lines or brace alignment. No Rails edit in this sample passed.** Some corrections produced different results depending on the input, even within one cop.

A [separate run with 33 explicit method aliases](#declaring-method-aliases) accepted 202 Rails changes. All 202 were available to `-a`.

## Replaying corrections under one configuration

Each input is one cop and one original source. Both modes started from that source. The denominator counts inputs the mode actually changed. The numerator counts changes that passed Queneau’s default checks when comparing the original with the final source.

| Plugin | Inputs | `-a` | All of `-A` | Changed only by `-A` |
| --- | ---: | ---: | ---: | ---: |
| rubocop-rspec 3.11.0 | 546 | 79 / 401 | 79 / 475 | 0 / 74 |
| rubocop-rails 2.38.0 | 1,745 | 0 / 652 | 0 / 1,581 | 0 / 929 |

Whenever `-a` made an edit, `-A` produced identical output. Adding `flow` with `--sources=ast,iseq,flow` gave the same counts. Six `RSpec/EmptyLineAfter*` cops accounted for 75 matches. `RSpec/AlignLeftLetBrace` and `RSpec/AlignRightLetBrace` accounted for two each. [Results by cop (CSV)](extensions-by-cop.csv)

The comparison covers the entire change from one cop. It does not measure how many individual edits Queneau could accept separately or how often a correction occurs in an application. A comparison can fail because the verifier lacks information.

## RSpec examples

We wrote these examples separately from the sample above. The `-a` headings indicate that both modes made the same change. The `-A` headings indicate that `-a` left the source alone. All the original tests passed. Queneau held back each of the following edits.

### RSpec/BeEmpty (`-a`)

```ruby
RSpec.describe 'enumerator' do
  it do
    items = [].each
    expect(items).to match_array([])
  end
end
```

`match_array([])` became `be_empty`. The empty enumerator converts to an array but has no `empty?` method, so the corrected test failed.

### RSpec/NotToNot (`-a`)

```ruby
RSpec.configure(&:raise_errors_for_deprecations!)
RSpec.describe 'callable' do
  it do
    expect(-> {}).to_not raise_error
  end
end
```

Changing `to_not` to `not_to` raised `RSpec::Core::DeprecationError` with deprecations configured as errors. In rspec-expectations 3.13.6, `ExpectationTarget` aliases the two names. The `ValueExpectationTarget` used by `expect(value)` overrides only `not_to` to check whether the matcher supports value expectations.

### RSpec/ExpectChange (`-A`)

```ruby
RSpec.describe 'replacement' do
  def items = @items

  it do
    @items = []
    expect { @items = [1] }.to change { items.size }.by(1)
  end
end
```

The matcher became `change(items, :size)`. The original block called `items` again after the assignment and saw the size go from 0 to 1. The corrected version checked the first array twice and failed with a change of 0. The [cop’s documentation](https://github.com/rubocop/rubocop-rspec/blob/v3.11.0/lib/rubocop/cop/rspec/expect_change.rb) describes this difference in evaluation count.

With the same correction, both versions of the next example passed. The `let` helper returns the same array, which the test mutates in place.

```ruby
RSpec.describe 'append' do
  let(:items) { [] }

  it { expect { items << 1 }.to change { items.size }.by(1) }
end
```

### RSpec/BeEql (`-A`)

```ruby
RSpec.describe 'signed zero' do
  it { expect(-0.0).to eql(0.0) }
end
```

Changing `eql(0.0)` to `be(0.0)` made the test fail. On this MRI, `(-0.0).eql?(0.0)` returns true and `(-0.0).equal?(0.0)` returns false.

## Rails examples

The string and array examples loaded Active Support 8.1.4.1. We did not boot a Rails application or connect to a database.

### Rails/Present (`-a`) and Rails/Blank (`-A`)

A string containing a single space returns false for `empty?` and true for `blank?`. We ran each expression in a separate file with this setup.

```ruby
require 'active_support/core_ext/object/blank'
value = ' '
```

| Cop | Before | After | Output |
| --- | --- | --- | --- |
| `Rails/Present` | `!value.nil? && !value.empty?` | `value.present?` | `true` → `false` |
| `Rails/Blank` | `value.nil? \|\| value.empty?` | `value.blank?` | `false` → `true` |

For `[]` and `[1]`, both versions of the `Rails/Blank` example returned `true` and `false` respectively.

### Rails/Presence (`-a`)

```ruby
require 'active_support/core_ext/object/blank'
items = [1, 2]
p(items.shift.present? ? items.shift : nil)
p items
```

The expression became `items.shift.presence`. The original called `shift` twice and printed `2` and `[]`. The corrected version called it once and printed `1` and `[2]`.

### Rails/RootPathnameMethods (`-A`)

This cop accounted for 492 of the 929 Rails inputs changed only by `-A`. We placed a single empty file named `entry.txt` in a directory called `sample` and used a stand-in for `Rails.root` that returns a `Pathname`.

```ruby
require 'pathname'
module Rails
  def self.root = Pathname.new('sample')
end
p File.exist?(Rails.root.join('entry.txt'))
p Dir.children(Rails.root).map { |entry| [entry.class, entry.to_s] }
```

`Rails.root.join('entry.txt').exist?` still returned `true`. The second line changed from `[[String, "entry.txt"]]` to `[[Pathname, "sample/entry.txt"]]` with `Rails.root.children`. The [cop’s documentation](https://github.com/rubocop/rubocop-rails/blob/v2.38.0/lib/rubocop/cop/rails/root_pathname_methods.rb) describes the difference in element type.

#### Three calls corrected to the same `exist?` expression

Of the 492 original snippets above, eight had a single top-level `exist?` call with one argument. The receivers were `Dir`, `File`, `FileTest` and `IO`, with two examples each.

In a separate experiment we used the same regular file, `entry.txt`, and tested one `p` line per file. The `-a` run left all three alone. The `-A` run produced `p Rails.root.join('entry.txt').exist?` in all three cases.

| Original call | Before | After |
| --- | --- | --- |
| `Dir.exist?(Rails.root.join('entry.txt'))` | `false` | `true` |
| `File.exist?(Rails.root.join('entry.txt'))` | `true` | `true` |
| `FileTest.exist?(Rails.root.join('entry.txt'))` | `true` | `true` |

`Dir.exist?` also checks that the entry is a directory.

Path conversion can affect the `FileTest` case too. Here `sample` exists and `sample/missing` does not. We defined `to_path` on a single instance of `Pathname`.

```ruby
require 'pathname'
module Rails
  def self.root
    path = Pathname.new('sample')
    def path.to_path = 'sample/missing'
    path
  end
end
p FileTest.exist?(Rails.root)
```

The `-a` run left this unchanged. With `-A` the call became `p Rails.root.exist?` and the output changed from `false` to `true`. On this MRI, [Pathname#exist?](https://github.com/ruby/ruby/blob/v4_1_0_preview2/pathname_builtin.rb#L2380) calls `FileTest.exist?(@path)`. Queneau held back all four edits both by default and with `flow` added.

## Which edits could pass additional checks?

In a separate run, we combined the two RSpec tests about arrays with a missing blank line and placed the string checks inside `if value and value.ascii_only?`. We ran six cops together.

```sh
queneau -j2 --only RSpec/EmptyLineAfterExample,RSpec/BeEmpty,RSpec/ExpectChange,Rails/Present,Rails/Blank,Style/AndOr
```

Queneau accepted the blank line and the Unsafe `and` → `&&` correction from RuboCop core. Both matched by Prism AST. It held back the other four edits. The two RSpec tests passed before and after. The Rails example still printed `true` and `false`. A second run found no further changes. The extra blank line moved the location RSpec reported for the next example.

### Conditions for extending the checks

- **State and evaluation order.** A verifier needs to account for side effects and object identity, as illustrated by the number of `items.shift` calls and the array observed by `change`.
- **Return values and exceptions.** Two operations can refer to the same file and still differ in types, string representations or exceptions. Treating `exist?` and `children` alike would miss this distinction.

## Declaring method aliases

```sh
queneau --assume=method-alias:Integer:day:days --diff
```

This allows `1.days.ago` to become `1.day.ago`. It says nothing about `1.0.days` or `account.days`. The checker identifies `Integer`, `Float`, `String` and `Array` receivers from literal instructions. Names can be linked through other names declared for the same class. Arguments may have effects or raise. Both sides must evaluate the same instructions, in order, and retain the receiver. The call must have positional arguments only and no block.

The declaration assumes that **when the send occurs**, either name reaches the same implementation with the same visibility and the name itself has no observable effect. Application code or refinements can change lookup. Replacing just one method during argument evaluation can break the assumption. Even when `UnboundMethod#==` returns true, the method can observe the name.

```ruby
class Unit
  def day = __callee__
  alias days day
end

p Unit.instance_method(:day) == Unit.instance_method(:days) # true
p [Unit.new.day, Unit.new.days] # [:day, :days]
```

### Results with explicit assumptions

On 27 December 2026 we [replayed the same inputs](../tool/cop_audit/README.md#公開メソッドの定義を照合する) with 33 pairs of names. With Active Support 8.1.4.1 loaded in the audit process, both names were public and `UnboundMethod#==` returned true. We chose these pairs as hypotheses for the experiment. Queneau never infers a declaration from the installed gems.

| Plugin | `-a` | All of `-A` | Changed only by `-A` |
| --- | ---: | ---: | ---: |
| rubocop-rails | 202 / 652 | 202 / 1,581 | 0 / 929 |
| rubocop-rspec | 79 / 401 | 79 / 475 | 0 / 74 |

The totals were the same with `--assume` alone and with `--lean --sources=iseq,flow,guards` added. No previously accepted input was lost. The increase came from `Rails/PluralizationGrammar` (196 of 208) and `Rails/ActiveSupportAliases` (6 of 6). The remaining 12 use months or years on `Float`, where we could not find both public methods.

In a separate Git repository we combined those 214 expressions into one file and ran both cops with `--commit=all`. It committed 202 changes. `--verify=all HEAD^..HEAD` passed with the same declarations. A second run produced an empty diff. [Proof and MRI checks (Japanese)](method-aliases.ja.md)

## Method

We saved [16 examples and controls](../test/fixtures/autocorrection/extensions.jsonl) and [replayed the edits and checked the results](../tool/cop_audit/README.md#rails-と-rspec-の反例と対照例を再検査する) on 28 December 2026. Ten pairs changed the output or the test result. Four were corrected by `-a` and another six only by `-A`. Both the default checks and `--lean --sources=iseq,flow,guards` held all ten. Of the six pairs with equal observations on these inputs, both configurations accepted one blank-line edit. We counted these fixtures separately from the upstream specs above.

We used MRI 4.1.0preview2 (Prism 2.1.0), RuboCop 1.93.0, rubocop-ast 1.54.0, RSpec 3.13.2, rspec-core 3.13.7 and rspec-expectations 3.13.6.

```yaml
plugins:
  - rubocop-rspec
  - rubocop-rails
AllCops:
  TargetRubyVersion: 4.1
  TargetRailsVersion: 8.1
  NewCops: enable
```

1. We ran the cop specs from [rubocop-rspec v3.11.0](https://github.com/rubocop/rubocop-rspec/tree/v3.11.0/spec/rubocop/cop/rspec) and [rubocop-rails v2.38.0](https://github.com/rubocop/rubocop-rails/tree/v2.38.0/spec/rubocop/cop/rails) with `parser_prism` and `parser_whitequark`, in that order, using seed 12345. RSpec had 2,390 examples for each engine (one pending). Rails had 4,902 and 4,846 respectively (three pending each). There were no failures.
2. We first compared the actual before and after sources from passing examples. We deduplicated by cop, safety classification, original source and final source. The table below includes settings specific to each example and corrections in either direction.

| Plugin | Matches for Safe | Matches for Unsafe |
| --- | ---: | ---: |
| rubocop-rspec | 82 / 456 | 0 / 107 |
| rubocop-rails | 0 / 760 | 0 / 991 |

3. For the first table we deduplicated by cop and original source, then [replayed each input through RuboCop’s Runner](../tool/cop_audit/README.md#拡張の修正を再実行する) with the `.rubocop.yml` above. We used `spec/example_spec.rb` and `app/models/example.rb` and selected the original cop with `--only`. Corrections that depend on paths or target versions may not recur.
4. For the runnable examples we made separate copies and checked the JSON from `rubocop -a --only COP --cache false --format json FILE` and its `-A` counterpart for corrections and `correction.safe`. We ran `rspec FILE` or `ruby FILE` in fresh processes. These observations apply to the examples tested.
