# Examples of changes in behavior after rubocop-rspec and rubocop-rails corrections

[日本語](extensions.ja.md) · [Queneau](../README.md) · [RuboCop core examples](safe-autocorrection.md)

On 26 December 2026 we tested examples where rubocop-rspec 3.11.0 and rubocop-rails 2.38.0 corrections changed test results or output. The `-a` headings indicate that both modes made the same correction. The `-A` headings indicate that only `-A` made the correction. We include controls where the same correction left the result unchanged.

## RSpec examples

All the original tests passed. Queneau held back each of the following edits.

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

We placed a single empty file named `entry.txt` in a directory called `sample` and used a stand-in for `Rails.root` that returns a `Pathname`.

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

The `-a` run left this unchanged. With `-A` the call became `p Rails.root.exist?` and the output changed from `false` to `true`. On this MRI, [Pathname#exist?](https://github.com/ruby/ruby/blob/v4_1_0_preview2/pathname_builtin.rb#L2380) calls `FileTest.exist?(@path)`. Queneau held back all four edits by default.

## Method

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

For the runnable examples we made separate copies and checked the JSON from `rubocop -a --only COP --cache false --format json FILE` and its `-A` counterpart for corrections and `correction.safe`. We ran `rspec FILE` or `ruby FILE` in fresh processes. These observations apply to the examples tested.
