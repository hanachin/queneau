# rubocop-rspec と rubocop-rails の自動修正で結果が変わった例

[English](extensions.md) · [Queneau](../README.ja.md) · [RuboCop 本体の観測例](safe-autocorrection.ja.md)

2026 年 12 月 26 日に、rubocop-rspec 3.11.0 と rubocop-rails 2.38.0 で、修正前後のテスト結果や出力が変わる例を確認しました。見出しの `-a` は両モードで同じ修正が入った例、`-A` は `-A` だけが修正した例です。同じ修正で結果が変わらなかった場合も併記しています。

## RSpec で実行した例

修正前はすべて成功し、Queneau は以下の各変更を保留しました。

### RSpec/BeEmpty（`-a`）

```ruby
RSpec.describe 'enumerator' do
  it do
    items = [].each
    expect(items).to match_array([])
  end
end
```

`match_array([])` が `be_empty` になりました。空の Enumerator は配列に変換できますが、`empty?` メソッドを持たないため、修正後のテストは失敗しました。

### RSpec/NotToNot（`-a`）

```ruby
RSpec.configure(&:raise_errors_for_deprecations!)
RSpec.describe 'callable' do
  it do
    expect(-> {}).to_not raise_error
  end
end
```

`to_not` が `not_to` に変わると、非推奨の呼び出しをエラーにするこの設定では `RSpec::Core::DeprecationError` が発生しました。rspec-expectations 3.13.6 の `ExpectationTarget` はこの 2 つを別名として定義しています。`expect(value)` が使う `ValueExpectationTarget` では `not_to` だけを上書きして、値に使えるマッチャーかを調べます。

### RSpec/ExpectChange（`-A`）

```ruby
RSpec.describe 'replacement' do
  def items = @items

  it do
    @items = []
    expect { @items = [1] }.to change { items.size }.by(1)
  end
end
```

`change(items, :size)` に変わりました。元のブロックは前後で `items` を呼び直し、サイズが 0 から 1 になります。修正後は最初の配列を 2 回観測するため、変化量が 0 になって失敗しました。[この Cop の説明](https://github.com/rubocop/rubocop-rspec/blob/v3.11.0/lib/rubocop/cop/rspec/expect_change.rb)でも評価回数の違いに触れています。

同じ修正でも、次の例では両方とも成功しました。`let` が同じ配列を返し、その配列自体を変更します。

```ruby
RSpec.describe 'append' do
  let(:items) { [] }

  it { expect { items << 1 }.to change { items.size }.by(1) }
end
```

### RSpec/BeEql（`-A`）

```ruby
RSpec.describe 'signed zero' do
  it { expect(-0.0).to eql(0.0) }
end
```

`eql(0.0)` が `be(0.0)` になるとテストは失敗しました。この MRI で `(-0.0).eql?(0.0)` は真、`(-0.0).equal?(0.0)` は偽です。

## Rails で実行した例

文字列と配列の例は Active Support 8.1.4.1 を読み込みました。アプリケーションの起動やデータベースへの接続は行っていません。

### Rails/Present（`-a`）と Rails/Blank（`-A`）

空白 1 文字の文字列は `empty?` が偽、`blank?` が真です。各行の式を別のファイルで実行しました。

```ruby
require 'active_support/core_ext/object/blank'
value = ' '
```

| Cop | 修正前 | 修正後 | 出力の変化 |
| --- | --- | --- | --- |
| `Rails/Present` | `!value.nil? && !value.empty?` | `value.present?` | `true` → `false` |
| `Rails/Blank` | `value.nil? \|\| value.empty?` | `value.blank?` | `false` → `true` |

`Rails/Blank` で `[]` と `[1]` に同じ修正を適用した場合、前後とも順に `true`、`false` でした。

### Rails/Presence（`-a`）

```ruby
require 'active_support/core_ext/object/blank'
items = [1, 2]
p(items.shift.present? ? items.shift : nil)
p items
```

`items.shift.presence` に変わりました。元の式は `shift` を 2 回呼び、出力は `2` と `[]` でした。修正後は 1 回で、`1` と `[2]` になりました。

### Rails/RootPathnameMethods（`-A`）

`sample` ディレクトリに空の `entry.txt` だけを置き、`Rails.root` が `Pathname` を返す部分を次のように用意しました。

```ruby
require 'pathname'
module Rails
  def self.root = Pathname.new('sample')
end
p File.exist?(Rails.root.join('entry.txt'))
p Dir.children(Rails.root).map { |entry| [entry.class, entry.to_s] }
```

`Rails.root.join('entry.txt').exist?` は修正前と同じ `true` を返しました。`Rails.root.children` の出力は `[[String, "entry.txt"]]` から `[[Pathname, "sample/entry.txt"]]` に変わりました。[この Cop の説明](https://github.com/rubocop/rubocop-rails/blob/v2.38.0/lib/rubocop/cop/rails/root_pathname_methods.rb)にも要素の型の違いが記載されています。

#### 同じ `exist?` への修正で結果が分かれた例

別途、上の `entry.txt` を使い、各ファイルに `p` の行を 1 つだけ書いて実行しました。`-a` は変更せず、`-A` は 3 つとも `p Rails.root.join('entry.txt').exist?` に書き換えました。

| 修正前の呼び出し | 修正前 | 修正後 |
| --- | --- | --- |
| `Dir.exist?(Rails.root.join('entry.txt'))` | `false` | `true` |
| `File.exist?(Rails.root.join('entry.txt'))` | `true` | `true` |
| `FileTest.exist?(Rails.root.join('entry.txt'))` | `true` | `true` |

`entry.txt` は通常のファイルです。`Dir.exist?` はディレクトリかどうかも判定します。

`FileTest` でもパスの変換方法が結果に影響します。次の例では `sample` が存在し、`sample/missing` は存在しません。`Pathname` のインスタンス 1 個だけに `to_path` を定義しました。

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

`-a` は変更しませんでした。`-A` で `p Rails.root.exist?` に変わると出力は `false` から `true` になりました。この [MRI の Pathname#exist?](https://github.com/ruby/ruby/blob/v4_1_0_preview2/pathname_builtin.rb#L2380) は `FileTest.exist?(@path)` を呼びます。Queneau は 4 組とも既定の設定で保留しました。

## 測定方法

MRI 4.1.0preview2（Prism 2.1.0）、RuboCop 1.93.0、rubocop-ast 1.54.0、RSpec 3.13.2、rspec-core 3.13.7、rspec-expectations 3.13.6 を使用しました。

```yaml
plugins:
  - rubocop-rspec
  - rubocop-rails
AllCops:
  TargetRubyVersion: 4.1
  TargetRailsVersion: 8.1
  NewCops: enable
```

掲載した例では、各モード用に元のファイルを複製し、`rubocop -a --only COP --cache false --format json FILE` と `-A` で修正の有無と `correction.safe` を確認しました。RSpec は `rspec FILE`、Rails は `ruby FILE` を別プロセスで実行しました。これらの例での一致や不一致は、別の入力についての保証にはなりません。
