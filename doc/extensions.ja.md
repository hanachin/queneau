# rubocop-rspec と rubocop-rails の自動修正をどこまで確認できたか

[English](extensions.md) · [Queneau](../README.ja.md) · [RuboCop 本体の観測例](safe-autocorrection.ja.md)

2026 年 12 月 26 日に、両拡張の公式 spec から集めたコードで `-a` と `-A` を試しました。**RSpec で Queneau の既定の比較に通ったのは、空行と波括弧の位置を整える 79 組でした。Rails では 0 組でした。** 同じ Cop でも、入力次第で実行結果が変わる例と、今回の実行では変わらない例がありました。

[メソッドの別名を 33 組指定した実験](#メソッドの別名を指定する)では、Rails の修正が 202 組通りました。すべて `-a` で修正できるものです。

## 同じ設定で修正を作り直した結果

元のソースと Cop の組を 1 件とし、同じ元コードからそれぞれのモードを開始しました。分母は各モードが実際に書き換えた組数、分子は元コードと最終版が Queneau の既定の比較に通った組数です。

| 拡張 | 入力 | `-a` | `-A` 全体 | `-A` だけで変わった分 |
| --- | ---: | ---: | ---: | ---: |
| rubocop-rspec 3.11.0 | 546 | 79 / 401 | 79 / 475 | 0 / 74 |
| rubocop-rails 2.38.0 | 1,745 | 0 / 652 | 0 / 1,581 | 0 / 929 |

`-a` が修正した組では `-A` の結果もすべて同じでした。`--sources=ast,iseq,flow` にしても一致数は変わりませんでした。既定で一致したのは `RSpec/EmptyLineAfter*` の 6 Cop で 75 組、`RSpec/AlignLeftLetBrace` と `RSpec/AlignRightLetBrace` で各 2 組です。[Cop 別の集計（CSV）](extensions-by-cop.csv)

この測定は各 Cop の修正案全体を直接比較します。Queneau が指摘を分けて部分的に採用できる数や、実際のアプリでの出現頻度は測っていません。保留には、比較するための情報が足りないものも含まれます。

## RSpec で実行した例

以下は集計とは別に作った例です。見出しに `-a` とあるものは両モードで同じ修正が入り、`-A` とあるものは `-a` では変わりませんでした。修正前はすべて成功し、Queneau は以下の各変更を保留しました。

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

Rails で `-A` のみが変更した 929 組中、492 組はこの Cop でした。`sample` ディレクトリに空の `entry.txt` だけを置き、`Rails.root` が `Pathname` を返す部分を次のように用意しました。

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

上の 492 組の元コードのうち、最上位の式が引数 1 個の `exist?` 呼び出しだったのは 8 組です。呼び出し先は `Dir`、`File`、`FileTest`、`IO` が 2 組ずつでした。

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

`-a` は変更しませんでした。`-A` で `p Rails.root.exist?` に変わると出力は `false` から `true` になりました。この [MRI の Pathname#exist?](https://github.com/ruby/ruby/blob/v4_1_0_preview2/pathname_builtin.rb#L2380) は `FileTest.exist?(@path)` を呼びます。Queneau は 4 組とも既定と `flow` 追加時の両方で保留しました。

## どこまで自動で取り込めるか

別の実験では、空の Enumerator と配列の置き換えを検査する 2 例を 1 ファイルに空行なしで並べました。もう 1 ファイルでは `if value and value.ascii_only?` の中で Rails の文字列の例を実行しました。両ファイルを対象に 6 Cop を同時に指定しました。

```sh
queneau -j2 --only RSpec/EmptyLineAfterExample,RSpec/BeEmpty,RSpec/ExpectChange,Rails/Present,Rails/Blank,Style/AndOr
```

Queneau は空行の追加と、RuboCop 本体の Unsafe な `and` → `&&` を Prism AST の一致で採用しました。残り 4 件は保留しました。前後で RSpec は 2 例とも成功し、Rails 側の出力も `true`、`false` のままでした。再実行時の変更は 0 件です。空行により RSpec が報告する行番号は移動します。

### 一致範囲を広げるための条件

- **状態と評価順序**。`items.shift` の回数、`change` が参照する配列の同一性のように、呼び出し結果と副作用を確認できる条件が必要です。
- **返り値と例外**。パスが指す先が同じでも、その型、文字列表現、例外が変わる場合があります。`exist?` と `children` を一括で扱うとこの違いを見落とします。

## メソッドの別名を指定する

```sh
queneau --assume=method-alias:Integer:day:days --diff
```

この指定で `1.days.ago` → `1.day.ago` が通ります。`1.0.days` や `account.days` には適用しません。対象は命令から `Integer`、`Float`、`String`、`Array` と分かるリテラルです。同じ型に対する別名の宣言はつなげられます。引数の評価で副作用や例外が生じる場合も、前後が同じ命令を同じ順序で評価し、レシーバーを保つことを確認します。呼び出しの引数は位置引数だけで、ブロックは付けられません。

前提は、**呼び出す時点で**両方の名前から同じ可視性で同じ実装に到達し、呼び出した名前によって動作が変わらないことです。アプリでの再定義や refinements、引数の評価中に片方のメソッドを差し替える処理が影響します。次の例では `UnboundMethod#==` が真でも結果が変わります。

```ruby
class Unit
  def day = __callee__
  alias days day
end

p Unit.instance_method(:day) == Unit.instance_method(:days) # true
p [Unit.new.day, Unit.new.days] # [:day, :days]
```

### 別名を指定した場合の結果

2026 年 12 月 27 日に、[同じ入力を別名 33 組の指定で再実行](../tool/cop_audit/README.md#公開メソッドの定義を照合する)しました。集計用のプロセスで Active Support 8.1.4.1 を読み込み、両方が公開メソッドで `UnboundMethod#==` が真になった組を実験の前提に選びました。Queneau が gem から前提を自動で選ぶことはありません。

| プラグイン | `-a` | `-A` 全体 | `-A` だけが修正 |
| --- | ---: | ---: | ---: |
| rubocop-rails | 202 / 652 | 202 / 1,581 | 0 / 929 |
| rubocop-rspec | 79 / 401 | 79 / 475 | 0 / 74 |

`--assume` だけの場合と、`--lean --sources=iseq,flow,guards` も加えた場合で件数は同じでした。指定前に通っていたものはすべて通りました。増えたのは `Rails/PluralizationGrammar` の 208 組中 196 組と、`Rails/ActiveSupportAliases` の 6 組すべてです。残る 12 組は `Float` の月・年で、両方の公開メソッドを確認できませんでした。

この 2 Cop の 214 式を別の Git リポジトリの 1 ファイルに並べ、`--commit=all` で 202 か所を 1 コミットにまとめました。同じ宣言を使った `--verify=all HEAD^..HEAD` が成功し、再実行時の差分は 0 件でした。[Lean の証明と MRI での照合](method-aliases.ja.md)

## 測定方法

本文の例と対照例から [16 組を固定](../test/fixtures/autocorrection/extensions.jsonl)し、[実際の修正と実行結果を再検査](../tool/cop_audit/README.md#rails-と-rspec-の反例と対照例を再検査する)しました。2026 年 12 月 28 日の検査で、出力またはテスト結果が変わった 10 組（`-a` で 4 組、`-A` でのみ直るものが 6 組）は、既定でも `--lean --sources=iseq,flow,guards` でもすべて保留しました。残る 6 組はこの入力では差を観測せず、両設定で空行の修正 1 組を採用しました。これらは冒頭の公式 spec の集計とは別に数えました。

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

1. [rubocop-rspec v3.11.0](https://github.com/rubocop/rubocop-rspec/tree/v3.11.0/spec/rubocop/cop/rspec) と [rubocop-rails v2.38.0](https://github.com/rubocop/rubocop-rails/tree/v2.38.0/spec/rubocop/cop/rails) の Cop の spec を `parser_prism`、`parser_whitequark` の順に seed 12345 で実行しました。RSpec 側は各 2,390 例（pending 1）、Rails 側は 4,902 例と 4,846 例（各 pending 3）で、失敗は 0 件でした。
2. 成功した spec の設定をそのまま使った修正前後の組を、Cop 名、Safe 判定、初版と最終版の内容で重複排除しました。以下はその直接比較です。spec 固有の設定や逆方向の修正も含みます。

| 拡張 | Safe で一致 | Unsafe で一致 |
| --- | ---: | ---: |
| rubocop-rspec | 82 / 456 | 0 / 107 |
| rubocop-rails | 0 / 760 | 0 / 991 |

3. 冒頭の表では、同じ Cop と初版の組を 1 度だけ使い、上の `.rubocop.yml` で [RuboCop の Runner に再入力](../tool/cop_audit/README.md#拡張の修正を再実行する)しました。パスは `spec/example_spec.rb` と `app/models/example.rb` に固定し、元の Cop を `--only` で指定しました。ファイルパスや対象バージョンに依存する修正は再現しない場合があります。
4. 掲載した例では、各モード用に元のファイルを複製し、`rubocop -a --only COP --cache false --format json FILE` と `-A` で修正の有無と `correction.safe` を確認しました。RSpec は `rspec FILE`、Rails は `ruby FILE` を別プロセスで実行しました。これらの例での一致や不一致は、別の入力についての保証にはなりません。
