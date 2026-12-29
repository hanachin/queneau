# RuboCop 1.93.0 で `rubocop -a` の前後に差が出た例

[English](safe-autocorrection.md) · [Queneau](../README.ja.md) · [62 例の再検査と Lean の判定](evidence-progress.ja.md)

RuboCop 本体の **35 Cop、62 例**を記録しています。Queneau の既定設定では 50 例を保留し、11 例を採用、1 例をスキップしました。拡張の結果は [RSpec と Rails の検証記録](extensions.ja.md)にまとめました。

別の調査で、[`optparse.rb` の多重代入を分けるとブロックの戻り値が変わる例](stdlib-observations.ja.md#optparserb-で多重代入の値を返すブロック)を確認しました。別の代入では、[行イベントを使って書き込みの途中で値を変えた場合](stdlib-observations.ja.md#optparserb-の補完中に代入の途中を観測する)に結果が分かれました。どちらも上の 62 例には含めていません。

[初期化中の値を参照する例と戻り時の例外](#配布された-gem-での追加実験)も別に記録しています。

**2026 年 12 月 24 日**に、RuboCop が安全な自動修正と判定した **23 種類の Cop の 34 例**で、`rubocop -a` の実行前後を比較しました。たとえば、メソッド内で配列を変更してから引数を転送する例では、転送先が受け取った値が `[1]` から `[1, 2]` に変わりました。

差が出る条件を調べるため、普段はあまり使わない書き方も含めています。この結果は下記のバージョンと設定で確認したものです。実際のプロジェクトで差が生じる頻度は、この例数からは分かりません。計測や文書生成にだけ現れた差は最後にまとめました。

| 12 月 24 日の分類 | 差が出たもの | 例数 |
| --- | --- | ---: |
| [呼び出しと引数](#呼び出しと引数) | 値、例外、呼び出すメソッド | 10 |
| [名前の衝突](#名前の衝突) | 名前が指す値、ハッシュのキー | 8 |
| [名前を使った参照](#名前を使った参照) | `eval` や `binding` で参照できる名前、引数の情報 | 6 |
| [ソースの表記](#ソースの表記) | 行番号、ファイル内の位置、リテラル、構文木、コメント | 6 |
| [計測と文書生成](#計測と文書生成) | トレース、カバレッジ、例外の表示、RDoc の出力 | 4 |

| その後に確認した例 | 例数 |
| --- | ---: |
| [12 月 26 日の追加検証](#追加検証した-6-例) | 6 |
| [真偽と nil の判定](#真偽と-nil-を調べるメソッドを再定義した場合) | 3 |
| [入れ子の条件式](#入れ子の条件式)と[演算子の戻り値](#演算子の戻り値) | 4 |
| [条件式の戻り値](#条件式の戻り値)と[同じメソッドの再評価](#同じメソッドを再度呼び出す場合) | 2 |
| [定数の参照先と戻り値の型](#定数の参照先と戻り値の型) | 3 |
| [メソッド探索](#refinements-と-to_s)と[文字列の凍結](#文字列補間と凍結状態) | 2 |
| [シンボルの配列とハッシュの補間](#シンボルの配列とハッシュを補間する場合) | 3 |
| [Proc の共有](#proc-を共有する場合) | 2 |
| [条件式と読み取りの順序](#条件式の評価と代入先の読み取りの順序) | 3 |

## 検証方法

MRI 4.1.0preview2（`30054fe83a`、Prism、Linux x86_64）、RuboCop 1.93.0、rubocop-ast 1.54.0、Prism 2.1.0 を使いました。例ごとに新しいディレクトリを用意し、`example.rb`（UTF-8、改行は LF）と次の `.rubocop.yml` を置きました。

```yaml
AllCops:
  TargetRubyVersion: 4.1
  NewCops: enable
```

Ruby のコードは修正前のファイルです。上記のバージョンを使うため、`BUNDLE_GEMFILE` で検証用の Gemfile を指定しました。毎回 1 つの Cop だけを指定し、修正前と修正後のコードを別々のプロセスで実行しました。最初の例で使ったコマンドです。

```sh
ruby example.rb
bundle exec rubocop -a --only Style/ArgumentsForwarding --format json --cache false example.rb
ruby example.rb
```

ほかの例では見出しの Cop 名を指定しました。追加設定や計測用コマンドがある場合は各例に記載しました。行番号はコードブロックの先頭を 1 行目としています。

[このバージョンの RuboCop のガイド](https://github.com/rubocop/rubocop/blob/v1.93.0/docs/modules/ROOT/pages/usage/autocorrect.adoc#safe-vs-unsafe)では、設計上、誤検出が起こり得るかを示す `Safe` と、修正がコードの意味を保つかを示す `SafeAutoCorrect` を区別しています。ここでは `-a` の JSON 出力で `corrected: true` と `correction.safe: true` の両方を確認できた修正を取り上げます。Cop が有効かどうかは別の設定です。たとえば [このバージョンの既定の設定](https://github.com/rubocop/rubocop/blob/v1.93.0/config/default.yml)で `Style/ArgumentsForwarding` は pending です。

12 月 24 日の各ファイルに対して `queneau --diff --only COP example.rb` も実行しました。検証時の開発版の既定設定では、34 例のうち 22 例を保留し、11 例を採用しました。`__END__` を含む 1 例は対象外でした。Queneau が比較するのはコンパイル結果や構文木などです。以下の実行結果は、検証のために別途コードを実行して得たものです。

## 配布された gem での追加実験

2026 年 12 月 29 日に、上記の環境で配布されたままのファイルをコピーし、`rubocop -a --only COP` をかけました。対象の修正はすべて `corrected: true`、`correction.safe: true` でした。以下は差が現れるように引数やフックを用意した実験です。実際の利用先でこの条件が生じたかどうかは調べていません。冒頭の 62 例とは別の集計です。

### 多重代入の右辺から代入先を読む

ast 2.4.3 の `lib/ast/node.rb` 73 行で、`Style/ParallelAssignment` は `@type, @children = type.to_sym, children.to_a.freeze` を 2 文に分けました。次のコードでは `to_a` が初期化途中の `type` を読みます。

```ruby
node = AST::Node.allocate
children = Object.new
children.define_singleton_method(:to_a) { [node.type] }
node.send(:initialize, :call, children)
p [node.type, node.children]
```

修正前は `[:call, [nil]]`、修正後は `[:call, [:call]]` でした。2 文に分けると、`children.to_a` が呼ばれた時点で `@type` に `:call` が入っています。

benchmark 0.5.0 の `lib/benchmark.rb` 457 行でも、`Benchmark::Tms` の初期化時に `label.to_s` から `real` を読むと差が出ました。`to_s` は両版で文字列を返しています。

```ruby
times = Benchmark::Tms.allocate
label = Object.new
label.define_singleton_method(:to_s) { times.real.inspect }
times.send(:initialize, 1, 2, 3, 4, 5, label)
p [times.real, times.label]
```

出力は `[5, "nil"]` から `[5, "5"]` になりました。このファイルでは同じ Cop が 4 か所を修正しました。457 行の 1 か所だけに修正を適用しても同じ差が出ました。

### 戻り時に例外が発生する場合

resolv-replace 0.2.0 の `lib/resolv-replace.rb` 12 行で、`Style/RedundantReturn` が `return Resolv.getaddress(host).to_s` の `return` を削除しました。実験では `Resolv.getaddress` が引数を返すようにし、名前解決は行っていません。通常は両版とも `IPSocket.getaddress('127.0.0.1')` が同じ文字列を返します。

`TracePoint.new(:return)` で `IPSocket.getaddress` の最初の戻りイベントに限り `Resolv::ResolvError` を送出すると、呼び出し元で捕捉した例外は修正前が `SocketError`、修正後が `Resolv::ResolvError` でした。[保護区間と戻り位置の関係](#メソッドを抜ける時点の例外)を実際のファイルでも観測した例です。

Queneau は既定でも `--lean --sources=iseq,flow,guards` でも上の 3 件を保留しました。[再現コード](../tool/cop_audit/frame_examples.rb)は配布物のハッシュを確認し、修正前、`-a` 後、該当する 1 か所だけを修正した版を別々のプロセスで実行します。[実行方法](../tool/cop_audit/README.md#別の-gem-で代入と-return-を調べる)

## 真偽と nil を調べるメソッドを再定義した場合

2026 年 12 月 27 日に、上記の環境と設定で確認しました。三つのファイルでそれぞれ見出しの Cop だけを指定し、`-a` の JSON で `corrected: true` と `correction.safe: true` を確認しました。どの例もメソッドの再定義に依存します。

### Style/NilComparison

```ruby
x = Object.new
def x.==(other) = true
p(x == nil)
```

`p(x.nil?)` に変わり、出力は `true` から `false` になりました。修正前はこのオブジェクトに定義した `==` を呼びます。`nil?` は継承した実装を呼びます。

### Style/NonNilCheck

```ruby
x = Object.new
def x.!=(other) = false
p(x != nil)
```

`p(!x.nil?)` に変わり、出力は `false` から `true` になりました。`!=` に指定した返り値と、`nil?` の結果を反転した値が異なります。

### Lint/Void

```ruby
def probe = @probe
@probe = Object.new
def @probe.! = puts('negated')
!probe
puts 'done'
```

`!probe` が `probe` に変わりました。前者では `negated` と `done` がこの順に出力され、後者では `done` だけが出力されました。`!` の返り値は使われていませんが、呼び出しには出力という作用があります。

Queneau は既定設定と `--lean` 単独では 3 件とも保留し、`--lean --assume=nil-comparison,boolean-negation` では 3 件とも採用しました。これらの入力は[比較や否定が通常の真偽値を副作用なしで返すという前提](predicate-observations.ja.md)を満たしていません。

## 入れ子の条件式

2026 年 12 月 27 日に、各ファイルを見出しの Cop だけに絞って `-a` で修正しました。元の `unless flag` は `Flag` のインスタンスを真と判定します。修正後の `!flag` は `Flag#!` を呼び、この例では `true` を返します。

### Style/NestedModifier

```ruby
class Flag
  def ! = true
end

flag = Flag.new
enabled = true
p(:called) unless flag if enabled
```

7 行目の 12 列目が対象でした。修正後の最終行は `p(:called) if enabled && !flag` です。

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

8 行目の 14 列目が対象でした。修正後は `if enabled && !flag` の中で `p(:called)` を実行します。

どちらも修正前は出力がなく、修正後は `:called` を出力しました。Queneau は既定で 2 例とも保留し、`--lean --assume=boolean-negation,unobserved-branch-polls` では両方を採用しました。この例の `!` は標準の否定という前提を満たしません。

## 演算子の戻り値

2026 年 12 月 27 日に、上の設定で `rubocop -a --only Style/RedundantConditional` を実行しました。2 ファイルを別々に試し、それぞれ 1 件ずつ修正されました。Queneau の既定設定ではともに命令列の違いにより保留しました。

```ruby
x = Object.new
def x.==(other) = :same
p(x == :y ? true : false)
```

3 行目の 3 列目が対象でした。`==` が `:same` を返すと、条件式は真の側に進み `true` を返します。修正後の `p(x == :y)` は `:same` を出力しました。

```ruby
x = Object.new
def x.==(other) = self
def x.! = :called
p(x == 0 ? false : true)
```

4 行目の 3 列目が対象でした。`==` が返す `x` は真と判定され、元の式は `false` を出力しました。修正後の `p(!(x == 0))` は `x` の `!` を呼び、`:called` を出力しました。

## 条件式の戻り値

2026 年 12 月 27 日に、上の設定で `rubocop -a --only Style/RedundantCondition` を実行しました。3 行目の 15 列目に 1 件の修正がありました。

```ruby
probe = Object.new
def probe.zero? = :yes
p(probe.zero? ? true : 5)
```

この例の `zero?` は `:yes` を返します。元の条件式はこれを真と判定し、`true` を出力しました。修正後の `p(probe.zero? || 5)` は、左辺の値 `:yes` を出力しました。呼び出しはどちらも 1 回です。Queneau の既定設定では命令列に差があり、変更を保留しました。

## 同じメソッドを再度呼び出す場合

2026 年 12 月 27 日に、上の設定で `rubocop -a --only Style/RedundantCondition` を実行しました。5 行目の 9 列目に 1 件の修正がありました。

```ruby
def value
  @count = (@count || 0) + 1
end

p(value ? value : 0)
```

元のコードは `2` を出力しました。最初の呼び出しで `1` が返り、真の側で `value` をもう一度呼びます。修正後の `p(value || 0)` は、最初の呼び出しの結果をそのまま使い、`1` を出力しました。Queneau の既定設定では命令列に差があり、変更を保留しました。

同じ例で `--assume=unobserved-branch-polls,truthy:value` でも保留しました。`truthy:value` を `pure:value` または `unobserved-repeat:value` に置き換えると採用しました。`value` が再度カウンタを更新するため、どちらの[再評価に関する前提](branch-polls.ja.md#真偽の両方があり得る場合)もこの例では成立しません。

## 定数の参照先と戻り値の型

2026 年 12 月 27 日に、上記の設定で次の 3 ファイルにそれぞれ `rubocop -a --only Lint/RedundantTypeConversion` を実行しました。RuboCop は各ファイルの 1 件を修正しました。Queneau の既定設定では 3 件とも保留し、いずれも命令列に差がありました。

```ruby
module App
  class Hash < ::Hash; end
  def self.table
    Hash.new(0).to_h
  end
end
p App.table.class
```

4 行目の `.to_h` が外れ、表示されたクラスが `Hash` から `App::Hash` に変わりました。`App` の中で `Hash` が指すのはサブクラスです。そのインスタンスに `to_h` を呼ぶと、通常の `Hash` が返ります。

```ruby
module App
  class Array < ::Array; end
  def self.list
    Array[1, 2].to_a
  end
end
p App.list.class
```

4 行目の `.to_a` が外れ、表示されたクラスが `Array` から `App::Array` に変わりました。最初の例と同様に、`::Array` と書いた場合は別の受け手になります。

```ruby
class Item
  def inspect = 123
end
p Item.new.inspect.to_s
```

4 行目の `.to_s` が外れ、出力が `"123"` から `123` に変わりました。差が生じる条件を調べるため、通常の慣習から外れ、整数を返す `inspect` を定義しました。

[戻り値の型についての宣言](identity.ja.md)は、実際に返る値に関する前提です。定数の表記やメソッド名だけで型を決められるとは限りません。

## Refinements と `to_s`

2026 年 12 月 26 日の[文字列の調査](string-effects.ja.md)で、`Lint/RedundantTypeConversion` が対象とする呼び出しに refinement を適用しました。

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

`-a` と `-A` はどちらも 9 行目を `p 'hello'` に修正し、JSON には `correction.safe: true` と記録しました。元のコードは `Decorated` で定義した `to_s` を呼び、`"HELLO"` を出力します。修正後は `"hello"` を出力しました。Queneau は既定でも `--lean --sources=iseq,flow,guards` でもこの修正を保留しました。

この例の `to_s` も `String` を返します。戻り値の型が分かっても、元の文字列と同じ内容か、呼び出しを省いてもよいかは決まりません。[修正ごとに必要な前提](assumptions.ja.md)に、`to_s` を残す修正との違いをまとめました。

2026 年 12 月 28 日には、`# frozen_string_literal: true` を指定した `def label = 'abc'.to_s` からも `-a` と `-A` の両方で `.to_s` が消えることを確認しました。別のプロセスで `String#to_s` を `dup.freeze` に差し替えると、修正前後の文字列は内容も凍結状態も同じで、`label.equal?('abc')` は `false` から `true` に変わりました。[測定条件と別の差し替え](evidence-progress.ja.md#文字列を返す契約と変換を省く契約)を記録しています。この例は Queneau の `--assume=string-conversion` が置く前提からも外れます。

## 文字列補間と凍結状態

2026 年 12 月 26 日に、[呼び出し箇所が減る修正の調査](effects.ja.md)で `Lint/LiteralInInterpolation` を検証しました。

```ruby
# frozen_string_literal: true
s = "#{1}"
p s << "!"
```

`-a` と `-A` はどちらも 2 行目を `s = "1"` に修正し、JSON には `correction.safe: true` と記録しました。補間で生成した文字列には追記でき、修正前は `"1!"` を出力しました。修正後の文字列リテラルは凍結されるため、3 行目で `FrozenError` が発生しました。Queneau は既定でも `--lean --sources=iseq,flow,guards` でもこの修正を保留しました。

## シンボルの配列とハッシュを補間する場合

2026 年 12 月 27 日、MRI 4.1.0preview2（`30054fe83a`）と RuboCop 1.93.0 で次のコードを実行しました。2、3 例目では `#{%i[s1 s2]}` の部分を表の各ハッシュの補間に置き換えました。

```ruby
def label(a)
  "this is #{a} with #{%i[s1 s2]} now"
end
puts label("A")
```

`rubocop -a --only Lint/LiteralInInterpolation` と `-A` ではそれぞれ同じ修正が行われ、JSON の `correction.safe` は 3 例とも `true` でした。表には出力のうち `with` と `now` の間の部分を示します。

| 式 | 修正前 | 修正後 |
| --- | --- | --- |
| `#{%i[s1 s2]}` | `[:s1, :s2]` | `["s1", "s2"]` |
| `#{{foo: 1}}` | `{foo: 1}` | `{:foo=>1}` |
| `#{{"a" => "b"}}` | `{"a" => "b"}` | `{"a"=>"b"}` |

1 例目の配列の要素はシンボルです。2 例目では、この版の Ruby はシンボルのキーの後ろにコロンを付け、置き換えた文字列は先頭のコロンと `=>` を使っています。3 例目のように文字列をキーにすると、`=>` 前後の空白がなくなりました。3 例とも `a` の補間は残り、修正前後とも可変文字列になります。Queneau は既定の設定で 3 例とも保留しました。

## 条件式の評価と代入先の読み取りの順序

2026 年 12 月 27 日に、冒頭の環境で `--only Style/ConditionalAssignment` を指定しました。次の 3 例に対して `-a` と `-A` は同じ修正を行い、いずれの JSON にも `corrected: true`、`correction.safe: true` と記録されました。Queneau は既定の設定で 3 例とも保留しました。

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

出力は `11` です。修正後の `@count += if ready? … end` では、`ready?` を呼ぶ前に `@count` を読みます。加算に使う値は `1` で、出力は `2` でした。インスタンス変数を読むこと自体に副作用はなく、条件式の評価中に値が変わっています。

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

`checked` と `1` が出力されました。修正後の `value ||= if ready? … end` では `1` だけが出力されました。3 例目は初期値を `value = nil` とし、両方の分岐で `&&=` を使いました。出力は `checked` と `nil` から `nil` だけに変わりました。どちらも条件式は `value` を変更しません。修正後は短絡評価で条件式の呼び出しを省くことがあります。

`unobserved-branch-polls,unobserved-forward-jumps,closed-captures` と `pure:@count` を指定すると 1 例目は保留されました。`pure:@count` を `stable-read:@count` に替えると採用されました。この例はその前提を満たしていません。2、3 例目は `stable-read:local:value` を指定しても保留されました。

## Proc を共有する場合

2026 年 12 月 27 日に RuboCop 1.93.0 で `--only Style/ConditionalAssignment` を指定すると、`-a` と `-A` のどちらでも代入先が `if` の前に移動しました。両方とも `correction.safe: true` と報告されました。Queneau の既定設定では保留しました。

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

MRI 4.1.0preview2（`30054fe83a`）では、修正前の `Ractor.make_shareable` は `value` が再代入される可能性を示す `Ractor::IsolationError` を送出しました。`value = if flag … end` に変わると `1` が出力されました。いずれも実行する経路で `value` に代入するのは 1 回です。

[コンパイラ](https://github.com/ruby/ruby/blob/30054fe83a/compile.c#L1941)は代入箇所に応じてローカル変数の状態を記録します。`value` の状態は修正前が `lvar_reassigned`、修正後が `lvar_initialized` です。[MRI は Proc が捕捉した変数を共有するときにこの情報を参照します](https://github.com/ruby/ruby/blob/30054fe83a/vm.c#L1609)。

同じ Cop によるグローバル変数への代入の移動では、[計測用 MRI で追加の前方ジャンプに割り込みを注入した実験](forward-jumps.ja.md)も行いました。冒頭の集計には含めていません。

2026 年 12 月 27 日に次のファイルに `--only Style/RedundantCondition` を指定すると、`-a` と `-A` のどちらでも 5〜9 行目が `value = source || 0` に変わりました。JSON には `correction.safe: true` と記録されました。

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

修正前は `Ractor::IsolationError` を捕捉して `:isolated` を出力し、修正後は `1` を出力しました。修正前の 2 回の `source` は同じ整数を返します。`value` の再代入情報には上と同じ差がありました。Queneau は既定でも `--lean --assume=pure:source,unobserved-branch-polls,unobserved-forward-jumps` でもこの変更を保留しました。

## 追加検証した 6 例

2026 年 12 月 26 日に、同じ環境で 3 Cop の 6 例を追加しました。各例の元のファイルに `-a` と `-A` を別々に実行すると、どちらも同じ修正を行い、JSON に `correction.safe: true` と記録しました。Queneau は既定でも `--sources=ast,iseq,flow` でも 6 例すべてを保留しました。

### Style/RedundantReturn

```ruby
def f(x)
  return *x
end
p [f(nil), f(1), f([1, 2])]
a = [1, 2]
p f(a).equal?(a)
```

`return *x` が `x` に変わり、MRI の `splatarray true` 命令が消えました。[同じ形の修正を確認する公式 spec](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L164-L179) があります。

| 式 | 修正前 | 修正後 |
| --- | --- | --- |
| `f(nil)` | `[]` | `nil` |
| `f(1)` | `[1]` | `1` |
| `f([1, 2])` | `[1, 2]` | `[1, 2]` |
| `f(a).equal?(a)` | `false` | `true` |

同じ Cop で `return x` を `x` に変えた場合は、到達可能な命令がどちらも `getlocal_WC_0` と `leave` で、[制御フローの比較](control-flow.md#cli-での再検証)に通りました。

#### メソッドを抜ける時点の例外

2026 年 12 月 28 日の追加実験です。冒頭の 62 例の集計には含めていません。MRI 4.1.0preview2、Prism、RuboCop 1.93.0 で `rubocop -a --only Style/RedundantReturn` は次の `return true` を `true` に変更しました。

```ruby
def probe
  return true
rescue Interrupt
  :caught
end
```

普通に呼ぶと両方とも `true` を返します。`TracePoint.new(:return)` で `probe` の最初の戻りイベントに限って `Interrupt` を発生させると、修正前は `probe` が捕捉して `:caught` を返し、修正後は呼び出し側が捕捉しました。修正前の最初の `leave` は `rescue` の保護区間にあり、修正後の `leave` は区間の外にあります。

[再現用のコード](../tool/flow_check/mri/return_interrupt.rb)と[修正内容の検査](../test/lean_frames_check.rb)では、行トレースを使わずに確認しています。別途、戻りイベントのフックを使わず、計測用 MRI の `leave` の割り込み確認で一度だけ `Interrupt` を送出したときも同じ結果でした。OS からのシグナルの到着頻度を測ったものではありません。Queneau は既定と `--lean --sources=iseq,flow,guards` の両方でこの変更を保留しました。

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

末尾の `x = 42` と `x` が `42` だけになりました。戻り値はどちらも 42 です。メソッドから返った後でクロージャが読む値は 42 から 0 に変わり、出力は `[42, 42]` から `[42, 0]` になりました。

```ruby
def f
  x = binding.local_variables
  x
end
p f
```

本体が `binding.local_variables` だけになり、出力は `[:x]` から `[]` に変わりました。修正前は右辺を評価する時点で、すでに `x` がローカル変数表にあります。

### Style/ConditionalAssignment

次の 3 例では、各分岐の代入先が `if` の前に移動しました。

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

`x = if x` になると、条件の `x` は初期値が `nil` のローカル変数を読みます。修正前はメソッド `x` を呼んでいたため、出力が `1` から `2` に変わりました。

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

`a.first[0] = if a.shift` になると、`shift` で取り除く配列を代入先として先に取得します。出力は `[[1]]` から `[[]]` に変わりました。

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

`obj.x = if (p ok)` になると、`obj` を先に呼びます。修正前の最初の 4 行は `true`、`:receiver`、`false`、`:receiver`、修正後は `:receiver`、`true`、`:receiver`、`false` でした。最後の行はどちらも `[1, 2]` です。

## 呼び出しと引数

この節の修正はすべて Queneau が既定で保留しました。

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

RuboCop は `*args` を 2 か所とも `*` に、`**kwargs` を 2 か所とも `**` に変更しました。

| 呼び出し | 修正前 | 修正後 |
| --- | --- | --- |
| `f(items, *items)` | `[1]` | `[1, 2]` |
| `k(hash, **hash)` | `{one: 1}` | `{one: 1, two: 2}` |

どちらのメソッドも、第 1 引数で受け取った配列やハッシュを変更した後、残りの引数を転送します。このバージョンの MRI では、匿名の引数を使うと呼び出し元の配列やハッシュを再利用できるため、この例では修正後だけ転送先にも変更が見えました。MRI は [`anon_rest`](https://github.com/ruby/ruby/blob/v4_1_0_preview2/vm_args.c#L647) と [`anon_kwrest`](https://github.com/ruby/ruby/blob/v4_1_0_preview2/vm_args.c#L537) のフラグで匿名かどうかを区別しています。Queneau はこのフラグを比較します。

### Style/RedundantSelf と Style/MethodCallWithoutArgsParentheses

```ruby
def price
  self.catalog_price
rescue NoMethodError
  :fallback
end

p price
```

`price` 内の呼び出しを 2 通り試しました。どちらのファイルでも `catalog_price` は定義していません。

| Cop | 修正前 | 修正後 |
| --- | --- | --- |
| `Style/RedundantSelf` | `self.catalog_price` | `catalog_price` |
| `Style/MethodCallWithoutArgsParentheses` | `catalog_price()` | `catalog_price` |

修正前はどちらも `NoMethodError` を捕捉して `:fallback` を出力しました。修正後は `NameError` が発生し、この `rescue` では捕捉できませんでした。MRI は未定義の名前を呼び出したときの例外を [`VCALL` フラグ](https://github.com/ruby/ruby/blob/v4_1_0_preview2/vm_eval.c#L1029)に応じて変えます。Queneau に `--ignore=vcall` を指定すると両方とも採用しました。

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

修正前の `rescue` は `RuntimeError` を捕捉し、`:fallback` を出力しました。RuboCop が `rescue` に `StandardError` を補うと、このクラスでは `Order::StandardError`、つまり `ArgumentError` を参照します。修正後は `RuntimeError` が外に伝わりました。MRI は例外クラスの指定がない場合に[組み込みの例外クラス](https://github.com/ruby/ruby/blob/v4_1_0_preview2/prism_compile.c#L8603)を使います。

### Lint/UselessAssignment と Proc の共有

```ruby
module Example
  def self.make
    x = x = 1
    Ractor.make_shareable(proc { x })
  end
end

p Example.make.call
```

RuboCop は `x = x = 1` を `x = 1` に変更しました。修正前は `x` に再代入の可能性があるため、`Ractor.make_shareable` で `Ractor::IsolationError` が発生しました。修正後は共有に成功し、`1` を出力しました。MRI は Proc の共有に必要な環境をコピーするときに[再代入の有無を調べます](https://github.com/ruby/ruby/blob/v4_1_0_preview2/vm.c#L1604)。

### Style/CaseEquality

比較に使われるメソッドを片方ずつ定義した例です。

```ruby
class Ticket
  def self.===(value) = value == :ticket
end

p(Ticket === :ticket)
```

`Ticket === :ticket` は `true`、修正後の `:ticket.is_a?(Ticket)` は `false` を出力しました。

```ruby
value = Object.new
def value.is_a?(type) = true

p(String === value)
```

`String === value` は `false` を出力しました。修正後の `value.is_a?(String)` は `value` に定義したメソッドを呼び、`true` を出力しました。

[標準ライブラリの `pp.rb` でも確認した例](stdlib-observations.ja.md#ruby-同梱のテストでの確認)では、`::Delegator === obj` が `obj.is_a?(::Delegator)` に変わりました。`BasicObject` のインスタンスは `is_a?` を持たず、Ruby 同梱の `test_basic_object` が `NoMethodError` になりました。この観測は冒頭の 62 例とは別に集計しています。

### Style/NegatedIf

```ruby
value = Object.new
def value.! = true

puts 'ran' if !value
```

`if !value` はオブジェクトの `!` メソッドを呼び、`ran` を出力しました。修正後の `unless value` はオブジェクト自体の真偽を判定し、何も出力しませんでした。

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

このクラスは `attr_reader` の呼び出しごとに引数を記録します。修正前は `[:name]` と `[:email]` を 2 行に分けて出力しました。`attr_reader :name, :email` にまとまると、`[:name, :email]` を 1 回出力しました。どちらも 2 つの読み取り用メソッドを定義しました。

### Style/PerlBackrefs

```ruby
def Regexp.last_match(index) = :custom
/(a)/.match('a')
p $1
```

この例では意図的に `Regexp` に特異メソッドを定義しています。`$1` の値は `"a"` でした。修正後の `Regexp.last_match(1)` はそのメソッドを呼び、`:custom` を返しました。

## 名前の衝突

変更先の名前がすでに別の意味を持つ例と、変数名がハッシュのキーにもなる例です。Queneau はこの節の修正をすべて既定で保留しました。

### Naming/BinaryOperatorParameterName

```ruby
class Box
  def other = 10
  def +(amount) = amount + other
end

p(Box.new + 3)
```

引数の名前が `other` に変わりました。修正前の `amount + other` は `other` メソッドを呼び、結果は `13` でした。修正後の `other + other` は引数の値を 2 回使い、結果は `6` でした。

同じファイルで `+` の本体だけを変えた 2 例も試しました。

| 修正前の本体 | 修正後の本体 | 修正前の出力 | 修正後の出力 |
| --- | --- | --- | --- |
| `{ amount: }` | `{ other: }` | `{amount: 3}` | `{other: 3}` |
| `[1].map { \|other\| amount + other }` | `[1].map { \|other\| other + other }` | `[4]` | `[2]` |

上の例では、値を省略したハッシュのキーも変わりました。下の例では、修正後の加算の両辺がブロックの引数を参照しました。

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

`rescue => err` が `rescue => e` に、`err.message` が `e.message` に変わりました。修正前は `oops`、`original` の順に出力しました。修正後は引数 `e` に例外が代入され、`oops` を 2 回出力しました。

```ruby
e = :before
[1].each do
  raise 'oops'
rescue => err
  puts err.message
end
p e
```

ブロックの中で同じ修正が行われると、外側の変数 `e` に例外が代入されました。最初の出力はどちらも `oops` でした。最後の `p e` の出力は `:before` から `#<RuntimeError: oops>` に変わりました。

### Lint/UnusedMethodArgument

```ruby
def _x = :method
def read(x) = _x

p read(42)
```

`read(x)` が `read(_x)` に変わりました。修正前は `_x` メソッドの戻り値 `:method`、修正後は引数の値 `42` を出力しました。

### Lint/UnusedBlockArgument

```ruby
_x = :outer
p [42].map { |x| _x }
```

ブロックの `|x| _x` が `|_x| _x` に変わり、結果は `[:outer]` から `[42]` に変わりました。

### Style/SingleLineBlockParams

この例だけ、次の設定を追加して Cop を有効にしました。

```yaml
Style/SingleLineBlockParams:
  Enabled: true
```

```ruby
def acc = 10
p [3].reduce(0) { |a, b| a + b + acc }
```

修正後のブロックは `{ |acc, elem| acc + elem + acc }` でした。最後の `acc` は修正前は `10` を返すメソッドを呼び、修正後は初期値が `0` のブロック引数を参照しました。結果は `13` から `3` に変わりました。

## 名前を使った参照

この節の最初の 5 例はローカル変数の名前に依存します。Queneau は既定で 5 例とも採用し、`--compare=local-variable-names` を指定すると保留しました。

### Lint/UnusedMethodArgument

```ruby
def lookup(x)
  p local_variables
  eval('x')
end

p method(:lookup).parameters
p lookup(42)
```

| 確認したもの | 修正前 | `x` が `_x` に変わった後 |
| --- | --- | --- |
| `method(:lookup).parameters` | `[[:req, :x]]` | `[[:req, :_x]]` |
| `local_variables` | `[:x]` | `[:_x]` |
| `eval('x')` | `42` | `NameError` |

`eval` に渡す文字列は変わりませんでした。

### Lint/UnusedBlockArgument

```ruby
def build
  proc { |x| local_variables }
end

p build.parameters
p build.call(42)
```

ブロック引数が `_x` になりました。1 行目の出力は `[[:opt, :x]]` から `[[:opt, :_x]]` に、2 行目は `[:x]` から `[:_x]` に変わりました。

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

`rescue` の `err` が `e` に変わり、`binding` に渡すシンボルは `:err` のままでした。修正前は `true` と `[:err]`、修正後は `false` と `[:e]` を出力しました。

### Naming/BinaryOperatorParameterName

```ruby
class Box
  def other = 10
  def +(amount) = binding.local_variable_get(:amount)
end

p(Box.new + 3)
```

引数の名前が `other` に変わり、参照する名前は `:amount` のままでした。修正前は `3` を出力し、修正後は `NameError` が発生しました。`+` の本体を `eval('amount')` に変えた例も同じ結果でした。

### Lint/UselessAssignment と eval

```ruby
def run
  token = 42
  eval('token')
end

p run
```

`token = 42` が `42` に変わりました。修正前は `42` を出力し、修正後は `NameError` が発生しました。この例では代入自体がなくなるため、Queneau は既定で保留しました。

## ソースの表記

行番号やファイル、構文木を読み取るコードで差が出た例です。最後の例ではファイル内のコメントに差が出ました。

### Layout/EmptyLines

```ruby
p __LINE__


p __LINE__
```

2 つの空行のうち 1 つが削除されると、2 回目に出力する行番号が `4` から `3` に変わりました。1 回目はどちらも `1` でした。Queneau は既定でも `--sources=iseq` を指定しても採用し、`--compare=line-numbers` を指定すると保留しました。

### Layout/SpaceAroundOperators

```ruby
x=1
p DATA.pos
__END__
foo
```

このファイルをメインスクリプトとして実行すると `23` が出力されました。`x=1` が `x = 1` になると `25` に変わりました。`__END__` より後のデータは同じですが、`DATA.pos` はファイルの先頭からのバイト数を返します。Queneau では `__END__` を含むファイルは対象外です。

### Layout/TrailingWhitespace

1 行目の `:a` の直後に全角スペース（U+3000）があります。コピー時に行末の文字が失われないように、修正前のファイルを作るコマンドを示します。

```sh
ruby -e 'File.write("example.rb", "key = :a\u3000\np key.to_s.codepoints\n")'
```

MRI は全角スペースをシンボル名の一部として扱い、出力は `[97, 12288]` でした。RuboCop がこの文字を削除すると `[97]` になりました。Queneau は既定で保留しました。

### Style/RedundantRegexpEscape

```ruby
p /\!/.source
```

正規表現が `/!/` に変わりました。`Regexp#source` が返した文字列は、修正前はバックスラッシュと `!` の 2 文字、修正後は `!` の 1 文字でした。Queneau は既定で保留しました。

### Style/HashSyntax

```ruby
def defaults
  { :limit => 10 }
end

entry = Ruby::Prism.find(method(:defaults)).body.body.first.elements.first
p entry.operator.length
```

`{ :limit => 10 }` が `{ limit: 10 }` に変わっても、`defaults` が返すハッシュは同じです。このコードはメソッドの構文木も調べています。`entry.operator` が `"=>"` から `nil` に変わったため、修正前は `2` を出力し、修正後は `NoMethodError` が発生しました。Queneau は既定で採用し、`--sources=ast --parsers=prism` を指定すると保留しました。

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

`when` から `then` までが `when /linux/, /darwin/ then` に変わりました。どちらの出力も `matched` でした。修正後のファイルには 2 つのコメントが残っていませんでした。Queneau はコメントの差を検出して保留しました。

## 計測と文書生成

この 4 例で観測したのはトレース、カバレッジ、例外の表示、生成した文書の差です。Queneau は既定で 4 例とも採用しました。各例に差を検出できた設定を 1 つずつ記載しています。

### Style/IfUnlessModifier

```ruby
def active? = true
def run = 42

if active?
  run
end
```

次のコマンドで修正前後の行イベントを記録しました。

```sh
ruby -e "
  lines = []
  trace = TracePoint.new(:line) { |e| lines << e.lineno if e.path.end_with?('example.rb') }
  trace.enable { load './example.rb' }
  p lines
"
```

条件式が `run if active?` にまとまると、行番号の列は `[1, 2, 4, 5]` から `[1, 2, 4]` に変わりました。Queneau は `--compare=trace-events` を指定すると保留しました。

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

次のコマンドで分岐カバレッジを測りました。

```sh
ruby -rcoverage -e "
  Coverage.start(branches: true)
  load './example.rb'
  p Coverage.result.values.first[:branches]
"
```

`unless flag` が `if flag` に変わり、分岐の中身が入れ替わりました。両方とも `:yes` を出力しました。実行回数が 1 の分岐は、修正前は `:unless` の `:else`、修正後は `:if` の `:then` でした。Queneau は `--compare=node-ids` を指定すると保留しました。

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

`self.missing(1)` が `missing(1)` に変わりました。両方とも `NoMethodError` を捕捉しました。バックトレースの先頭に対応するノード ID は `3` から `1` に変わりました。エラー表示で下線が付いた範囲は、修正前は `.missing`、修正後は `missing` でした。Queneau は `--compare=node-ids` を指定すると保留しました。

### Lint/LiteralAsCondition

```ruby
# Documentation for Example
module Example end if false
```

RDoc 8.1.0 で修正前後の文書をそれぞれ新しいディレクトリに生成しました。

```sh
rdoc -q --no-search-index -o doc1 example.rb
bundle exec rubocop -a --only Lint/LiteralAsCondition --format json --cache false example.rb
rdoc -q --no-search-index -o doc2 example.rb
```

修正前は条件が偽なので、実行時に `Example` は定義されません。修正後はコメントが残り、モジュール宣言がなくなりました。RDoc は修正前のファイルから `doc1/Example.html` を生成しました。修正後は `doc2/Example.html` を生成しませんでした。Queneau は `--sources=ast --parsers=prism` を指定すると保留しました。
