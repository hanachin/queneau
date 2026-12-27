# 同じオブジェクトを返す呼び出しを省く

`x.to_i.to_i` を `x.to_i` にするとき、最初の `to_i` は残ります。ここでログを書いても例外を投げても、前後とも同じだけ実行します。2 回目まで到達する場合だけ、次の二つが必要です。

| 宣言 | 引き受ける条件 |
| --- | --- |
| `returns:to_i:Integer` | `to_i` が正常に戻るときの値のクラスがちょうど `Integer` である |
| `identity:Integer:to_i` | `Integer` への引数なしの `to_i` が必ず正常に終了して、何も変えずに受け手自身を返す。例外、副作用、追加の割り込み確認もない |

```sh
queneau --assume=returns:to_i:Integer,identity:Integer:to_i --diff
```

型がコードから分かれば一つで済みます。`42.to_i` には `identity:Integer:to_i` だけで十分です。`[work].to_a` も `identity:Array:to_a` だけで検証でき、`work` と配列の生成は残ります。逆に `x.convert&.run` を `x.convert.run` にするだけなら `returns:convert:Array` だけで足ります。

## 戻り値の宣言を絞る

`Array.new(n).to_a` と `Hash.new(n).to_h` が同じファイルにあるとき、すべての `new` に一つの戻り値の型を指定することはできません。定数の参照先を区別して次のように書けます。

```sh
queneau --diff \
  --assume=returns:Array.new/1:Array,identity:Array:to_a \
  --assume=returns:Hash.new/1:Hash,identity:Hash:to_h
```

| 宣言 | 対象にする呼び出し |
| --- | --- |
| `returns:lookup/1:Array` | 受け手を問わず位置引数が一つの `lookup` |
| `returns:Hash.new/1:Hash` | `Hash.new(default)`。`::Hash.new(default)` は含まない |
| `returns:::Hash.new/1:Hash` | `::Hash.new(default)`。`returns:` の後ろに `::Hash` が続く |
| `returns:App::Box.make/2:Array` | `App::Box.make(left, right)` |
| `returns:Hash.new/0/block:Hash` | `Hash.new { \|h, k\| h[k] = [] }` |
| `returns:Hash.[]/0/kw/foo:Hash` | `Hash[foo: value]` |
| `returns:Integer/1/kw/exception=true:Integer` | `Integer(text, exception: true)`。`false` や不明な値が届く場合は保留 |

`/` の直後の数は位置引数の個数です。続けて、直接渡すブロックがあれば `/block`、キーワードがあれば `/kw/名前/名前` と呼び出しの順に並べます。`=true`、`=false`、`=nil` を付けると、その値が届くことも条件になります。省略した要素は「なし」です。可変長引数の展開、キーワードの展開、`&proc` などでブロックを渡す呼び出しはこの対象外です。

定数のパスは読み出す命令で確認します。`Hash` がどのオブジェクトに解決され、その `new` が何を返すかは利用者が引き受ける条件です。[サブクラスが見える場所で `Hash.new(0).to_h` の結果のクラスが変わる例](safe-autocorrection.ja.md#定数の参照先と戻り値の型)があります。`returns:Hash.new/1:Hash` はこの例では成り立ちません。

`Integer("x", exception: false).to_i` の値は `0` で、最後の `.to_i` を外すと `nil` です。RuboCop 1.93.0 の `Lint/RedundantTypeConversion` はこの例を修正せず、`exception: true` のときは修正を提案しました。`returns:Integer/1/kw/exception:Integer` のように値を省くと、`false` の場合も `Integer` が返ると仮定するので、このコードには使えません。

## どこまで同じ条件を使うか

宣言は指定したファイル群の同名の呼び出しに共通です。`returns:to_i:Integer` のようにメソッド名だけを指定した場合、受け手の種類や引数の値を限定しません。位置引数を持つ呼び出しを含み、キーワード、ブロック、引数の展開は対象外です。例えば `x.to_i(2).to_i` の最後の呼び出しは省けますが、`x.to_i.to_i(2)` の最後には引数があります。

`identity` は受け手のクラスとメソッド名の両方を指定します。サブクラスまで含めると、次の例で同一性が変わります。

```ruby
a = Class.new(Array).new
a.is_a?(Array)    # true
a.to_a.equal?(a)  # false
```

`Array` 自身でも次のように呼び出しの有無が観測できます。

```ruby
a = []
events = []
a.define_singleton_method(:to_a) { events << :convert; self }
a.to_a.equal?(a)  # true
events            # [:convert]
```

この場合に破れるのは `identity` の「何も変えない」という部分です。対象ファイル内に `using` の呼び出しが見える場合、この検査は保留します。外部の定義、特異メソッド、実行時のメソッドの入れ替え、TracePoint などを網羅的に検出する機能はありません。

[`string-conversion`](assumptions.ja.md#string-conversion) が `to_s` の結果に要求する「文字列」にはサブクラスも含まれます。`x.to_s.to_s` の 2 回目を省くために、これを暗黙に `returns:to_s:String` として使うことはありません。`NilClass`、`TrueClass`、`FalseClass` は型指定の対象外です。対象の呼び出しが重なる宣言に異なる戻り値の型を指定した場合、または戻り値の型と `identity` の型が矛盾する場合はエラーになります。

## Lean 4 と実機で確かめたこと

[命令の読み取り](../tool/flow_check/SiteIdentity.lean)では、両側に残る命令に続いて、同一性を保つ呼び出しと、決して飛ばない分岐を任意個並べられます。各命令の位置と分岐先を調べ、区間の途中に別の経路から入れる場合には、その入口にも対応が必要です。

[結果の型](../tool/flow_check/BodyIdentity.lean)は呼び出し後の状態で判定します。正常に戻ったときのスタック先頭を使うため、処理中に生成されたオブジェクトも扱えます。例外の経路では型に関する仮定を使いません。`Site.Exec.SameValue.through` が各操作の前後で同じオブジェクトが残ることを、[`Site.Exec.Stack.Typed.binary`](../tool/flow_check/BodyIdentityRuntime.lean) が対応するファイルの各入口から実行が一致することを証明します。

[この実行モデル](../tool/flow_check/BodyIdentityVM.lean)では型を宣言した呼び出しを共通の外部処理として扱います。途中の状態変更と例外はその処理が返す結果に含められます。処理の内部で使用する Ruby の実装や個々の割り込み位置までこの定理で調べるわけではありません。複数の規則が混在する場合には[共通の定理と各区間の条件](whole-iseq.ja.md)を使います。

[計測用の MRI](../tool/flow_check/mri/identity.rb)で `fetch_value&.to_a.to_a` と `fetch_value` を `rescue` と `ensure` の中で比較しました。通常の配列、凍結した配列、取得中の例外、後続処理の例外、`nil`、サブクラス、記録する特異メソッド、例外を投げる特異メソッドの 8 入力を両側で試し、分岐で割り込みを入れる場合を含めて 32 回です。

`nil` を返した場合、元の式では最初の `to_a` だけを飛ばし、最後の `nil.to_a` で空の配列を作ります。修正後には `nil` が残ります。最初の分岐の割り込み確認で `Interrupt` を発生させると、元の式だけが `rescue Interrupt` に入ります。`returns:fetch_value:Array` が必要になる具体例です。

### 引数の計算中に受け手が変わる場合

`Receiver.make(self, enabled: true, tail: touch)` では、`Receiver` を読み、位置引数と `enabled` の値を積んだ後で `touch` を実行します。`touch` の中で `Receiver` が別の定数値に変わっても、呼び出しに使うのは先に読み込んだオブジェクトです。

[`Signature.exact_size`](../tool/flow_check/SiteSignatures.lean) が IBF から得た引数の個数とキーワード名、ブロックの有無を確認します。IBF の個数にはキーワードの値も含まれます。この例ではスタックの先頭を 0 として受け手は深さ 3、`enabled` は深さ 1 です。

[`Delivery.operands`](../tool/flow_check/BodyDelivery.lean) は実行がこの呼び出しに来るたびに、指定された位置にその定数の読み出し結果と指定したキーワード値があることを導きます。[すべての流入辺](entry-conditions.ja.md#分岐で選ばれた値と繰り返し)をたどります。値の条件に任意のメソッドの返り値を流用することはできません。成功した外部処理が規定の個数の値だけを消費して結果を積むこと、必要なスタック位置を割り込み処理が正常に戻った場合に保つことなどが前提です。ブロックを直接渡す場合は[子の ISeq とその内部](../tool/flow_check/BodyBlocks.lean)の一致も確認します。外部メソッドが実際に何回ブロックを呼ぶかを推論する検査は行いません。

[計測用の 8 組](../tool/flow_check/mri/dispatch_values.rb)では、戻り値の取得、2 回のブロック呼び出し、引数とブロックの例外、定数の差し替え、割り込みなどを含む 12 通りの入力で比較しました。特殊化の有無、割り込みなしと 1・2 回目の確認地点への注入、前後の両方を合わせて **1,152 回**です。受け手と値の条件を確認できた 5 組について、前提を守った場合はオブジェクトの同一性、途中の操作、例外、観測した確認地点が一致しました。戻り値を `nil`、サブクラス、特異メソッドを持つ配列にした場合は、それぞれ確認地点、同一性、呼び出しの記録に差が出ました。

```sh
cd tool/flow_check
ruby mri/dispatch_values.rb "$MRI/miniruby"
```

## 公式 spec での追加採用数

MRI 4.1.0preview2、RuboCop 1.93.0、Lean 4.24.0 で、[公式 spec から抽出した 12,228 入力](../tool/cop_audit/README.md)に同一設定で `-a` と `-A` を別々に実行しました。分母は各モードで変更があった組です。同じ元の入力を使うため、両列を合計することはできません。

| `--lean` と一緒に指定した前提 | `-a` の 6,885 組 | `-A` の 10,232 組 | 前提なしからの増加 |
| --- | ---: | ---: | --- |
| なし | 3,404 | 3,500 | なし |
| 10 個の `identity` | 3,472 | 3,568 | 68 / 68 |
| 上記に 10 個の変換メソッドの戻り値を追加 | 3,552 | 3,654 | 148 / 154 |
| さらに 8 個の大文字で始まるメソッドの戻り値を追加 | 3,660 | 3,762 | 256 / 262 |

最後の条件では `Lint/RedundantTypeConversion` が 255 組、`Lint/SymbolConversion` が 1 組です。`-A` だけの増加は `Lint/RedundantSafeNavigation` の 6 組で、例えば `foo.to_i&.zero?` から `&.` を外す変更です。この 6 組は戻り値だけで足ります。個別にファイルとして検査した追加分 262 組のすべてで `Typed.binary` の適用条件と[ファイルの入口条件](entry-conditions.ja.md)を確認しました。

`--lean` を省く通常の比較でも、最後の条件で `-a` は 3,428 → 3,684、`-A` は 3,520 → 3,782 でした。同じ前提を使った [Rails と RSpec の再実行](extensions.ja.md)では `-a` の 652 組と 401 組、`-A` の 1,581 組と 475 組のいずれでも増加はありませんでした。

**宣言が成立すると仮定した場合の数**です。例えば MRI では `require 'bigdecimal'` だけの環境で `BigDecimal("1")` に `to_d` がなく、`require 'bigdecimal/util'` の後には自身を返しました。`Array` に対する `to_a` なども、上記のとおり受け手の型だけでは判断できません。

### 再現手順

[抽出手順](../tool/cop_audit/README.md)で作成した `root`、`tool`、`out`、入力 4 ファイルの `"$@"` と `replay` ディレクトリを使います。以下の `identity`、`conversion`、`all` が表の 2〜4 行目です。

```sh
pairs='String:to_s Integer:to_i Float:to_f Rational:to_r Complex:to_c Array:to_a Hash:to_h Symbol:to_sym BigDecimal:to_d Set:to_set'
identity=
returns=
for pair in $pairs; do
  identity="$identity,identity:$pair"
  returns="$returns,returns:${pair#*:}:${pair%:*}"
done
identity=${identity#,}
conversion="$identity$returns"
all="$conversion"
for name in String Integer Float Rational Complex Array Hash BigDecimal; do
  all="$all,returns:$name:$name"
done
(
  cd "$out/replay" || exit 1
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tool/assumptions.rb" \
    --lean --assume="$all" --replay example.rb "$@" > "$out/identity.jsonl"
)
jq -s '
  ["safe_mode","all_mode"][] as $m |
  map(select(.[$m].after)) |
  [$m, length,
   (map(select(.[$m].before|startswith("prism_")))|length),
   (map(select(.[$m].after|startswith("prism_")))|length)]
' "$out/identity.jsonl"
```

## 呼び出しを絞った場合の追加記録

2026 年 12 月 27 日に、上と同じバージョンで `Lint/RedundantTypeConversion` の入力を取り出して、`NewCops: enable` で再実行しました。`-a` と `-A` は同じ **343 組**です。`--lean` 単独では 0 組で、上の 28 個の宣言では 255 組、[23 個の宣言](../tool/cop_audit/result-assumptions.txt)を追加した場合は **343 組**を採用しました。追加の 88 組を、必要だった宣言で分けると次のようになります。

| 追加した戻り値の条件 | 組数 |
| --- | ---: |
| `String`、`Array`、`Hash`、`Set` の `new` または `[]`。相対参照と絶対参照を別に指定 | 64 |
| `Integer`、`Float`、`Rational`、`Complex`、`BigDecimal` に位置引数一つと `exception: true` | 20 |
| `inspect`、`to_json` はちょうど `String` を返す | 4 |

各組の必要な宣言だけを指定し直しても、検証と RuboCop の提案からの取り込みを再現できました。259 組は `Typed.binary` で扱えます。残る 84 組では呼び出し時点の条件を使う `Context.Scheme.file` で、対象のファイル全体の入口条件を取得しました。すべて、対象の宣言を満たすと仮定した結果です。例えば上の `App::Hash` や、[整数を返す `inspect`](safe-autocorrection.ja.md#定数の参照先と戻り値の型)に同じ宣言を使うと、動作が変わる修正を採用し得ます。

[抽出手順](../tool/cop_audit/README.md)の `root`、`tool`、`out`、入力 4 ファイルの `"$@"` と `enabled` ディレクトリを使っています。

```sh
jq -c 'select(.cop == "Lint/RedundantTypeConversion")' "$@" > "$out/conversions.jsonl"
(
  cd "$out/enabled" || exit 1
  base=$(grep -E '^(identity|returns):' "$tool/spec-assumptions.txt" | paste -sd, -)
  more=$(paste -sd, "$tool/result-assumptions.txt")
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tool/entry_report.rb" \
    "$base,$more" example.rb "$out/conversions.jsonl" > "$out/conversions.json" || exit 1
  jq '.summary, (.changes | map(select(.typed)) | length)' "$out/conversions.json"
)
```
