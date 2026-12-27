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

## どこまで同じ条件を使うか

宣言は指定したファイル群の同名の呼び出しに共通です。`returns` は受け手の種類や引数の値を限定しません。位置引数を持つ呼び出しを含み、キーワード、ブロック、引数の展開は対象外です。例えば `x.to_i(2).to_i` の最後の呼び出しは省けますが、`x.to_i.to_i(2)` の最後には引数があります。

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

[`string-conversion`](assumptions.ja.md#string-conversion) が `to_s` の結果に要求する「文字列」にはサブクラスも含まれます。`x.to_s.to_s` の 2 回目を省くために、これを暗黙に `returns:to_s:String` として使うことはありません。`NilClass`、`TrueClass`、`FalseClass` は型指定の対象外です。同じ名前に異なる戻り値の型を指定した場合、または戻り値の型と `identity` の型が矛盾する場合はエラーになります。

## Lean 4 と実機で確かめたこと

[命令の読み取り](../tool/flow_check/SiteIdentity.lean)では、両側に残る命令に続いて、同一性を保つ呼び出しと、決して飛ばない分岐を任意個並べられます。各命令の位置と分岐先を調べ、区間の途中に別の経路から入れる場合には、その入口にも対応が必要です。

[結果の型](../tool/flow_check/BodyIdentity.lean)は呼び出し後の状態で判定します。正常に戻ったときのスタック先頭を使うため、処理中に生成されたオブジェクトも扱えます。例外の経路では型に関する仮定を使いません。`Site.Exec.SameValue.through` が各操作の前後で同じオブジェクトが残ることを、[`Site.Exec.Stack.Typed.binary`](../tool/flow_check/BodyIdentityRuntime.lean) が対応するファイルの各入口から実行が一致することを証明します。

[この実行モデル](../tool/flow_check/BodyIdentityVM.lean)では型を宣言した呼び出しを共通の外部処理として扱います。途中の状態変更と例外はその処理が返す結果に含められます。処理の内部で使用する Ruby の実装や個々の割り込み位置までこの定理で調べるわけではありません。複数の規則が混在する場合には[共通の定理と各区間の条件](whole-iseq.ja.md)を使います。

[計測用の MRI](../tool/flow_check/mri/identity.rb)で `fetch_value&.to_a.to_a` と `fetch_value` を `rescue` と `ensure` の中で比較しました。通常の配列、凍結した配列、取得中の例外、後続処理の例外、`nil`、サブクラス、記録する特異メソッド、例外を投げる特異メソッドの 8 入力を両側で試し、分岐で割り込みを入れる場合を含めて 32 回です。

`nil` を返した場合、元の式では最初の `to_a` だけを飛ばし、最後の `nil.to_a` で空の配列を作ります。修正後には `nil` が残ります。最初の分岐の割り込み確認で `Interrupt` を発生させると、元の式だけが `rescue Interrupt` に入ります。`returns:fetch_value:Array` が必要になる具体例です。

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
