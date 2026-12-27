# 文字列補間の一部だけが消えるとき

`queneau --diff --assume=literal-interpolation` は、補間する定数の表示が通常の Ruby と同じで、一時的な値を作る過程に外から見える作用がないと仮定します。途中に残る式は、呼び出しの順序と回数も比較します。

```ruby
"#{first}:#{1}:#{second}:#{2}"
"#{first}:1:#{second}:2"
```

`first` と `second` の戻り値や純粋性を宣言する必要はありません。どちらの式も同じ時点で一度ずつ評価するからです。`first` が例外を投げれば `second` は呼ばれません。`first` が可変文字列を返し、`second` がその文字列に追記する場合もあります。

```ruby
s = +"a"
change = -> { s << "b"; "k" }
"#{s}:#{1}:#{change.call}:#{2}"  # "ab:1:k:2"
```

先頭の文字列を補間した時点で `"a"` と記録すると結果を誤ります。そこで、固定と分かる部分をバイト列に展開し、動的な式の値は最後の連結まで参照で保持します。

## どこまでを仮定するか

* 整数、`nil`、真偽値、シンボル、範囲や配列の表示に標準の `to_s` や `inspect` が使われます。省略する変換と一時オブジェクトの生成は成功し、外から観測できる副作用がありません。たとえば `Integer#to_s` がログを出す場合や、呼び出し回数を計測する場合はこの前提から外れます。
* 連結する文字列のエンコーディングに互換性があり、固定部分をまとめても結果のエンコーディングが同じです。最終的な生成は新しい可変文字列を返すか、同じ状態で同じ例外を投げます。その結果は、連結に渡した値とバイト列、実行時の状態に依存します。
* 残る式の各命令は、自分の引数より下にある一時的な値を読んだり書き換えたりしません。式自身が保持する参照を介した副作用は残ります。通常の命令が消費する値と生成する値の個数も前提に含みます。

`--assume=string-conversion` とは別に指定します。`to_s` が文字列を返すという条件だけでは、その内容や呼び出しを省いたときの作用は決まりません。

## Lean が確認すること

1. [リテラルの対応](../tool/flow_check/SiteCatalog.lean)を両方の IBF から作ります。同じ側で二つの項目に同じ番号を与える対応を拒否し、元の全項目が参照先も含めて変換後の表から読めることを再検査します。文字列の状態、バイト列、エンコーディング、配列や範囲に含まれる参照も対象です。たとえば同じ内容の範囲 `1..2` が別々の項目として二つ現れたときは、表の中でも別々の番号を割り当てます。`Site.Catalog.separates` はこの区別が残ることを証明します。
2. [変換する値](../tool/flow_check/SiteLiteral.lean)と[配列の各要素](../tool/flow_check/SiteArrayText.lean)を命令と表から読み直します。たとえば `:hi` の直接補間は `hi`、配列内では `:hi` です。`nil..nil` も直接補間では `..`、配列内では `nil..nil` です。[シンボル配列の表示が変わる例](safe-autocorrection.ja.md#シンボルの配列とハッシュを補間する場合)は保留します。
3. [補間の各部分](../tool/flow_check/SitePieces.lean)を、固定のバイト列と残る式の命令列の並びに直して比較します。浮動小数点数とハッシュの文字列化、未対応のエスケープや文字コードは推測しません。補間がすべて消える場合、結果が凍結済みか、最初の変更で警告が出る `chilled` に変わる案も保留します。
4. [各部分を合成する定理](../tool/flow_check/SitePieceMeaning.lean)に、[文字列を扱う命令](../tool/flow_check/BodyPieceOps.lean)、[配列の生成](../tool/flow_check/BodyArrayText.lean)、[動的な式の実行](../tool/flow_check/BodyPieceFrames.lean)の証明を渡します。一つの式の途中で失敗すると、それより後の部分と最後の連結を実行しません。結果と状態、例外、割り込みの履歴をファイル全体の検証に引き継ぎます。

対象のコードを走らせて上の前提の成立を調べる機能はありません。Lean の定理が扱うのは、これらの前提を満たす実行モデルです。MRI の C 実装やメモリ不足、トレースの一般的な一致は証明の範囲外です。

## RuboCop 1.93.0 の修正案

2026 年 12 月 27 日に MRI 4.1.0preview2（`30054fe83a`、Prism）、Lean 4.24.0 で測定しました。`Lint/LiteralInInterpolation` の公式 spec の修正前のソースに `-a` と `-A` を個別に適用しました。対象は同じ 368 組で、両モードの結果も同じでした。単位は修正前後の組で、一つの組に複数の補間を含む場合があります。

| ファイルの指定 | `--lean --sources=iseq,flow,guards` | `literal-interpolation` を追加 | 動的な式が残る追加分 | 補間が消える追加分 |
| --- | ---: | ---: | ---: | ---: |
| 元の入力 | 15 | 72 | 57 | 0 |
| `frozen_string_literal: true` | 16 | 73 | 57 | 0 |
| `frozen_string_literal: false` | 40 | 180 | 57 | 83 |

追加分は全件、Queneau が同じ修正を再現し、各入口から必要な前提を列挙できました。`true` と `false` の行は、元の入力にそれぞれ指定を加えて再計測した別の実験です。

[変換命令の減った 326 組](string-effects.ja.md#326-組での内訳)のうち、指定なしで通常の可変文字列同士だった 126 組が、追加の 57 組と保留の 69 組に分かれます。57 組のうち 20 組が配列、残りが整数、真偽値、`nil`、シンボル、範囲の補間です。保留分の内訳はハッシュ 54 組、シンボル配列 8 組、浮動小数点を含む 6 組、`__FILE__` の命令を含む 1 組です。

[固定した 18 ファイル](../tool/flow_check/mri/interpolation.rb)で `--commit=all` と `--verify=all` を通したところ、表示または文字列の状態が変わる 5 ファイルが保留され、13 ファイルが変更されました。計測用 MRI では同じ例について、入力 7 通り、修正前後、命令の特殊化の有無、分岐での割り込み注入の有無を組み合わせた 1,008 回の実行で、結果と副作用、分岐の観測を照合しました。

## 再現方法

[公式 spec の抽出](../tool/cop_audit/README.md#公式-spec-の抽出)と同じ `$out` を使います。抽出した Ruby コードはコンパイルまでで、実行は固定のテスト用コードに限ります。

```sh
root=$PWD
out=$(cd "$out" && pwd)
mkdir -p "$out/interpolation"
jq -c 'select(.cop == "Lint/LiteralInInterpolation")' \
  "$out"/{parser,index-parser}_{prism,whitequark}.jsonl > "$out/interpolation/rows.jsonl"
(cd tool/flow_check && lake build flow-check)
(
  cd "$out/interpolation" || exit 1
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n' > .rubocop.yml
  for state in none true false; do
    jq -c --arg s "$state" 'if $s == "none" then . else
      .versions |= map("# frozen_string_literal: " + $s + "\n" + .) end' rows.jsonl > "$state.jsonl"
    BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$root/tool/cop_audit/entry_report.rb" \
      literal-interpolation example.rb "$state.jsonl" > "$state.json"
    jq '.summary' "$state.json"
  done
)
```
