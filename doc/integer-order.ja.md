# 整数の比較で左右を入れ替える

```sh
queneau --diff --assume=integer-order:mon
```

`12 < mon` と `mon > 12` で呼び出されるメソッドは異なります。`integer-order:mon` は、この比較で `mon` が整数で、整数同士の `==`、`!=`、`<`、`>`、`<=`、`>=` は通常の比較として動作するという前提です。比較自体には観測できる副作用、例外、割り込み確認がないことを含みます。この前提を既定では使いません。

名前は対象範囲全体に適用します。`integer-order:length` は `1 < proxy_opts.length` のような呼び出しにも使えます。実際に値を作る命令から、ローカル変数名、インスタンス変数名、または最後に呼び出すメソッド名を確認します。`length` という名前だけから、配列のメソッドが呼ばれるとは分かりません。

`0 < arguments.length` から `arguments.length.positive?` までを一度に検査する場合は、`--assume=numeric-predicates,integer-order:length` を使います。[一つの呼び出しに二つの規則を使う条件](ordered-predicates.ja.md#二つの宣言が必要な理由)と[途中の版がない場合の Git 検証](ordered-predicates.ja.md#git-履歴のどこから検証できるか)も記録しています。

`0 > sec` を `sec.negative?` に変えるときは、`numeric-predicates` と `integer-order:sec` があれば同じ読み出しに `number:sec` を重ねる必要はありません。初版がすでに `sec < 0` なら必要な前提が変わります。[両端と親子の違い](timeout-comparison.ja.md#どこから検証するか)に `Timeout.timeout` の検査例があります。

## 評価順が変わる範囲

一方の式が MRI の命令で直接積まれる小整数であれば、他方の式の評価中にスタックの下にその整数がある場合とない場合を比較できます。メソッドの呼び出し同士は入れ替えません。`12 < measure(42)` では、`measure(42)` の正常な戻り値だけに整数の条件があります。評価中の書き込みや例外は両側で同じように起きる必要があります。`measure(41) > 12` のように引数まで変わると保留します。

[命令の検査](../tool/flow_check/SiteExchange.lean)は、比較演算子の ID、引数とフラグ、動かした整数の値と他方の式を調べます。整数の参照順が変わる場合は、IBF 内の即値整数を、型と値を含むレコードのまま並べ替えます。`integers_perm` はこの列の置換であることを、`reserved_slot` は移した参照で同じ整数を読むことを示します。ほかの命令から同じ値を参照している場合にも、比較の対象として残ります。

[`Integers.established`](../tool/flow_check/BodyExchange.lean) は[式の評価をまたいでリテラルが動く場合の証明](entry-conditions.ja.md#式の評価をまたいでリテラルが動く場合)を使います。式の評価が途中で止まれば、どちらの比較も実行されません。評価が成功した場合は、左右それぞれの整数演算の意味と整数の順序から、結果と後続の状態が一致することを導きます。呼び出した処理が自分の引数よりも下のスタックを観測しないことなどを仮定します。

## 値の型が違う例

```ruby
class Alternative
  def coerce(value)
    [value, 17]
  end

  def >(_other)
    false
  end
end

x = Alternative.new
12 < x  # true
x > 12  # false
```

MRI 4.1.0preview2 では `Integer#<` から `coerce` が呼ばれます。後の式では `Alternative#>` が呼ばれます。比較を条件に使うと分岐先に加えて割り込み確認の有無も変わります。[計測用 MRI の実験](../tool/flow_check/mri/ordering.rb)では 6 種類の比較について、整数の大小・等値、評価途中と後続での例外、割り込み、上の例を含めて、MRI の既定のコンパイル設定と `specialized_instruction: false` で各 148 回実行しました。

## 入れ子になった比較

```ruby
2 == combine(1 == first_value, 3 < count)
combine(first_value == 1, count > 3) == 2
```

RuboCop の `Style/YodaCondition` で 3 箇所を直すと、外側の比較の中で 2 個の引数も変わります。[検査器](../tool/flow_check/SiteSeries.lean)は外側を先に移し、次に第 1 引数、第 2 引数を直す中間命令列を組み立てます。各段階の出力が次の入力と、最後の出力が変更後の区間と、周囲の命令も含めて一致する必要があります。[Lean の定理 `Series.compose`](../tool/flow_check/SiteMeaning.lean) はこの接続と各段階の実行の一致から、全体の実行の一致を導きます。現在この形で候補を作るのは、途中に分岐がない整数比較の区間です。

第 1 引数で例外が起これば、第 2 引数や `combine` は実行されません。第 2 引数まで進んだ場合は、**第 1 引数の評価後も** `count` が整数である必要があります。[入口からの検証](../tool/flow_check/BodyRequirements.lean)では、各段階で先に実行される命令を取り出し、対象のローカル変数への書き込みがないことを調べます。呼び出した処理が外からその変数を書き換えないことも仮定します。

[実験](../tool/flow_check/mri/ordered_arguments.rb)では、`count` に `4` を渡し、`first_value` の中で `binding` を通じて上の `Alternative.new` に差し替えました。第 2 引数の値は変更前が `true`、変更後が `false` です。外側の条件が変わり、変更後だけ分岐で割り込みを確認しました。そこで割り込みを発生させると、選ばれる `rescue` も変わります。正常終了、途中と後続の例外、割り込み、`ensure` を含む 28 実行を 2 種類のコンパイル設定で確認しました。

[一括コミットと再検証のテスト](../test/lean_body_check.rb)では、`integer-order:combine`、`integer-order:first_value`、`integer-order:count` を指定して上の 3 箇所をまとめて採用しました。どれか一つを外すと `--verify=all` は失敗します。

## RuboCop 本体の spec での試行

RuboCop 1.93.0 の spec から同じ設定で修正を生成し、`--lean` で前提を付ける前後を比べました。指定した名前は測定用です。

```sh
laws=integer-order:mon,integer-order:sec,integer-order:length,integer-order:foo,integer-order:@foo,integer-order:bar,integer-order:answer,integer-order:my_var
```

`-a` の 6,885 組で追加の採用は 0 組です。`-A` の 10,232 組では `Style/YodaCondition` の 15 組のうち 9 組を新たに採用し、9 組とも入口の条件を抽出できました。`2 == foo(1 == bar)` を `foo(bar == 1) == 2` に直す例も含みます。残る 6 組は `false` が 2 組、`nil` が 2 組、文字列と定数が 1 組ずつでした。

## 標準ライブラリでの試行

[文字列の前提までを含む試行](entry-conditions.ja.md#標準ライブラリでの組み合わせ)に 3 個の前提を足し、`rubocop -a` 後の同じ 35 ファイルに全 Cop をかけました。RuboCop 1.93.0、MRI 4.1.0preview2、Prism 2.1.0、Lean 4.24.0 です。

```sh
laws="$laws,integer-order:mon,integer-order:length,integer-order:sec"
```

| 変更前 | 変更後 | 入口からたどった条件 |
| --- | --- | --- |
| `12 < mon` | `mon > 12` | `Time` の `apply_offset` で直前の `mon += 1` の結果が整数 |
| `1 < proxy_opts.length` | `proxy_opts.length > 1` | `open_loop` で `length` の正常な戻り値が整数 |
| `0 > sec` | `sec < 0` | `Timeout.timeout` の第 1 引数が整数 |

残っていた `Style/YodaCondition` 7 件のうち、この 3 件が通りました。`Timeout.timeout` は浮動小数点数も受け取ります。ここでの `integer-order:sec` は測定用の強い仮定です。実際に渡されるすべての値を検証したわけではありません。ほかの 4 件は定数を含み、動かせる小整数リテラルの検査に該当しません。

`--lean --commit=all` と `--verify=all HEAD^..HEAD` が成功し、出力の Git tree は `3bd5c16990815d501c65e198247f03fce7d2b61a` でした。元の Unsafe 347 件から **266 件**を採用し、2 件はほかの修正と重なって消えました。残る 79 件に新規 1 件を加え、再実行時の保留は 80 件です。前提付きの 13 ファイルでは、変更された 98 本の ISeq に 149 箇所の変更区間がありました。例外ハンドラへの入口も含め、変更のない本体と合わせて 1,579 本、1,702 組の入口の必要条件を集計し、101 本に個別の条件が残りました。
