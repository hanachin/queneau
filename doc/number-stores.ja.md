# 数値を代入した後の比較

[工程 18](plan.ja.md#18-命令から導ける前提を一つ外す) · [名前付きの宣言を使った修正](named-evidence.ja.md) · [前提の意味](assumption-laws.ja.md) · [再現手順](../tool/cop_audit/README.md#数値を代入した後の比較を調べる) · [別の配布物と Git 履歴での検証](number-validation.ja.md) · [分岐で `nil` と `false` を除く場合](guarded-numbers.ja.md)

`n = xs.size` の後の `n > 0` を `n.positive?` に変えるとき、ほかの場所の `n` まで数値として扱う必要はない。修正の前後で、読み出す値を作った命令と代入を照合する。標準ライブラリと 20 個の gem で **3 件**から `number:名前` を外せた。3 件とも `--assume=numeric-predicates` は必要だった。

## 何が変わったか

MRI 4.1.0preview2、RuboCop 1.93.0、Prism、`--lean --sources=iseq,flow,guards`。配布時の [349 件と 678 件](named-evidence.ja.md)から `Style/NumericPredicate` の 21 件と 84 件を抽出した。23 ファイルの計 105 件。各指摘だけを反映したファイル全体を、同じ設定で [工程 17](https://github.com/hanachin/queneau/commit/1867045add58b5afe7c1624fe41731f6f56fe480)と比べた。

| 指定 | 標準ライブラリ 21 件 | gem 84 件 | 計 105 件 |
| --- | ---: | ---: | ---: |
| 宣言なし | 0 → 0 | 0 → 0 | 0 → 0 |
| `numeric-predicates` | 2 → 3 | 6 → 8 | 8 → 11 |
| 同じ規則と調査用の 46 個の名前 | 20 → 20 | 72 → 72 | 92 → 92 |

46 個の名前を許したときも、次の 3 件は説明から名前が消えた。それぞれその名前を外して検査しても通る。残りの 102 件で採否や証明の変更はなかった。調査用の宣言には実際には成立しないものも含まれる。

105 件を並べた JSONL の SHA-256 は `452902fcdb2955dde41efede1b4a1e6a56b438424709c082f80e48e094a08c74`。宣言なしと規則だけの一組を測った時間は変更前 42.4 秒、変更後 40.4 秒。宣言なしと名前を加えた一組は 58.9 秒と 45.6 秒だった。他の検査も並行しているため速度比は評価していない。

| ファイル、行、指摘末尾の番号 | 削減した宣言 | ISeq、スロット | 値を作る PC → 代入 PC → 読み出し PC |
| --- | --- | --- | --- |
| `lib/time.rb` 773 行、`:5` | `number:fraction_digits` | 5、1 | `to_i` 5 → 8 → 18 |
| `matrix-0.4.3/lib/matrix.rb` 145 行、`:2` | `number:size` | 12、1 | `size` 2 → 5 → 7 |
| `ostruct-0.6.3/lib/ostruct.rb` 284 行、`:0` | `number:len` | 14、2 | `length` 2 → 5 → 64 |

位置は両版で共通。`Time#xmlschema` では間に `strftime` が入り、`OpenStruct#method_missing` では分岐がある。`Matrix.diagonal` は直後に読む。修正が複数あると両版で PC がずれることもあるため、[説明](explain.ja.md)の `assigned_number` には両方を載せる。値の出所に Cop 名やファイル名は使わない。

工程 16 の 7 個の宣言を使うと、349 件では 172 → 173 件、678 件では 38 → 40 件だった。60 個ではそれぞれ 257 → 257 件、64 → 66 件。60 個には `number:fraction_digits` が含まれるので、`time.rb` で変わるのは使った根拠だけだった。

## Lean が示すこと

1. [`NumberAdmission`](../tool/flow_check/NumberAdmission.lean) は通常の判定が通らなかった場合だけ、比較の直前に読んだ名前を使って命令の対応を探す。候補を探すために加えた名前は許可に使わない。`required` は元の許可で足りない**すべての変更区間**に [`NumberEvidence.Valid`](../tool/flow_check/NumberEvidence.lean) があることを示す。片方だけの代入や、同じ変数を代入前に読む別の比較には流用できない。
2. [`NumberStores.Valid`](../tool/flow_check/NumberStores.lean) は同じフレームのローカル変数を読み出すまでに到達し得る代入を集める。整数定数、または通常の引数なし・ブロックなしの `size`、`length`、`bytesize`、`arity`、`to_i` が対象。値が決まらない経路、内側からの書き込み、`binding` などを検出した場合はこの経路を使わない。両版で値を作る命令の列と、直後の読み出しかどうかを照合する。
3. `NumberStores.immediate` は実際に直前に実行された命令から値を導く。途中に別の命令がある場合は `Local.assigned_slot` を使う。`NumberStores.sound` は読み出しに到達するたびにスロットに数値があることを示す。どの呼び出しが必ず例外を投げるかは仮定せず、合流や再代入も調べる。
4. `NumberEvidence.prior_entry` は同じ箇所について[従来の入口条件](entry-conditions.ja.md)が今回必要な条件を含むことを示す。`NumberAdmission.binary` は両版の IBF の照合から、各 ISeq の先頭と省略可能引数の対応する入口について実行モデルの `Agreement` につなぐ。入口条件の一覧も作れる場合は、同じ対応表に対して `NumberAdmission.entry` と `.file` を使える。

**残る仮定**　比較と述語の結果や作用が通常の数値の規則に従うこと、対象の呼び出しが正常に戻るときは数値を返すこと。途中で他の処理を挟む場合、呼び出し、例外や割り込みを通じて外部から対象スロットが書き換えられないことも必要。任意の命令の間でトレース用コードがローカル変数を書き換える実行はモデルに含まない。MRI 全体の実装とモデルの一致は証明していない。

## 実行して確かめた境界

[計測用 MRI の試験](../tool/flow_check/mri/number_stores.rb)では、同じ IBF の組で入力や割り込みの位置を変えた。4 種類のコードで計 21 組。値の生成、代入、読み出しの PC を照合した。前提内の 19 組では結果または例外、作用の順序、割り込み確認が一致した。合流、途中の例外、`retry` での再入、`ensure`、2 回目の割り込み確認、別のスロットへの書き込みを含む。`size` が `nil` を返す場合と、割り込み処理が比較する変数を `nil` に書き換える場合の 2 組では `:other` が `NoMethodError` に変わった。

[配布時の実ファイルの試験](../tool/cop_audit/number_observations.rb)では 1 件ずつ直した版を別プロセスで実行した。

- `Time#xmlschema` はこの MRI では通常 C の実装が使われる。子プロセスでその定義を外し、`time.rb` 770 行の Ruby 実装が選ばれたことを確認した。引数なし、`3`、`-1` では時刻表記が一致。`to_i` が自分自身を返し `>` が偽になる独自の値を渡すと、`"2025-01-02T03:04:05Z"` が `NoMethodError`（`positive?`）に変わった。途中でトレース処理が同じ値を代入した場合も同様。
- `Matrix.diagonal` の空行列と対角成分 `2, -3` の行列は一致。`TracePoint(:line)` で `size` を `nil` に書き換えると、代入直後でも `TypeError` が `NoMethodError` に変わった。直後の読み出しについての定理が扱う実行範囲に注意が必要。
- `OpenStruct#method_missing` では属性の値 `12`、未定義属性の `nil`、引数付きの呼び出しで発生する `NoMethodError` とその名前が一致した。
- **保留した対照例**　`Matrix#normal?` 882 行（`:17`）の `s == 0` では最初に `s = 0` と書くが、内側のブロックに `s += …` がある。独自の要素で加算結果が `Object.new` になると、元の結果は `false`、`s.zero?` に変えた場合は `NoMethodError` だった。ここに `number:s` を明示すると、成立していない前提を与えることになる。

## 宣言を使わない候補

先に共通の末尾をまとめる変更や `and` の置換を調べた。`pp.rb` などの共通の末尾は[割り込み確認](branch-polls.ja.md)の扱いが残る。`mutex_m-0.3.0/lib/mutex_m.rb` 71〜73 行の `Style/AndOr` は Unsafe の指摘で、`defined?` の対象が変わる。次はその形を取り出した例。

```ruby
class Plain
  def first = 1
end

a = Plain.new
p a.instance_eval { defined? first and defined? second }    # nil
p a.instance_eval { defined? first && (defined? second) }   # "expression"
```

この形は一般に値を保存しない。今回、外部の前提なしで新しく通ったものは 0 件。割り込み確認を比較から外した場合の採用は含めていない。
