# 条件分岐を含む修正の合成と割り込み確認

[意味論の設計](semantics.ja.md) · [文字列生成と例外生成](composition.ja.md) · [分岐の検査](guard-flow.ja.md)

`x && x.ok?` を `x&.ok?` に変える場合、**式の結果を変数に保存するか、直接 `if` に渡すか**で、割り込み確認まで保存できる条件が変わりました。MRI 4.1.0preview2（`30054fe83a`、Prism）、RuboCop 1.93.0、Lean 4.24.0 で調べた結果です。

## 三つの修正を両端から検証する

`Style/SafeNavigation`、`Style/StringConcatenation`、`Style/RaiseArgs` を順に適用しました。条件式と、真偽それぞれの経路で文字列と例外の作り方が変わります。

```ruby
# 修正前
def check(x, arg)
  v = x && x.ok?
  if v
    raise ArgumentError.new("invalid: " + arg)
  else
    raise ArgumentError.new("bad: " + arg)
  end
end
```

```ruby
# 修正後
def check(x, arg)
  v = x&.ok?
  if v
    raise ArgumentError, "invalid: #{arg}"
  else
    raise ArgumentError, "bad: #{arg}"
  end
end
```

同じ修正を `if x && x.ok?` から `if x&.ok?` にする形でも試しました。さらにそれぞれの `else` を `nil` にしたものも含め、計 4 組です。いずれもファイル先頭に `# frozen_string_literal: true` があります。

[検査器](../tool/flow_check/experiments/BranchIBF.lean)に渡すのは、修正前と最終版の `ISeq#to_binary`、ソースハッシュ、使用を許可する前提です。`specialized_instruction: false` でコンパイルしました。変更の順序や Cop 名は使いません。4 組とも条件付き定理に対応しました。実行時の前提を満たしているかは別に確認が必要です。

## `nil` を渡したときに起きる違い

[この MRI の分岐命令](https://github.com/ruby/ruby/blob/30054fe83a/insns.def#L1277-L1319)は、指定の宛先にジャンプする場合に `RUBY_VM_CHECK_INTS` を呼びます。ここで例外が届くと、分岐先を実行せずに脱出できます。表は **条件を評価している間** の確認だけを、命令に入った時点のスタックとともに示します。`send` や `leave` などに伴う確認は別です。

| `x = nil` のとき | 修正前 | 修正後 |
| --- | --- | --- |
| `v` に保存してから `if v` | `branchunless [nil, nil]` → `branchunless [nil]` | `branchnil [nil, nil]` → `branchunless [nil]` |
| 直接 `if` | `branchunless [nil]` | `branchnil [nil, nil]` → `branchunless [nil]` |

保存する形では、短絡したときにも代入する値が必要です。両側とも `dup` で値を残してから、代入の位置へジャンプします。直接 `if` に渡す形では、元の `&&` は最初の判定から `else` へ直接ジャンプできます。修正後の `&.` は `ok?` の呼び出しを飛ばした後、残った `nil` で `if` の判定を通ります。

### どこまで一致を保証できるか

共通の前提として `x` が `false` でないことを要求します。`false` では元の式が短絡し、修正後だけが `false.ok?` を実行します。実験では `NoMethodError` になりました。`ok?` の返り値は `false` でも構いません。書き込みや例外も許します。

- **変数に保存する形**では、両側の同じスタックと状態に対して同じ実装で割り込みを確認する限り、確認が状態を変えても例外を送出しても一致します。命令名と命令位置を観測しないモデルです。
- **直接 `if` に渡す形で `x` が真の値**なら、最初のテストは両側ともジャンプしません。追加の約束は要りません。
- **直接 `if` に渡す形で `x` が `nil`** なら、追加の確認と共通の確認を続けて実行した結果が、共通の確認だけを実行した結果に一致する必要があります。これは分岐先に渡す状態、または脱出する例外と状態が一致するための必要十分条件です。後続がたまたま差を消す場合までは扱いません。

[`nil_direct`](../tool/flow_check/experiments/Branches.lean) は最後の条件を示します。追加の確認が正常に戻り、状態に変化がないなら十分です。共通の確認は例外を投げても構いません。また、2 回とも同じフラグを立てるだけなら、追加の確認にも作用があるのに最終状態は一致します。一方、確認ごとに観測可能なカウンタが 1 増える場合は、割り込みが一度も届かなくても一致しないことを `counted` で証明しました。

## 実際に割り込みを注入した結果

[計測用の MRI](../tool/flow_check/mri/live.inc)で、分岐の 1 回目または 2 回目の確認時に `Interrupt` を送出するようにしました。対象は専用パスでコンパイルした固定のメソッドだけです。OS のシグナルやスレッドのスケジュールに依存しない対照実験です。

`x = nil`、`arg = "value"` で `else` にも `raise` がある場合の結果です。

| 注入した位置 | 保存する形の両側 | 直接 `if` の修正前 | 直接 `if` の修正後 |
| --- | --- | --- | --- |
| 注入なし | `ArgumentError` | `ArgumentError` | `ArgumentError` |
| 1 回目 | `Interrupt` | `Interrupt` | `Interrupt` |
| 2 回目 | `Interrupt` | `ArgumentError` | `Interrupt` |

`ArgumentError` のメッセージはいずれも `bad: value` でした。直接 `if` の修正前には 2 回目の分岐の確認がありません。`else` が `nil` の例でも、2 回目の注入時に修正前は `nil` が返り、修正後は `Interrupt` になりました。

[照合スクリプト](../tool/flow_check/mri/branches.rb)では 4 組の前後、5 入力（`nil`、`false`、述語が真、偽、例外）、3 種類の注入条件で計 120 回実行しました。各実行の到達先または例外の種類、述語呼び出し回数、分岐での確認時のスタックが [Lean の実験用モデル](../tool/flow_check/experiments/BranchCheck.lean)の予測と一致しました。120 は修正前後が等価だった件数ではありません。差が出る入力も含めて、MRI とモデルの対応を調べた数です。

## 証明の範囲

[`Branches.binary_sound`](../tool/flow_check/experiments/BranchIBF.lean) は、IBF を読み直し、対象メソッドの命令位置と分岐先から復元した両側の実行について、次の条件付きの結論を導きます。

1. [`aligned`](../tool/flow_check/experiments/Branches.lean) が条件を評価し、上の前提の下で同じ状態で同じ分岐先に入るか、同じ例外と状態で脱出することを示します。
2. `fork` は選ばれた分岐先の証明だけを接続します。述語や割り込みの影響を受けた**後**の状態で、[文字列と例外生成の前提](composition.ja.md)を要求します。分岐先に到達しなければ、その前提は要りません。
3. `composed` は、正常な戻り値と状態、または例外と状態の一致を示します。`nil` を返す経路の `leave` に伴う確認も含みます。不正なスタックや解析失敗は、どちらの結果にも含めません。

[`post_agreement` のテスト](../tool/flow_check/experiments/BranchTests.lean)では、確認のたびにローカル変数 `arg` の表すバイトを 1 増やすモデルも使いました。変数に保存する形で `x` が `nil` なら確認が 2 回あります。最初の値が 17 のとき、修正前後とも分岐先で作ったメッセージに 19 が入り、例外まで届くことを確認しました。これは Lean 内の状態変更の例で、実際の MRI への注入実験とは分けています。

確認処理は命令の入力スタックと外部状態を受け取り、正常時にはローカル変数を含む状態を変えられます。VM の一時スタック自体は書き換えません。実時間、命令位置、トレースからの書き換え、外部スレッドが異なるタイミングで割り込む二つの実行の一致は保証しません。呼び出し内部の作用や例外は、共通の実装または各操作の約束に含めています。

合成規則と、現在バイナリから認識する範囲は異なります。検査器は上記のローカル変数による 2 形式、引数なしの述語、両側の例外生成または `else` での `nil` 返却に限定しています。`branch-check` は繰り返し、例外処理表、省略可能引数、他のメソッドへの同時修正には対応していません。例外処理表がある場合は、[`rescue` と `ensure` を通る修正の合成](handler-composition.ja.md)で別途検証しています。`fileutils.rb` の `lstat! && lstat!.symlink?` のような式では、さらに 2 回目の呼び出しを省けるという根拠が必要です。

## 再現手順

`branch-check` は開発用です。直接 `if` に渡す形には `requires_nil_poll_agreement` を付けて追加の条件を報告します。既定の Queneau の採用条件は変えていません。

```sh
(
  cd tool/flow_check
  lake build branch-check
  lake env lean experiments/BranchTests.lean
)
bundle exec ruby test/lean_branch_check.rb
```

計測には MRI 4.1.0preview2 のソースアーカイブから作った専用の `miniruby` を使います。`archive` はアーカイブの絶対パスです。

```sh
cd tool/flow_check
dir=$(mktemp -d)
sh mri/build.sh "$archive" "$dir/probe"
ruby mri/branches.rb "$dir/probe/miniruby"
```
