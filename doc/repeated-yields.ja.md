# 複数回の yield と retry・redo

[意味論の設計](semantics.ja.md) · [入れ子の例外処理と脱出](nested-exits.ja.md) · [分岐と割り込み確認](branch-composition.ja.md)

**最初の呼び出しで成立した前提が、次の呼び出しで崩れることがあります。** そこで、修正箇所に実際に到達するたびに前提が成立するなら、何回繰り返しても修正前後で同じ状態に到達することを Lean 4 で証明しました。途中で例外が発生した場合や、割り込みで再試行が取り消された場合も含みます。

MRI 4.1.0preview2（`30054fe83a`、Prism、`specialized_instruction: false`）、RuboCop 1.93.0、Lean 4.24.0 での実験です。Queneau の `--assume` から使えます。既定ではこの前提を使いません。

## 呼び出し方と引数の値を指定する

```sh
queneau --assume=sync-yield:visit,yield-non-false:visit:x --diff
```

`sync-yield:visit` は、`visit` が通常のブロックを同期的に 0 回以上呼ぶという指定です。定義元のメソッドが有効な間に呼び出しを終え、ブロックを持ち出さず、前回の呼び出し中に同じブロックを再び呼ばず、脱出や未処理の例外を途中で捕捉・変更しないと仮定します。

同期的に呼んでも `false` は渡せます。そこで、`visit` に渡したブロックの仮引数 `x` を読むたびに成立する前提を併せて選びます。

| 判定の形 | `sync-yield:visit` と組み合わせる指定 | `nil` の扱い |
| --- | --- | --- |
| `v = x && x.ok?` の後に `if v` | `yield-non-false:visit:x` | `nil` でも割り込み確認が一致する |
| `if x && x.ok?` | `yield-truthy:visit:x` | `nil` のときだけ割り込み確認が増えるため、`nil` も除外する |

`yield-truthy` はどちらの形にも使えます。`non-false:x` は引数なしのメソッド `x` の戻り値を指し、ブロックの引数には適用しません。判定をやり直す時点でも前提が必要です。実行中に値が書き換わる場合、最初に渡した値だけでは判断できません。

対象は下の例のように、引数なしの呼び出しに 2 引数のブロックを渡し、戻り値を別のメソッドに渡す形です。ブロックには 1 層以上の `rescue` と `ensure` があり、真の側で文字列を組み立てて例外を発生させ、偽の側で `nil` を返します。`retry`、`redo`、先頭の `redo if repeat?` はそれぞれ省けます。この検査は 1 ファイルの比較につき、1 つのブロック内の変更を扱います。

条件式に加えて文字列連結と例外生成も一緒に変える場合は、変える部分の前提を追加できます。

```sh
queneau --assume=sync-yield:visit,yield-non-false:visit:x \
  --assume=string-concatenation,string:arg,exception-construction --diff
```

この検査で採用したとき、`--preview` と `--verify` の `matched_by` に `prism_sync_yield` が出ます。`--verify` と `--verify=all` はコマンドで指定した前提を使います。コミットに記録した前提は自動で有効になりません。

## 再開先とローカル変数

次の例では、`Style/SafeNavigation`、`Style/StringConcatenation`、`Style/RaiseArgs` を順に適用しました。修正前と 3 件すべてを適用した後の `InstructionSequence#to_binary` を比較します。

```diff
 # frozen_string_literal: true
 def check
   result = visit do |x, arg|
     redo if repeat?
     begin
       begin
-        v = x && x.ok?
+        v = x&.ok?
         if v
-          raise ArgumentError.new("invalid: " + arg)
+          raise ArgumentError, "invalid: #{arg}"
         else
           nil
         end
       rescue ArgumentError
         retry if recover
       ensure
         cleanup
       end
     rescue Exception
       fallback
     ensure
       finalize
     end
   end
   finish(result)
 end
```

`ok?` が `true` を返し、`raise` が実行された後、内側の `rescue` からどこに移るかを調べました。PC はブロック ISeq の先頭からの位置です。

| 次の処理 | 再開前に実行する処理 | 再開先 | 再開時の `v` |
| --- | --- | --- | --- |
| `retry` | 同じ層の `ensure` と外の層を通らない | PC 9 で `x` を読む | `true` |
| `retry` を `redo` に替えた例 | `cleanup`、`finalize` の順に実行 | PC 1 から `repeat?` を再評価 | `true` |
| 通常の終了後に `visit` がもう一度 `yield` | `cleanup`、`finalize` を経て値を `visit` に返す | 新しい引数でブロックを開始 | `nil` |

表は `ensure` や割り込みが再開を取り消さない場合です。`retry` と `redo` は同じブロックのフレームを使い続けます。`v` は次に代入する直前の値を計測しました。先頭の `redo if repeat?` を省くと、この例ではどちらも PC 0 に戻りますが、通る `ensure` の違いは残ります。

`visit` には最初の呼び出しと、ブロックの戻り値を受け取った後の処理があります。値と更新済みの状態に応じて、次の引数を渡す、正常に終了する、例外を送る、のいずれかを選べます。`next` でも値を受け取ります。`break` は呼び出しを終えて `finish` へ進み、`return` は `check` を終了します。

## 途中で例外や割り込みが起きた場合

- `retry` で 2 回目に `rescue` フレームを外す直前に割り込むと、元の `ArgumentError` を `cause` とする `Interrupt` が発生しました。再試行が取り消され、`cleanup` と外側の `fallback` の両方でこの例外を観測しました。
- `redo` で `finalize` を終えた直後、外側の `ensure` フレームを外すときに割り込むと、既に外側の `rescue` の範囲を過ぎています。ブロック先頭に戻らず `Interrupt` が呼び出し元まで届きました。`ensure` 自身の `break` や例外も、保留中の `redo` を置き換えます。
- 先頭の `redo if repeat?` では、真なら後ろ向きの `jump`、偽なら本体へ進む `branchunless` で割り込みを確認します。いずれも保護区間の外です。割り込みが起きると、フレームを外す途中では同じ確認を再度通り、`jump` では再度通りません。

## 2 回目だけ前提を破る例

先頭の `redo if repeat?` を省き、内側を無条件の `retry` にします。1 回目の `yield` では `x.ok?` が順に `true`、`true`、`false` を返します。両側とも 2 回再試行して `nil` を `visit` に返します。2 回目の `yield` で初めて `x` に `false` を渡します。

| 修正前 | 修正後 |
| --- | --- |
| `false && false.ok?` は呼び出しを省略 | `false&.ok?` は `false.ok?` を呼び出す |
| `cleanup`、`finalize` を経て `nil` を返す | `NoMethodError` が発生し、外側の `fallback` に入る |
| `check` は `70` を返す | `fallback` から戻るときに割り込むと、`NoMethodError` を原因とする `Interrupt` が外に出る |

割り込みを注入しないと両側とも `70` を返します。戻り値だけを見ると、`fallback` の副作用の差を見逃します。[Lean のテスト](../tool/flow_check/experiments/RepeatTests.lean)の `initially_ready` と `later_false` は、初回の前提が成立することと、修正箇所に到達する全回についての前提が成立しないことをそれぞれ証明します。

## 証明の範囲

[IBF の検査](../tool/flow_check/experiments/RepeatIBF.lean)では親の呼び出し、ブロック、各層の子 ISeq、分岐、例外処理表全体を確認します。`rescue` 内の `retry` と `redo` はそれぞれ `throw 4` と `throw 32773` です。単独の形、引数なしの呼び出しに続く形、その結果を条件にする形に対応します。ブロック先頭の `redo if repeat?` では二つの飛び先も確認します。再開先やスタックの高さを変更した IBF は[テスト](../test/lean_repeat_check.rb)で拒否を確認しました。

[実行モデル](../tool/flow_check/experiments/Repeat.lean)の 1 ステップは、ブロックの開始または再開から、次の開始・再開かメソッドの終了までです。

1. `unwind_eq` は、例外処理表から行を選ぶ処理と、各層を内側から処理する計算の一致を任意の深さで示します。`retry_relocated` と `checked_redo` は再開先を、`interrupted_restart` と `interrupted_jump` は再開が取り消される経路を扱います。
2. `Repeat.binary_sound` は、検査した IBF の組に `all_rounds` を適用します。修正前の実行で本体に到達するたびに [分岐](branch-composition.ja.md)と[文字列・例外生成](composition.ja.md)の前提が成立すれば、任意のステップ数で修正前後の状態が一致します。本体に入る前に再開したり終了したりする回には、その前提は不要です。
3. `same_termination` と `same_infinite` により、片方だけが終了することはありません。終了するなら返り値または例外と最終状態が一致します。`retries_forever` と `still_retries` は、述語が常に真で毎回 `retry` する例について両側が無限に繰り返すことを示します。

[Queneau 本体の検査](../tool/flow_check/YieldLaw.lean)では、`YieldLaw.binary` と `YieldLaw.sound` が IBF の組とこの証明をつなぎます。ブロック付き呼び出しの名前と、条件式が実際に読む仮引数のスロットを IBF から取得し、指定した名前との一致を要求します。`gate_ready` は引数の前提から分岐の一致を導きます。`arm_join` は文字列生成と例外生成の各部分が変更前のまま、既に修正済み、今回の差分で変更、のいずれでも扱います。変更しない式はモデル内で同じ操作を実行できることを仮定し、変更した部分にだけ対応する変換の前提を要求します。

`sync-yield` に対応する呼び出し方は `Repeat.Runtime` のモデルで表します。実際のメソッドがこの呼び出し方を守るか、指定した値の条件が毎回成立するかは Queneau が実行時に検査するものではありません。

各ステップ内の呼び出しや割り込み処理は終了し、同じ入力と状態に同じ作用を返すと仮定します。履歴を状態に含めると、そこに記録した副作用の順序も一致します。任意の Ruby バイトコード、`while` の `redo`、`ensure` 内の `redo`、別スレッドや実時間の割り込み、MRI の C 実装全体の正しさは証明の対象外です。

## 配布用 gem での確認

下の実機照合に使った修正前の 30 ファイルを使い、ビルドした gem の `queneau --only Style/SafeNavigation --preview -j2` で比較しました。判定結果を変数に保存する例が 15 件、直接 `if` に渡す例が 15 件です。

| `--assume` の指定 | 採用したファイル数 |
| --- | ---: |
| `sync-yield:visit` | 0 / 30 |
| `sync-yield:visit,yield-non-false:visit:x` | 15 / 30 |
| `sync-yield:visit,yield-truthy:visit:x` | 30 / 30 |

この差は、明示した前提の下で証明できる範囲を示しています。どの入力でも実際にその前提が成立するかは、次の実験で別に調べています。

## MRI との照合

[固定のプログラム](../tool/flow_check/mri/repeat_fixtures.rb) 15 形式と、条件を `v` に保存する形・直接 `if` に渡す形を組み合わせました。30 組すべてで RuboCop の 3 件の修正を確認しました。各組に 13 入力と 20 種類の注入条件を適用しました。割り込みなしの条件も含みます。指定した確認位置の 1 回目または 2 回目を通った場合だけ、計測用 MRI が `rb_raise` で 1 回 `Interrupt` を送ります。

[実機との照合](../tool/flow_check/mri/repeats.rb)では、修正前後を独立に数えて **15,600 回すべて**で [Lean の予測](../tool/flow_check/experiments/RepeatCheck.lean)と一致しました。本体の入口の PC・引数・保存した値、ハンドラの再開位置、呼び出し順、割り込み確認、`$!` と `cause`、最終結果を観測しました。固定例の予測には 24 ステップの上限を設け、上限内に完了しなければ照合は失敗します。証明にはこの上限はありません。

次の表は、各側の実際の再開位置を照合した後、対応するハンドラの位置をそろえて修正前後を比較した件数です。2 回目の本体に到達する前に終了した組は、その回の引数に関する前提を破っていません。

| 実際に到達した入力 | 組数 | 履歴が一致 | 最終結果が一致 |
| --- | ---: | ---: | ---: |
| 前提を満たした組 | 7,143 | 7,143 | 7,143 |
| 2 回目の `yield` で `false` | 438 | 0 | 422 |
| 2 回目の `yield` で `nil` を直接 `if` に渡す | 219 | 0 | 219 |

直接 `if` に渡す `nil` の例では、修正後に割り込み確認が増えます。最終結果が同じでも履歴には差が残ります。件数はこの固定例の組み合わせによるもので、実プロジェクトでの修正採用率は示しません。

## 再現手順

```sh
(
  cd tool/flow_check
  lake build flow-check repeat-check
  lake env lean Axioms.lean
  lake env lean experiments/RepeatTests.lean
)
bundle exec ruby test/lean_repeat_check.rb
```

`archive` は MRI 4.1.0preview2 のソースアーカイブの絶対パスです。

```sh
cd tool/flow_check
dir=$(mktemp -d)
sh mri/build.sh "$archive" "$dir/probe"
ruby mri/repeats.rb "$dir/probe/miniruby"
```
