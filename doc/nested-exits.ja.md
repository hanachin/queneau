# 入れ子の例外処理と return・break・next

[意味論の設計](semantics.ja.md) · [メソッド直下の例外処理](handler-composition.ja.md) · [分岐と割り込み確認](branch-composition.ja.md)

**`ensure` に入る時点で、どこに何を渡そうとしていたかを区別します。** 例えば、`return 42` と `break 42` は同じ値を運び、同じ順序で `ensure` を実行します。その後、実行を再開する場所が違います。さらに `ensure` 自身が `next 91` を実行すると、元の行き先と値が両方変わります。

MRI 4.1.0preview2（`30054fe83a`、Prism、`specialized_instruction: false`）、RuboCop 1.93.0、Lean 4.24.0 での実験です。開発用の `nested-check` を使いました。Queneau の通常の採用判定は変更していません。

## 同じ値を渡しても、どこから再開するかで結果が変わる

`Style/SafeNavigation`、`Style/StringConcatenation`、`Style/RaiseArgs` を順に適用しました。最初と最後のソースから得た `InstructionSequence#to_binary` の出力を検査します。

```diff
 # frozen_string_literal: true
 def check
   result = visit do |x, arg|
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
         return recover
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

[実験で使った呼び出し先](../tool/flow_check/mri/nested_fixtures.rb)では、`recover` が `42` を返します。`visit` は一度 `yield` し、その先まで実行すると `60` を返します。`finish` は受け取った値を記録して `70` を返します。`x.ok?` が真のとき、内側の `rescue` の末尾だけを変えると次の違いが出ます。

| 内側の `rescue` | `cleanup` と `finalize` の実行後 | `finish` の引数 | `check` の結果 |
| --- | --- | --- | --- |
| `recover` | `yield` が `42` を返す | `60` | `70` |
| `return recover` | `check` を抜ける | 呼ばれない | `42` |
| `break recover` | `visit` の呼び出しが `42` を返す | `42` | `70` |
| `next recover` | `yield` が `42` を返す | `60` | `70` |

`recover` と `next recover` は、表の結果は同じでも途中で通る命令が違います。正常に値を返す形では、親に埋め込まれた `cleanup`、`finalize` を実行します。`next` のときは例外処理表から二つの `ensure` の子 ISeq に入り、ブロックの `next` 行から `leave` に進みます。割り込みを確認する位置も変わります。

## 途中で脱出先が変わる場合

- **`ensure` が別の値を送る場合**。内側を `return recover`、`cleanup` を `break cleanup` にすると、`cleanup` が返した `91` が `visit` の結果になります。外側の `finalize` を一度実行し、`finish(91)` に進みます。`recover` 自体が失敗しても、`ensure` の `return cleanup` が完了すれば `check` は `91` を返します。
- **`ensure` が失敗する場合**。`return recover` の途中で `cleanup` が例外を出すと、外側の `rescue Exception` が受け取ります。`cleanup` を呼んでから `return` 等を実行する形では、呼び出しが失敗すればその脱出命令には進みません。
- **フレームを外すときに割り込む場合**。内側の `ensure` の終了時なら、割り込みで生じた `Interrupt` を外側の `rescue` が処理します。外側の `ensure` の終了時には、既にその `rescue` の範囲を抜けているため、`Interrupt` は呼び出し元へ伝わります。
- **例外が連続する場合**。`recover`、`cleanup`、`fallback`、`finalize` が順に失敗すると、最後の例外から `cause` をたどった順序は `finalize` → `fallback` → `cleanup` → `recover` → 最初の `ArgumentError` でした。

`return` 中の `ensure` が見る `$!` は、実験では `nil` でした。その `ensure` で `cleanup` が失敗し、さらにフレーム除去時に割り込むと、`Interrupt` の `cause` は `cleanup` の例外でした。MRI の `eval.c` の `errinfo_place` は、制御の移動を表すデータを持つ `ensure` を例外の参照先から外します。一方、例外を処理中の `ensure` では、元の例外を参照できます。

## どこまで Lean が証明するか

[実行モデルと定理](../tool/flow_check/experiments/Nested.lean)では、戻り値、例外、`return`、`break`、`next` と各時点の状態を扱います。

1. `first_raise`、`first_control`、`from_rescue`、`past_cleanup` は、MRI の範囲条件 `start < pc ≤ end` と行の順序から、次に入る処理を決めます。例外は `rescue` に入り、他の脱出はそこを通過して `ensure` に入ります。`rescue` 内の失敗は親の更新済みの再開位置を使います。
2. `preserves_transfer`、`overrides_value`、`overrides_transfer`、`replaces_transfer`、`interrupted_transfer` は、`ensure` が元の脱出を保つ場合と、別の脱出や例外に置き換える場合を分けます。
3. `unwind_eq` は、この形の層を**任意の深さ**で積んだとき、例外処理表を参照した実行と内側から各層を順に適用した結果の一致を帰納法で示します。`return_target`、`break_target`、`next_target` がそれぞれの再開先を示します。
4. `protect_joined` は本体が同じ結果と状態に到達するという証明を受け取り、その後のハンドラ、ブロック、メソッドの処理まで一致を導きます。[`Nested.binary_sound`](../tool/flow_check/experiments/NestedIBF.lean) は検査を通った IBF の組にこの定理を適用します。

IBF では、親の `send` と `break` 行、ブロックの `redo`・`next` 行、各層の `rescue`・`retry`・`ensure` 行、子の所属、呼び出しと分岐先、`throw` の引数を確認します。この例の `return`、`break`、`next` の引数はそれぞれ `1`、`2`、`32771` です。`ensure` が脱出する場合は、親と子の両方に同じ脱出命令が必要です。先頭に `nop` が追加される形では、保護区間の開始位置が 1 になります。`lookup_relocated` は位置の原点をそろえても照合先が変わらないことを証明します。

### 必要な前提

[本体の分岐](branch-composition.ja.md)と[文字列・例外生成](composition.ja.md)の前提を引き継ぎます。加えて、`visit` が定義元メソッドの実行中に通常のブロックを一度だけ `yield` し、途中の脱出を捕捉したり書き換えたりしないと仮定します。この呼び出し先には開発用の検査器で `single-yield:visit` を指定しました。`named_call` は検査に成功した場合に、呼び出し先の名前に対応する指定があったことを証明します。

`visit do` と `lambda do` はどちらもブロック付きの呼び出しにコンパイルされます。実際に一度だけ `yield` するかどうかは命令の形から確定できません。`single-yield:visit` は別のメソッドへの前提には使えません。`nested-check` が前提の真偽を実行時に確かめることもありません。

本体とハンドラの呼び出し、クラス照合、割り込み処理は、同じ入力と状態なら同じ作用と結果を返す関数で表します。`cause` の構築やフレームを外すときの再確認は実験用モデルに含めています。MRI の C 実装、実時間の割り込み、行番号やバックトレース、終了しない処理まで証明したものではありません。`nested-check` ではブロックの持ち出し、複数回の `yield`、複数の脱出先を持つ入れ子のブロック、同じ層の複数の `rescue` 節、`retry`・`redo` の実行は対象外です。

[複数回の `yield` と `retry`・`redo`](repeated-yields.ja.md)では、再開時の状態を引き継ぎ、無限に繰り返す場合も扱います。

## 実測

[テスト](../test/lean_nested_check.rb)では、条件式 2 形式、二重・三重の保護区間、内側の `rescue` と `ensure` それぞれに通常の値・`return`・`break`・`next` を組み合わせ、64 組すべてで RuboCop による三つの修正を確認しました。各組を 14 入力と 13 種類の注入条件で比較しています。指定の位置を通るときだけ、計測用 MRI から `rb_raise` で一度 `Interrupt` を発生させます。

[計測用 MRI との照合](../tool/flow_check/mri/nested.rb)では、修正前後を別々に数えて **23,296 回中 23,296 回**が [Lean の予測](../tool/flow_check/experiments/NestedCheck.lean)と一致しました。次の表は修正前後を一組として比較した結果です。

| 入力 | 組数 | 観測履歴が一致 | 最終結果が一致 |
| --- | ---: | ---: | ---: |
| 前提を満たす | 10,400 | 10,400 | 10,400 |
| `x` が `false` | 832 | 0 | 752 |
| `x` が `nil` で条件式を直接 `if` に渡す | 416 | 0 | 416 |

履歴にはハンドラの再開位置を個別に確認した上で、処理の順序、`$!`、割り込み確認と分岐・`leave` の入力、`yield` 後の処理、`finish` の引数、最終結果を記録しました。最終結果は戻り値または例外とその `cause` の列です。[`probe_agreement`](../tool/flow_check/experiments/NestedTests.lean) は実験用モデルで前提を満たす入力の履歴が一致することを示します。

直接 `if` に渡す `nil` の例では、修正後だけ 2 回目の分岐確認があります。そこでの `Interrupt` が外側の `rescue` に捕捉され、最終結果が同じになる場合もありました。集計はこの固定の入力に限ったもので、実プロジェクトの修正採用率を示すものではありません。

## 再現手順

```sh
(
  cd tool/flow_check
  lake build nested-check
  lake env lean experiments/NestedTests.lean
)
bundle exec ruby test/lean_nested_check.rb
```

`archive` は MRI 4.1.0preview2 のソースアーカイブの絶対パスです。

```sh
cd tool/flow_check
dir=$(mktemp -d)
sh mri/build.sh "$archive" "$dir/probe"
ruby mri/nested.rb "$dir/probe/miniruby"
```
