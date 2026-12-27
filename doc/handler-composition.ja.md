# rescue と ensure を通る修正の合成

[意味論の設計](semantics.ja.md) · [条件分岐と割り込み確認](branch-composition.ja.md) · [文字列生成と例外生成](composition.ja.md)

**例外を処理する直前までに、同じ値または例外と、同じ状態が得られれば、その先の `rescue` と `ensure` まで証明をつなげられます。** 例外が発生した命令の位置は修正前後で違っていてもかまいません。ここではメソッド本体全体を同じハンドラが保護する場合に絞り、例外処理表からその条件を確認しました。

MRI 4.1.0preview2（`30054fe83a`、Prism、`specialized_instruction: false`）、RuboCop 1.93.0、Lean 4.24.0 での開発用の実験です。Queneau の通常の採用判定は変えていません。

## 検証した修正

`Style/SafeNavigation`、`Style/StringConcatenation`、`Style/RaiseArgs` を順に適用し、最初と最後のソースをそれぞれコンパイルしました。

```diff
 # frozen_string_literal: true
 def check(x, arg)
-  v = x && x.ok?
+  v = x&.ok?
   if v
-    raise ArgumentError.new("invalid: " + arg)
+    raise ArgumentError, "invalid: #{arg}"
   else
     nil
   end
 rescue ArgumentError
   recover
 ensure
   cleanup
 end
```

`recover` は正常時に `42`、`cleanup` は `17` を返します。`cleanup` の戻り値は捨てられます。`x.ok?` が真で `arg` が `"value"` のとき、どちらも `ArgumentError` を処理し、`cleanup` を一度呼び、`42` を返しました。

## 例外はどの処理に渡るか

MRI の `vm.c` では `TAG_RAISE` のとき、親フレームの命令位置 `pc` に対し、`start < pc ≤ end` を満たす最初の `rescue` または `ensure` の行を選びます。子の ISeq に入る前に、親の命令位置を `cont` に進め、スタックの深さを `sp` に戻します。次は上の例の実測値です。位置の単位は ISeq のワードです。

| 行 | 修正前の範囲 | 修正前の `cont` | 修正後の範囲 | 修正後の `cont` | `sp` |
| --- | --- | ---: | --- | ---: | ---: |
| `rescue` | (0, 36] | 37 | (0, 33] | 34 | 0 |
| `retry` | (36, 37] | 0 | (33, 34] | 0 | 0 |
| `ensure` | (0, 37] | 42 | (0, 34] | 39 | 1 |

- 本体の途中で例外が出ると、まず `rescue` に入ります。例外のクラスが合うかどうかは子の ISeq で判定します。
- クラスが合わない場合や、照合や `recover` 自体が失敗した場合、親の位置は既に 37 または 34 です。`retry` は `TAG_RAISE` の対象外なので、今度は `ensure` の子に入ります。`cleanup` が正常に終われば例外を再送出し、失敗すれば新しい例外が外へ伝わります。
- 本体が正常に終わるか、`recover` が値を返した場合は親側の `cleanup` を実行します。ここでの失敗や、最後の `leave` での割り込みによって `ensure` に入り直すことはありません。

### 例外クラスを省略した場合

`rescue` と `rescue StandardError` は区別します。前者は組み込みの `StandardError` クラスを `putobject` で積みます。後者は `opt_getconstant_path` で定数を検索します。例えば、あるモジュール内で `StandardError = ArgumentError` と定義し、同じモジュール内のメソッドで `TypeError` を送出すると、前者だけが捕捉することを確認しました。検査器はこの二つを入れ替えた組を拒否します。

## 途中で例外や割り込みが起きたとき

`$!` と、最後に外へ伝わる例外から `cause` をたどった順序を記録しました。表の「なし」は、呼び出し元でも例外処理中ではなかった場合です。

| 発生箇所 | `cleanup` が見た `$!` | 結果または例外の連鎖 |
| --- | --- | --- |
| `recover` が成功 | なし | `42` |
| `recover` が失敗 | `RuntimeError` | `RuntimeError` → `ArgumentError` |
| `recover` と `cleanup` が順に失敗 | `recover` の `RuntimeError` | `cleanup` の `RuntimeError` → `recover` の `RuntimeError` → `ArgumentError` |
| `rescue` の `leave` で割り込み | `Interrupt` | `Interrupt` → `ArgumentError` |
| `recover` の失敗で子フレームを外す瞬間に割り込み | `Interrupt` | `Interrupt` → `ArgumentError` |
| メソッド末尾の `leave` で割り込み | なし | `Interrupt` |

子フレームを外す瞬間の例では、`recover` の失敗は既に起きていますが、割り込みの `cause` は最初の `ArgumentError` でした。その時点の `$!` と、これから外へ伝える例外を区別する必要があります。また、フレームが外れる前に割り込むと、そのフレームを外すための確認をもう一度通りました。

`rescue` でのクラス照合にも呼び出しがあります。`===` を定義して一致時に `0`、不一致時に `nil` を返すクラスでは、`0` なら `recover` に進み、`nil` なら再送出の分岐で `nil` がスタックに残りました。`===` 自体が例外を出す経路も確認しました。

## 修正前後の比較

[固定の入力](../tool/flow_check/mri/handler_fixtures.rb)で条件式 2 形式と例外処理 6 形式を組み合わせました。例外処理は `rescue ArgumentError` のみ、`ensure` のみ、両方、両方のうち捕捉対象を `Exception` に変えたもの、`===` 自体が失敗し得るクラスに変えたもの、例外クラスを省略したものです。[テスト](../test/lean_handler_check.rb)では 12 組とも RuboCop が実際にこの修正を提案することを確認しました。

各組に 11 入力と 9 種類の注入条件を与えました。入力には述語や文字列変換の失敗、例外クラスの照合失敗、`recover` や `cleanup` の失敗も含みます。注入条件は、注入なし、分岐の 1 回目と 2 回目、例外クラス不一致の分岐、子と親の `leave`、`rescue`・`ensure`・親の例外脱出時のフレーム除去です。指定の箇所を通らなければ注入は起きません。

[計測用 MRI](../tool/flow_check/mri/live.inc) と [Lean の予測](../tool/flow_check/experiments/HandlerCheck.lean)は修正前後それぞれで計 **2,376 回中 2,376 回**一致しました。その上で、親の再開位置の数値を対応するハンドラ名に置き換え、修正前と修正後を比べました。

| 入力 | 組数 | 観測履歴が一致 | 最終結果が一致 |
| --- | ---: | ---: | ---: |
| 下記の前提を満たす入力 | 1,026 | 1,026 | 1,026 |
| `x` が `false` | 108 | 0 | 7 |
| `x` が `nil` で条件式を直接 `if` に渡す | 54 | 0 | 48 |

履歴には分岐と `leave` の確認時のスタック、処理に入った順序、割り込み確認、`recover` と `cleanup` が見た例外、最終結果を含めました。最終結果は戻り値、または例外の種類と発生箇所を区別した `cause` の列です。これは固定の実験条件に対する集計です。一般のプロジェクトで採用できる割合の推定には使えません。

- `false` で `rescue Exception` を使い、最初の分岐に割り込みを指定すると、修正前は `Interrupt` を、修正後は `false.ok?` の `NoMethodError` を受け取って `recover` を呼びました。両方とも `42` を返します。`recover` が例外を記録するプログラムでは記録が変わります。
- `if x && x.ok?` を `if x&.ok?` に変えると、`nil` の経路で分岐の確認が 1 回から 2 回になります。2 回目に割り込みを指定すると、`rescue ArgumentError` と `ensure` の組では、修正前は `cleanup` が例外なしで走り `nil` が返ります。修正後は `cleanup` が `Interrupt` を見て、その例外が外へ伝わります。

## Lean が保証する範囲

1. [`Handlers.binary_sound`](../tool/flow_check/experiments/HandlerIBF.lean) は、前後の IBF を読み、対象の本体、分岐先、例外処理表の全項目、子の命令列、親側の `cleanup` とそれ以外の共通部分を照合します。表の 18 項目を一つずつ変更した試験では全件を拒否しました。
2. [`body_join`](../tool/flow_check/experiments/Handlers.lean) は [分岐の証明](branch-composition.ja.md) と [文字列・例外生成の証明](composition.ja.md) をつなぎます。`x` が `false` でないこと、直接 `if` に渡す形で `nil` なら追加の割り込み確認を含めて結果と状態が一致することが必要です。文字列変換や例外生成の前提は、実際にその操作に到達したときの状態で要求します。
3. `protected_pc`、`resumed_pc`、`outside` は保護区間内、`rescue` からの再開位置、区間を抜けた後にどの行が選ばれるかを証明します。`protect_joined` は本体の証明を受け取り、どの保護位置から例外が出ても、同じハンドラを通った後の戻り値または例外と状態が一致することを示します。ハンドラが副作用を持ち、新たな例外を出す場合も含みます。
4. [`probe_agreement`](../tool/flow_check/experiments/HandlerTests.lean) は、実験用のモデルで上の入力条件を満たせば、記録した履歴まで一致することを証明します。判定器が IBF だけから実行時の入力やメソッドの性質を推定するわけではありません。

証明では、同じ入力と状態に対する呼び出し、クラス照合、割り込み処理などが両側で同じ結果と状態を返すと仮定します。例外オブジェクトや `cause` の作り方、フレーム除去中の再確認を含む有限の処理はモデルに渡す関数で表しています。MRI の C 実装自体の正しさ、実時間でのシグナルや他スレッドの割り込み、行番号やバックトレース、終了しない処理の一致までは保証しません。注入実験では、対象の確認位置で一度だけ `rb_raise` により `Interrupt` を発生させました。

`handler-check` は、上の形式の本体、クラスを省略した `rescue` または一つの例外クラスを指定した `rescue`、引数なしのハンドラ呼び出しを扱います。入れ子の保護区間と `rescue`・`ensure` 内の `return`、`break`、`next` は[ブロックの脱出先を含む検査](nested-exits.ja.md)で扱います。複数の `rescue` 節や `retry` の実行は対象外です。

## 再現手順

```sh
(
  cd tool/flow_check
  lake build handler-check
  lake env lean experiments/HandlerTests.lean
)
bundle exec ruby test/lean_handler_check.rb
```

実機照合には MRI 4.1.0preview2 のソースアーカイブを使います。`archive` はアーカイブの絶対パスです。

```sh
cd tool/flow_check
dir=$(mktemp -d)
sh mri/build.sh "$archive" "$dir/probe"
ruby mri/handlers.rb "$dir/probe/miniruby"
```
