# 複数回の yield と retry・redo

[意味論の設計](semantics.ja.md) · [入れ子の例外処理と脱出](nested-exits.ja.md) · [分岐と割り込み確認](branch-composition.ja.md)

**最初の呼び出しで成立した前提が、次の呼び出しで崩れることがあります。** そこで、修正箇所に実際に到達するたびに前提が成立するなら、何回繰り返しても修正前後で同じ状態に到達することを Lean 4 で証明しました。途中で例外が発生した場合や、割り込みで再試行が取り消された場合も含みます。

MRI 4.1.0preview2（`30054fe83a`、Prism）、RuboCop 1.93.0、Lean 4.24.0 での実験です。Queneau の `--assume` から使えます。既定ではこの前提を使いません。

## ブロックの前に読んだ受け手

```diff
 def check(x)
   if x
-    return 42 if x&.respond_to?(audit { x = nil; :itself })
+    return 42 if x.respond_to?(audit { x = nil; :itself })
   end
   0
 end
```

```sh
queneau --assume=sync-yield:audit --only Lint/RedundantSafeNavigation --preview --explain
```

`if x` の中で、引数を評価する前に `x` がスタックに載ります。ブロックから変数を `nil` に書き換えても、先に読んだ受け手に対する `&.` の検査は既に終わっています。変更するのはこの検査です。両版とも `audit` の呼び出しとその後の処理を残します。呼び出しから戻った時点でも `x` が真だという仮定や、`preserved-stack` の指定は要りません。

逆に、先に `name = audit { x = nil; :itself }` を実行してから `x&.respond_to?(name)` の `&.` を外す修正は保留します。初期値 `true` でブロックを 1 回実行し、`audit` が `:itself` を返すと、修正前は呼び出しを飛ばし `0`、修正後は `nil.respond_to?(:itself)` を通って `42` が返ります。[工程 9 の実行結果](proof-coverage.ja.md#工程-9-ブロックの前に読んだ受け手)

### 宣言すること

`sync-yield:audit` は、該当する `audit` が制御を返す前にブロックを 0 回以上、有限回、順に実行するという約束です。呼び出しが重なる場合、ブロックを保存して後から実行する場合、呼び出し元が例外や脱出を横取りして実行を続ける場合は対象外です。検査器は実行時に選ばれる `audit` の実装を調べてこの約束を証明することはできません。例えば `def audit(&block); @later = block; :itself; end` にこの指定を与えると、前提が成り立ちません。指定がないとき、他のメソッドにだけ指定したときは、この規則で採用しません。

### どこまで証明したか

1. [命令の読み取り](../tool/flow_check/Linear.lean)で `send` の呼び出しデータと子 ISeq の番号を別々の列から復元します。`block_graph_sound` は元の列に戻せることと命令の幅、各位置との対応を示します。通常の分岐比較はこの命令を含む本体を引き続き保留します。
2. [`BlockGuards.binary`](../tool/flow_check/BlockGuards.lean) は、変更されたメソッドが一つで、その中に `putself` に続く引数なしのブロック付き `send` が一つある場合を扱います。メソッド名、フラグ、イベント、子、親への参照、捕捉するローカル変数表と継続先を照合します。子に仮引数はなく、本体と子の例外処理表は正規化後に同一です。親に `break` の行があれば、その子、範囲、復帰先、スタックの深さ 1 を両版の PC で検査します。別の `send` を入れ子にしたブロックやメソッドを脱出する `return` は保留します。
3. `Driver.suffix` と `Driver.recorded` は、実行の任意の回と、その回の入力および子の作用の列を結びます。`compose` は [`YieldGuards.compose`](../tool/flow_check/YieldGuards.lean) を使います。正常復帰時は結果と状態から次の入力を決められます。`Driver.interrupted` は途中で例外が確定すると、残り回数にかかわらずその状態で打ち切ることを示します。`directed_break` はこの呼び出し宛ての脱出だけを復帰値に変換し、`propagate` は通常の例外や割り込みを伝えます。
4. `binary_effects` では、この呼び出しを使う親の実行を比較します。呼び出しと割り込み確認の順序、入力スタック、戻り値や例外を扱います。正常終了と例外終了の状態には、各回の子の実行記録も残します。親の証明は分岐比較の探索上限を超える実行ステップ数を用い、共通の外部処理と VM の割り当ての性質を仮定します。繰り返し回数は探索上限に依存しません。

ここで同じ子の解釈、内部の `retry`、`redo`、`ensure` の動作、脱出の宛先を決める処理には、両版に共通の関数を置いています。子が同じ入力で同じ作用を返すことが前提です。MRI の実装全体との対応や、無限に続くブロックについては、この定理からは結論を出せません。

## 通常のブロック

```diff
-xs.map { |x| x && x.foo }
+xs.map { |x| x&.foo }
```

```sh
queneau --assume=sync-yield:map,yield-non-false:map:x --diff
```

`sync-yield:map` は、`map` が定義元のメソッドに制御を返すまでに、ブロックを 0 回以上、1 回ずつ呼ぶという前提です。ブロックを保存して後で呼んだり、同じブロックを実行中に再び呼んだりせず、脱出や未処理の例外をそのまま伝えると仮定します。呼び出し先の名前だけで指定するため、`xs.lazy.map` のように呼び出しが遅延する場合にもこの前提が及びます。

`yield-non-false:map:x` は `map` に渡したブロックの仮引数 `x` が、呼び出すたびに `false` 以外だという前提です。上の式で `x` が `nil` なら、どちらも `foo` を呼ばずに `nil` を返します。`false` なら、修正前は `false` を返し、修正後は `false.foo` を呼びます。標準の `FalseClass` では `NoMethodError` になります。

同じ `x&.foo` への書き換えでも、元の式によって必要な条件が変わります。

| 修正前 | `nil` のときに分岐命令に渡されるスタック | 必要な引数の前提 |
| --- | --- | --- |
| `x && x.foo` | 修正前後とも `[nil, nil]` | `yield-non-false:map:x` |
| `x.foo if x` | `[nil]` から `[nil, nil]` に変わる | `yield-truthy:map:x` |

後者も `nil` のときの返り値は同じです。Queneau は割り込み確認を伴う分岐の入力スタックも比較するため、この差が出る経路を除けなければ保留します。

### どこまで自動で分かるか

`if x; x && x.foo; end` の内側では、直前の分岐から `x` が真だと分かります。この例は `--lean --sources=iseq,flow,guards` だけで通ります。途中に別のメソッド呼び出しや割り込み確認があれば、そこでローカル変数の値が変わる可能性があります。ブロックに入ったときの前提を、そのまま次の読み出しには使いません。

[固定例 20 件](../test/lean_yield_guards_check.rb)に `Style/SafeNavigation` を適用し、RuboCop が作ったファイル全体を比較しました。追加の前提は `map` と `filter_map`、仮引数 `x` と `y` に指定しました。各行は同じ 20 件に対する累計です。

| 設定 | 採用 | 保留 |
| --- | ---: | ---: |
| `--lean --sources=iseq,flow,guards` | 2 | 18 |
| 最初の設定と `sync-yield` | 2 | 18 |
| 最初の設定と `sync-yield`、`yield-non-false` | 7 | 13 |
| 最初の設定と `sync-yield`、`yield-truthy` | 11 | 9 |

[通る分岐を絞る検査](proof-coverage.ja.md#工程-7-代入と分岐)で最後の行が 10 件から 11 件になりました。

```diff
-xs.map { |x| x && x.foo && x.foo.bar }
+xs.map { |x| x&.foo && x.foo.bar }
```

毎回の `x` が真なら、先頭の分岐はどちらも通過します。最初の `foo` の後、必要ならもう一度 `x.foo` を評価します。2 回目の呼び出しを省く `x&.foo&.bar` は保留します。`nil` を許すと、修正後にだけ `&&` の判定でもう一度割り込みを確認する場合があります。

最も強い設定でも、別の呼び出しや割り込み確認をまたぐ例、引数の分解、既定値付き引数、式に付いた `rescue` などを保留しました。比較条件の境界を調べるための固定例です。標準ライブラリでの採用率はこの表からは分かりません。

### 標準ライブラリで前提が成立しない例

[保留していた 229 件](held-assumptions.ja.md#再現手順)も1 件ずつ再検査しました。既定の比較に `map` と `filter_map` の同期呼び出しと、`x` と `y` が真という前提を加えたときの追加採用は **0 件** でした。

`Style/SafeNavigation` の 21 件中、ブロックの ISeq が変わったのは 2 件です。`open-uri.rb:876` で判定する `options[:progress_proc]` は、`retrbinary` のブロック引数 `str` とは別の値です。もう一つは `optparse.rb:2180` にあります。

```diff
-accept(Float, floatpat) { |s,| s.to_f if s }
+accept(Float, floatpat) { |s,| s&.to_f }
```

`sync-yield:accept,yield-truthy:accept:s` を与えると、この 1 件だけが検査を通りました。しかし `accept` は変換用のブロックを保存し、オプションを解析するときに呼び出します。`--rate` の値を省略すると `s` は `nil` になります。同期呼び出しと引数の両方で前提が崩れるため、この結果を採用数には含めていません。

以下は上記の測定で使った `lib/optparse.rb` を引数にして、別の Ruby プロセスで実行した例です。出力は順に `parse`、`"1.2"`、`nil` でした。

```ruby
path = File.expand_path(ARGV.fetch(0))
trace = TracePoint.new(:b_call) do |t|
  p t.binding.local_variable_get(:s) if t.path == path && t.lineno == 2180
end
trace.enable do
  load path
  parser = OptionParser.new
  parser.on('--rate[=RATE]', Float) {}
  puts 'parse'
  parser.parse!(%w[--rate=1.2])
  parser.parse!(%w[--rate])
end
```

### 証明と MRI での確認

[YieldGuards.lean](../tool/flow_check/YieldGuards.lean) は通常のコンパイル設定を使います。`YieldGuards.binary` は IBF のリテラル表と ISeq の数を照合し、変更された各ブロックについて親の ISeq が変わらず、そのブロックを渡す `send` が指定の名前を持つことを確認します。`initial` は必須の位置引数だけを対象に、ローカル変数表から VM のスロットを特定して、指定された仮引数の条件を[分岐の検査](guard-flow.ja.md)に渡します。変更されたブロックのどれか一つでも検証できないと、そのファイルの組はこの検査を通りません。採用時の `matched_by` は `prism_yield_guards` です。

`compose` は正常な戻り値とその時点の状態から次の呼び出しを決める共通の関数について、任意の回数で各回の開始状態と観測履歴が一致することを示します。例外や割り込みで終了したら次の呼び出しはありません。前提が必要なのは修正前に実際に到達する各回です。実行モデルはメソッド呼び出し、割り込み確認、終了状態を保ち、観測対象外のスタック操作などを除きます。共通の外部処理と、配列などの生成が成功すれば真の値を返すことを仮定します。実際の `map` の実装や、渡される引数の全履歴が前提を満たすかは証明していません。

[計測用 MRI](../tool/flow_check/mri/yield_guards.rb) で同じ IBF を検査し、修正前後を実行しました。呼び出し 0 回から 3 回、2 回目の例外、分岐やブロック終了時、例外でフレームを外すときの割り込みなどを含みます。履歴には `foo` の呼び出し、割り込み確認時のスタック、フレームの終了、結果を含めました。

| 入力の区分 | 組数 | 履歴の一致 | 結果の一致 |
| --- | ---: | ---: | ---: |
| 前提を満たす入力 | 136 | 136 | 136 |
| `x.foo if x` の 2 回目に `nil` | 8 | 1 | 8 |
| `x && x.foo && x.foo.bar` の 2 回目に `nil` | 8 | 2 | 7 |
| 2 回目に `false` | 24 | 3 | 3 |

2 回目に到達する前に割り込んだ組も含みます。割り込みは計測用の MRI で指定位置に例外を注入したものです。`x && x.foo && x.foo.bar` の対照例では、割り込みなしなら両版とも `[1, nil, 3]` を返しました。2 回目の分岐確認で例外を注入すると、修正後だけその位置に到達して `Interrupt` になりました。

## rescue と ensure を含むブロック

ここからの例は `specialized_instruction: false` でコンパイルします。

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

この検査の対象は下の例のように、引数なしの呼び出しに 2 引数のブロックを渡し、戻り値を別のメソッドに渡す形です。ブロックには 1 層以上の `rescue` と `ensure` があり、真の側で文字列を組み立てて例外を発生させ、偽の側で `nil` を返します。`retry`、`redo`、先頭の `redo if repeat?` はそれぞれ省けます。この検査は 1 ファイルの比較につき、1 つのブロック内の変更を扱います。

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

標準ライブラリの再検査には[保留した修正の抽出手順](held-assumptions.ja.md#再現手順)で作る `$out/real.jsonl` を使いました。

```sh
map='sync-yield:map,yield-truthy:map:x,yield-truthy:map:y'
filter='sync-yield:filter_map,yield-truthy:filter_map:x,yield-truthy:filter_map:y'
bundle exec ruby tool/cop_audit/assumptions.rb --assume="$map,$filter" "$out/real.jsonl" |
  jq -s 'map(select(.before != .after)) | length'
```

固定例と証明は次のコマンドで検査できます。

```sh
(
  cd tool/flow_check
  lake build flow-check repeat-check
  lake env lean Axioms.lean
  lake env lean experiments/RepeatTests.lean
)
bundle exec ruby test/lean_repeat_check.rb
bundle exec ruby test/lean_yield_guards_check.rb
```

`archive` は MRI 4.1.0preview2 のソースアーカイブの絶対パスです。

```sh
cd tool/flow_check
dir=$(mktemp -d)
sh mri/build.sh "$archive" "$dir/probe"
ruby mri/repeats.rb "$dir/probe/miniruby"
ruby mri/yield_guards.rb "$dir/probe/miniruby"
```
