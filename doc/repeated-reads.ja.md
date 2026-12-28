# 同じ値を 2 回読む式

`source && source.run` を `source&.run` にすると、`source` が `nil` のときはどちらも `nil` になります。ほかの値では二つの違いがあります。

* `source` が `false` の場合、元の式は `false` を返します。変更後は `false.run` を呼びます。
* 真と扱われる場合、元の式は `source` をもう 1 回評価します。2 回目に違うオブジェクトが返ると、`run` の呼び先が変わります。2 回目だけ例外が出たり、カウンターが進んだりすることもあります。

`--assume` でこの二つを別々に指定できます。

```sh
queneau --diff --assume=pure:source,non-false:source
```

`pure:source` は、同じ状態で続けて呼ぶと同じ値が返り、正常に戻ったときにほかの状態が変わらないという前提です。`==` で等しくても、別々のオブジェクトを返す場合には使えません。`non-false:source` は、正常に戻った値が `false` ではないという前提です。`nil` は許します。`non-nil:source` は `false` を許すので代用できません。

## 前提をどの値に付けるか

| 変更前 | 変更後 | `--assume` の指定 |
| --- | --- | --- |
| `x && x.run`（`x` は引数） | `x&.run` | `non-false:local:x` |
| `x.run if x`（`x` は引数） | `x&.run` | `truthy:local:x` |
| `x.run if x`（`x` が `nil` でもよい場合） | `x&.run` | `non-false:local:x,unobserved-branch-polls` |
| `source.run if source` | `source&.run` | `pure:source,truthy:source` |
| `@job && @job.run` | `@job&.run` | `pure:@job,non-false:@job` |
| `Jobs::DEFAULT && Jobs::DEFAULT.run` | `Jobs::DEFAULT&.run` | `pure:const:Jobs::DEFAULT,non-false:const:Jobs::DEFAULT` |
| `source.job && source.job.run` | `source.job&.run` | `pure:source,pure:job,non-false:job` |

`truthy:` なら `nil` と `false` の両方を除きます。通常のローカル変数では、同じフレームの同じスロットを 2 回読むことから読み直しの条件を導けます。`local:x` にはその位置の値への条件だけを指定します。代入があるなら、メソッドに入ったときの `x` と違う可能性があります。

`pure:` の対象は引数とブロックを持たない呼び出し、`@job`、`@@job`、`$job`、`const:Jobs::DEFAULT` などです。`::Jobs` のように先頭の `::` がある場合は `const:::Jobs` です。名前の指定は同じコマンドで検査する全ファイルに及びます。`pure:job` はレシーバーのクラスを限定しません。定数の自動読み込み、変数の読み取りフック、別のスレッドによる変更などがある場合は、読み直しても同じという前提が成り立つとは限りません。

## Ruby の命令から何を確認できるか

[読み取りの検出](../tool/flow_check/SiteReads.lean)では、両方の命令列から変数スロットや定数のパス、呼び出す名前とフラグを調べます。`@job` の再評価を消すと、インスタンス変数のキャッシュが一つ減ります。後ろにある読み書きや `defined?(@job)` のキャッシュ番号もずれることがあります。

`pure:@job` などの読み取りの指定や `unobserved-branch-polls`、`unobserved-forward-jumps` がある場合、[キャッシュ番号の検査](../tool/flow_check/SiteCaches.lean)は各命令列で 0 から始まる連番を 1 回ずつ使い、途中で一度だけ末尾から 0 に戻る並びも含めて調べます。例えば `ensure` の命令に先に番号が付くと、実行順では `1, 2, 3, 0` という並びが現れます。このときは先頭の番号も保存します。分岐の合流で先頭の番号が変わる場合も、両側で読み書きの順番と保存した情報から番号を復元して元の命令列に完全に戻ることを確かめます。個数は読み取りを 1 回省くたびに 1 減らし、変数の名前、読み書きの種類、`defined?` が積む値、ほかの命令と分岐は引き続き比較します。番号に共有や欠番がある場合は、末尾の枠をその命令だけが使っているときに限り削除できます。

[分岐の合流](forward-jumps.ja.md#インスタンス変数に代入する場合)では、複数の書き込み命令を一つにまとめることもあります。修正前後でキャッシュ枠の総数が異なるときは、両方で各枠をちょうど一つの命令が使うことを要求します。読み直しを省くには、従来どおり `pure:@job` などの前提が別に必要です。

[`readFor_recover`](../tool/flow_check/SiteLaws.lean) はこの変換から元の比較用の命令列を復元できることを示します。キャッシュ番号自体をプログラムが観測せず、番号が変わっても同じ変数を同じように読み書きすることは VM モデルの前提です。

[名前から条件を導く証明](../tool/flow_check/BodyReadContracts.lean)と[読み取りを繰り返す証明](../tool/flow_check/BodyReads.lean)を組み合わせて、最初の評価が終わった後の状態を求めます。呼び出しを連ねた場合も、途中の読み取りにはそれぞれ `pure:` が必要です。最後に得た値だけが分岐の条件になります。

`source && source.run` の[短絡評価の証明](../tool/flow_check/BodyShortCircuit.lean)は、変更前の `branchunless` と変更後の `branchnil` を実際の位置で調べます。

1. 最初の評価で例外が出れば、両側で対応する例外処理に入ります。
2. 結果が `nil` なら、どちらも `nil` が 2 個積まれた状態で割り込み確認を行います。割り込みが届く場合は有効な例外処理表も照合します。
3. 真と扱われる値なら、どちらも分岐を通過します。元の側で値を捨てて読み直すと、変更後の側と同じ状態になります。続きの呼び出しや引数評価は共通の命令として検証します。

[読み取りのモデル](../tool/flow_check/BodyReadVM.lean)では、宣言した操作に現在の状態から結果を返す関数を与えます。失敗時には状態の変更を伴う例外も表現できます。[`Stack.Getters.binary`](../tool/flow_check/BodyReadRuntime.lean) は、このモデルの下で、ローカル変数の値に条件を必要としない対象だけで構成された変更について、任意の初期状態からの実行の一致を示します。適用できる場合は [SiteInventory](../tool/flow_check/experiments/SiteInventory.lean) の `getters` に定理名が出ます。ローカル変数の値に条件がある場合には、別に[入口の条件を検査](entry-conditions.ja.md)できます。

名前に対する前提は利用者の宣言です。Ruby が実行時にその動作をするかは証明の外です。例えば `source` 自体のメソッド呼び出しを数えるトレーサーがある場合は、読み取り 1 回分の差を観測できます。

### 多重代入から値を追う

```ruby
a, b, x = 1, 2, false
x.run if x
```

`x&.run` に変えると `false.run` が呼ばれます。`non-false:local:x` を指定しても、代入で確実に `false` が入るなら保留します。右辺の `false` を `nil` に変えると、`unobserved-branch-polls` も指定した場合に採用できます。

- [配列定数の展開](../tool/flow_check/BodyPacked.lean)では、`expandarray` の入力に到達する経路を調べます。`putobject` または `duparray` が使う配列を IBF から読み、担当する要素や不足分の `nil` を求めます。残りの値をまとめた配列そのものに要素の条件は使いません。読み出しや展開が成功したときに MRI が所定の内容を積むことが前提です。
- [スタックの並べ替え](../tool/flow_check/BodyRelay.lean)では、`opt_reverse` の対象になる範囲だけを逆順に追い、変数ごとに代入元を調べます。別の変数に入る `false` は `x` の判定に影響しません。
- [途中に呼び出しがある場合](../tool/flow_check/BodyLocals.lean)は、戻った後も同じ値が必要な場合と、`false` 以外のような性質だけが必要な場合を分けます。後者で必要なスロットと条件は検査記録の `preserved_properties` に残ります。外側の変数を書き換えるブロックや割り込み処理が条件を破れば、判定の前提は成立しません。

## 最初の読み取りで状態が変わる場合

`current_user && current_user.name` で[2 回目の呼び出しを省くための 4 条件](evidence-progress.ja.md#同時に成立する実行)を検査した。最初の計算で書き込みがあっても、同じ参照を読み直して `name` を呼ぶ位置まで実際に両版の命令を進められる。[実行時に各条件が破れる例](evidence-progress.ja.md#実行時に条件を一つ変える)では、読み取り結果、書き込み、例外、割り込みを個別に変えている。

```sh
queneau --diff --assume=unobserved-repeat:fetch,non-false:fetch
```

`fetch && fetch.succ` を `fetch&.succ` にするとき、`fetch` の初回の計算には副作用があっても構いません。最初の呼び出しは両側に残ります。初回に真と扱われる値が返ったときだけ、直後の 2 回目が同じオブジェクトを返し、追加の作用や例外、割り込み確認を観測しないと仮定できます。`nil` を返した場合は読み直さないので、`nil` がキャッシュに残る必要はありません。対象は `self` への、引数とブロックを持たない単独の呼び出しです。`x.fetch` や `fetch.job` を繰り返す場合には適用しません。

[具体的なモデル](../tool/flow_check/BodyReadVM.lean)では、キャッシュに値があればその値を使い、なければ初回の計算後の状態でキャッシュを引き直せることから条件を導きます。キャッシュがずっと有効であることや別のレシーバーで同じ値を返すことは求めません。

**`@cached ||= compute` でも、2 回目の呼び出し内部の割り込み確認は変わります。** [計測用 MRI での実例](stdlib-observations.ja.md#同じ値を返すキャッシュでも割り込みの機会が変わる)では、呼び先を含めて計測すると `rescue Interrupt` に入るかどうかが変わりました。`pure:` についても、呼び出し回数や内部の割り込み確認を観測する場合は仮定が成り立ちません。

## 条件にメソッド呼び出しがある場合

```ruby
def label(x)
  x.to_s if !x.nil?
end
```

`x&.to_s` との比較では、`false` も両側で `"false"` を返します。読み取る値と、その値を判定するメソッドに別々の前提が必要です。

```sh
queneau --diff --assume=non-nil:local:x,nil-comparison,boolean-negation
```

* `nil-comparison` と `boolean-negation` によって `nil?` と `!` が副作用や例外を伴わず通常の真偽値を返すと仮定します。`x != nil` なら `nil-comparison` だけで条件を判定できます。
* `non-nil:local:x` は、この位置で読み取った `x` が `nil` にならないという前提です。`nil` の場合も返り値は同じですが、分岐が割り込みを確認するとき、変更前のスタックの末尾は `false`、変更後は `nil, nil` です。
* `source.run if !source.nil?` では、`pure:source,non-nil:source` と上の二つの判定の前提を使えます。`unobserved-repeat:source` が再度の呼び出しを保証するのは真と扱う値に限られるため、こちらを選ぶときには `truthy:source` が必要です。

[条件の評価](../tool/flow_check/BodyPredicate.lean)は、`!`、`nil?`、`== nil`、`=== nil`、`!= nil` を並べた実際の命令を使います。[短絡評価の証明](../tool/flow_check/BodyShortCircuit.lean)では、許した入力ごとに条件が成立し、分岐で割り込み確認が起きず、読み直した値とスタックの残りも一致することを示します。たとえば `!!x` は `false` で成立しないので、`non-nil:local:x` だけでは足りません。

[読み取りと判定を組み合わせたモデル](../tool/flow_check/BodyReadRuntime.lean)は、指定した判定だけに通常の実装を与えます。比較の右辺が `nil` 以外のときは元の実装を呼びます。`pure:nil?` のように同じメソッドに読み取り用の実装を与えると、通常の判定と同じ結果を返す保証がないため、このモデルの定理を適用しません。

### 同じ条件でも割り込みの機会が違う

```ruby
def label(x)
  x.to_s if !x.nil?
rescue Interrupt
  :interrupt
ensure
  record
end
```

この例では `x` が通常のオブジェクトでも保留します。試した MRI では、元のコードは `to_s` の直後に `nil` を積む側を飛び越える `jump` を実行しました。前方への `jump` も割り込みを確認します。`x&.to_s` の側にはこの命令がありません。該当するフレームの最初の分岐またはジャンプで割り込みを発生させると、変更前は `:interrupt`、変更後は `to_s` の結果が返りました。両方で `ensure` を実行しました。

`x.to_s unless x.nil?` にも差があります。例外処理がなくても、`x` が `nil` 以外のとき元の分岐はジャンプし、変更後の `branchnil` はジャンプしません。式の真理値が一致しても、この経路の違いは残ります。

[計測用のコード](../tool/flow_check/mri/filters.rb)では、4 種類の条件、例外処理の有無、修正前後、7 種類の入力、割り込み注入の有無、命令の特殊化の有無を組み合わせて **448 回** 実行しました。入力には `nil?` と `!=` を独自に定義したオブジェクトも含めました。この場合は割り込みを入れなくても `to_s` の呼び出しが増える例があります。

## 途中の値を何度も読み直す場合

```ruby
# 変更前
source && source.child && source.child.item && source.child.item.touch

# 変更後
source&.child&.item&.touch
```

正常に最後まで進むと、`source` を呼ぶ回数は 4 回から 1 回、`child` は 3 回から 1 回、`item` は 2 回から 1 回に減ります。`touch` はどちらも 1 回です。読み直す 3 種類の呼び出しそれぞれに、同じ状態なら同じ値を返し余分な作用がないことと、`false` を返さないことが必要です。

```sh
queneau --diff --assume=pure:source,non-false:source,pure:child,non-false:child,pure:item,non-false:item
```

[連鎖の検査](../tool/flow_check/BodyReadChain.lean)は、途中の判定ごとに次の点を確かめます。判定の数に固定の上限はありません。

1. そこまでの式を先頭から読み直した命令が、実際に省略された命令と一致する。
2. 値が `nil` なら、両側が同じスタックで割り込みを確認する。正常時の飛び先と、割り込みが届いたときの例外処理表がそれぞれ対応する。
3. 続ける場合には、読み直した後の状態が、値を保持した側の状態と一致する。その時点までに例外が起きたら、後の呼び出しは実行しない。

たとえば `source.child` が 2 回目だけ例外を送出すると、変更後だけ `touch` に到達できます。`child` の呼び出しが安定しているという前提が必要な理由です。最後の `touch` にはこの前提を置いていません。

### 途中案を採用できなくても完成案が通る例

RuboCop 1.93.0 の `Style/SafeNavigation` に `MaxChainLength: 8` と `ConvertCodeThatCanStartToReturnNil: true` を指定すると、この例は 3 回に分けて修正されました。

| 段階 | 式 | `source` が `nil` のときに分岐が割り込みを確認する回数 |
| --- | --- | ---: |
| 元の式 | `source && source.child && source.child.item && source.child.item.touch` | 1 |
| 1 回目 | `source&.child && source.child.item && source.child.item.touch` | 2 |
| 2 回目 | `source&.child&.item && source.child.item.touch` | 2 |
| 3 回目 | `source&.child&.item&.touch` | 1 |

[計測用 MRI のテスト](../tool/flow_check/mri/read_chain.rb)では、2 回目の確認で割り込みを発生させると、二つの途中案だけが `rescue Interrupt` に入りました。どの段階でも `ensure` は 1 回です。3 種類の式と完成案のペア、17 種類の入力、割り込み注入なし・1 回目・2 回目、命令の特殊化の有無を合わせて 612 回実行しました。入力には途中の異なる呼び出しでの例外、呼び出し回数が観測できる場合、2 回目だけ失敗する場合も含めました。

[修正案の選択](../lib/queneau/selector.rb)では、まとめた修正も個々の修正も比較で一致しない場合、同じ Cop がその続きに生成する案も試します。途中案を比較の基準にせず、この例なら元の式と 3 回目の案を直接比較します。`--commit=all` でこの一組をコミットし、`--verify=all` でも上の 6 個の前提で検証できました。いずれか一つでも外すと保留します。

## 途中の呼び出しに `&.` を付ける場合

```ruby
# 変更前
source && source.one.two

# 変更後
source&.one&.two
```

`source` が返す値への条件だけでは足りません。`one` が `nil` を返すと、元は `nil.two` に進み、変更後は `two` を呼びません。

```sh
queneau --diff --assume=pure:source,non-false:source,non-nil:one
```

`one` を呼ぶ回数は変わりません。`one` は状態を更新しても、例外を投げても構いません。正常に戻ったときの値が `nil` でなければ、追加した `branchnil` は通過するだけです。`false` でもこの条件を満たします。引数やブロックを受け取る `one` は、この名前による前提の対象外です。

反対に、`source && source&.two` から `source&.two` に変わるとき、読み直しまで到達した値は既に真と扱われています。`source` が `nil` を返すことを禁止する必要はありません。

`prism_return_guards` は、これらの分岐や `s = lstat!; s && s.file?` から `s = lstat!; s&.file?` への変更を、[命令列全体の検査](whole-iseq.ja.md)で確かめた結果です。戻り値の条件だけを指定した場合も適用できます。以前からある各命令列での個別の検査が通ると、`prism_returns` と表示される場合があります。

[通過する分岐の検査](../tool/flow_check/BodyFallthrough.lean)では、分岐が何個続いても、一つずつ元の命令で確かめます。受け取る値が `nil` ではないと分かれば `branchnil` を、真と分かれば `branchunless` も通過すると示せます。この検査は呼び出しの後ろで `&.` が増える場合と減る場合の両方に適用します。途中の別の分岐から飛び込める場合は保留します。

### 引数とブロックを区別する

```ruby
# 変更前
source && source.one(key) { |n| visit(n) }.perform

# 変更後
source&.one(key) { |n| visit(n) }&.perform
```

```sh
queneau --diff --assume='pure:source,non-false:source,non-nil:one/1/block'
```

`non-nil`、`non-false`、`truthy` では、メソッド名の後に位置引数の個数を指定できます。ブロックを直接渡す場合はさらに `/block` を付けます。

| 指定 | 対象 |
| --- | --- |
| `non-nil:one` | `x.one`、`one()` |
| `non-nil:one/1` | `x.one(key)`、`one(key)` |
| `non-nil:one/0/block` | `x.one { work }` |
| `non-nil:one/1/block` | `x.one(key) { work }` |
| `non-nil:one/1/blockarg` | `x.one(key, &callback)`、`x.one(key, &:value)`、`x.one(key, &nil)` |
| `non-nil:+/1` | `x + y`、`x.+(y)`。`/` 演算子なら `non-nil://1` |

`/blockarg` は `&` で引数を渡す呼び出しです。`&nil` も含むので、実行時にブロックが必ずあるとは限りません。`/block` と `/blockarg` の一方の指定で他方は通りません。キーワード引数と `*args` はこの指定の対象外です。前提は同じ指定に合うすべての受け手と引数に適用します。`non-nil:fetch/1` を指定すると、`Hash#fetch` でキーに対応する値が `nil` の場合に前提が崩れます。引数やブロックの評価中に例外が出ることは許しています。

[呼び出しの照合](../tool/flow_check/ReturnLaw.lean)では、実際の命令のフラグ、引数の個数、ブロックの有無を読みます。ブロックを直接書いた呼び出しでは、[`block_bodies`](../tool/flow_check/BodyImage.lean) が[親の参照と子孫の範囲](../tool/flow_check/BodyBlocks.lean)を確認します。修正前後どちらから辿っても、ブロックとその内側にある ISeq の正規化後のコードとフレームは同じです。メソッドの呼び出しは引数の評価後に両側で同じ操作を行い、同じ作用や例外を生じるというモデルです。実際のメソッドの定義や Ruby VM のブロックの実装までは検証しません。

[計測用の例](../tool/flow_check/mri/retained_call.rb)を MRI で 432 回実行しました。引数の途中での割り込み、2 回目の `yield` 中の例外、入れ子のブロック、`next` を含めて、作用の順序と `ensure` の実行を照合しました。`one` が `nil` を返すと元の式だけが `nil.perform` で失敗します。`one { break nil }` でも差があり、この例は分岐先の検査で保留になりました。

同じ 6 組を別々のファイルに入れ、`Style/SafeNavigation` で 5 組の変更を `--commit=all` でまとめて `--verify=all` で検証できました。`break nil` のファイルは変更しませんでした。`source` の二つの条件と `one` の四つの条件のうち、いずれを外しても一括検証は通りません。

### 先にある分岐の飛び先が変わる場合

`source&.pick.finish(last)` を `source&.pick&.finish(last)` にすると、二つの呼び出しに条件が必要です。

* `source` が `nil` なら `pick` は両方で呼ばれません。元の式だけが `last` を評価し、`nil.finish` を呼びます。
* `source` が `nil` でなくても、`pick` が `nil` を返せば同じ差が出ます。

```sh
queneau --diff --assume=non-nil:source,non-nil:pick
```

この例の `source` は引数なしのメソッド呼び出しです。同名のローカル変数にはこの宣言は適用されません。

先頭の `&.` は修正前後にあります。命令名が同じでも、`nil` のときにジャンプする先が変わります。[候補の探索](../tool/flow_check/SiteFallthrough.lean)では命令の追加や削除による番地のずれをそろえてから、残った飛び先の差を調べます。[`Skip.sound`](../tool/flow_check/BodyFallthrough.lean) は元の各命令を読み、戻り値の条件から、その分岐が両方で通過するだけで割り込み確認も行わないことを導きます。呼び出しの途中での例外や割り込みは残ります。

2026 年 12 月 27 日、MRI 4.1.0preview2 と RuboCop 1.93.0 の `Lint/SafeNavigationChain` で、`-A` による 67 組を調べました。`-a` による修正はありません。`--lean` 単独では 0 組、[14 個の宣言](../tool/cop_audit/navigation-assumptions.txt)のうち演算子と `/blockarg` を除くと 64 組、すべて加えると **66 組**が通りました。66 組とも `Uniform.binary` の条件を取り出せ、必要な宣言だけで完成案を再現できました。候補の比較は 59 組が 1 回、7 組が 2 回です。`&.` を使うコードでは実際に `nil` を許すこともあるため、これらは検証の範囲を測る仮定です。

[固定した 6 組](../tool/flow_check/mri/redirected_tests.rb)を実際の Cop で直して `--commit=all` と `--verify=all` を通しました。`source`、`pick` の 3 種類の呼び方、`middle`、`+` の計 6 個の条件のどれを取り除いても一括検証を通りませんでした。計測用の MRI では 13 種類の入力、特殊化の有無、割り込みなしと 1・2・3 回目の分岐への注入、前後の両方で **1,248 回**実行しました。前提を満たす入力では値、例外、引数の評価、`to_proc`、2 回の `yield`、`ensure`、分岐での割り込み確認が一致しました。前提を外すと、先に `nil` が出た位置によって、確認地点と実行される引数が変わりました。

### 代入の値とメソッドの戻り値

残る 1 組は `x&.foo[bar] = baz` から `x&.foo&.[]=(bar, baz)` への変更です。代入式の値と `[]=` の戻り値が異なる場合があります。`nil` が現れない入力で差を確認するため、次の例を作りました。

```ruby
class Store
  def foo = self
  def []=(key, value)
    @entry = [key, value]
    :stored
  end
end

x = Store.new
p(x&.foo[:key] = 42)
```

上のコードを実行すると `42` を出力します。`rubocop -A --only Lint/SafeNavigationChain` で最後の行が `p(x&.foo&.[]=(:key, 42))` になり、出力は `:stored` になりました。これは Unsafe の修正です。Queneau は既定設定でも、`nil` に関する前提を加えても変更を保留しました。

[実行手順](../tool/cop_audit/README.md)で抽出した 4 ファイルの `"$@"` と `enabled` を使って再計測できます。

```sh
jq -c 'select(.cop == "Lint/SafeNavigationChain")' "$@" > "$out/chain.jsonl"
(
  cd "$out/enabled" || exit 1
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tool/entry_report.rb" \
    "$(paste -sd, "$tool/navigation-assumptions.txt")" example.rb "$out/chain.jsonl" > "$out/chain.json" || exit 1
  jq '.summary' "$out/chain.json"
)
ruby tool/flow_check/mri/redirected_tests.rb "$MRI/miniruby"
```

### 引数を含む呼び出しを読み直す場合

```ruby
# 変更前
table.fetch(index(key.id), :fallback).perform if table.fetch(index(key.id), :fallback)

# 変更後
table.fetch(index(key.id), :fallback)&.perform
```

```sh
queneau --diff --assume='pure:id,pure:index/1,pure:fetch/2,truthy:fetch/2'
```

`key` はローカル変数です。`id`、`index`、`fetch` はすべて、成功した場合に観測できる作用を残さず、同じ条件で繰り返しても同じ値を返すという前提です。最後の `fetch` については `nil` と `false` のどちらも返さないと仮定します。`table[n]` であれば `pure:[]/1,truthy:[]/1` と書きます。同名の呼び出しは受け手や添字ごとに区別しません。

[引数と呼び出しの列](../tool/flow_check/SiteReads.lean)を検査し、最初の受け手より下の値を使わず、最後に値が一つだけ残ることを確認します。引数は定数値を積む命令、`self`、ローカル変数の読み出し、前提を指定した位置引数だけの呼び出しを入れ子にできます。割り当てを伴う文字列や配列の生成、代入、ブロック付きの呼び出しは対象外です。修正前の 2 回と修正後で同じ引数の評価が必要です。

[`balanced`](../tool/flow_check/BodyReads.lean) は、正常終了すると結果以外のスタック、ローカル変数、受け手、外部の状態、観測の履歴が保たれることを示します。[`declared`](../tool/flow_check/BodyReadContracts.lean) は途中の呼び出しすべてについて前提があることと、最後の戻り値の条件を確かめます。[読み出しの実装](../tool/flow_check/BodyReadVM.lean)は、失敗した操作の例外やそれまでに生じた作用を残せます。

[計測用の例](../tool/flow_check/mri/indexed_reads.rb)は 528 回実行しました。`table[:key].perform if table[:key]` をメソッドの最後に置いた例は通りました。同じ式に `rescue` と `ensure` を付けると、成功時の `perform` の後に前方ジャンプが残ります。その位置に割り込みを入れると修正前だけで `Interrupt` を受け取り、検査も保留になりました。2 回目に限って例外を送出する Hash のデフォルト処理や、`key.id` がカウンターを進める例は `pure` を満たしません。[実際の標準ライブラリで前提が崩れた例](stdlib-observations.ja.md#引数と添字の読み直しで実行回数が変わる)もあります。

## `nil` を許すと保留になる例

ここでは割り込みの機会とその時点の状態も比較します。`unobserved-branch-polls` を指定すると、[二つの分岐の違いを考慮して `nil` を含む経路を検査](branch-polls.ja.md#条件を省いた呼び出しを元の版と比べる)できます。

| 変更前 | 変更後 | `x` が `nil` のときに観測した差 |
| --- | --- | --- |
| `x && x.touch && :last` | `x&.touch && :last` | 元は末尾に飛ぶ。変更後は次の `&&` に進み、割り込み確認が 1 回増える |
| `x && x.touch; :last` | `x&.touch; :last` | 元は割り込み確認時のスタックに `nil` が 1 個、変更後は 2 個 |
| `if x; x.touch; end` | `x&.touch` | 同じくスタック上の `nil` が 1 個から 2 個になる |

最初の例では、同じ値をスタックに積んでいても、`nil` の場合に飛ぶ先が異なります。`truthy:local:x` の下では、両方の分岐でその行き先に進まないと証明できます。`touch` の戻り値による次の分岐と `:last` は両側で照合します。

`x.run if x` の場合も、`truthy:local:x` が成り立つと、割り込み確認の違いが出る側には進みません。メソッドの末尾では、変更前の命令に `leave`、`putnil`、`leave` が並ぶことがあります。[最初の `leave` の実行](../tool/flow_check/BodyTerminal.lean)を両側で対応付け、割り込みが届いた場合の例外処理表も照合します。残る `nil` を返す経路は、ほかの分岐や引数の初期化などから入れないことを確かめてから取り除きます。`run` の呼び出しは引き続き検査するので、`x&.other` に変えると保留になります。

[計測用 MRI](../tool/flow_check/mri/reads.rb) で[固定した入力](../tool/flow_check/mri/read_fixtures.rb)を 168 回実行しました。うち 18 回は `@x` の読み取りの後ろに代入と `defined?` がある場合です。割り込みを入れない場合と、分岐時の 1 回目または 2 回目に `Interrupt` を送出させた場合を照合しました。最初の例で 2 回目に送出させると、変更後だけ `rescue Interrupt` に入り、両側で `ensure` が実行されました。途中の `one` が記録を残してから例外を投げた場合も両側で同じ記録が残りました。`one` が `nil` を返すと、`non-nil:one` を満たさないため、実際に例外の有無が変わりました。OS のシグナルの到着時刻を再現した実験ではありません。

## 公式 spec での測定

2026 年 12 月 27 日、MRI 4.1.0preview2、Prism 2.1.0、RuboCop 1.93.0、Lean 4.24.0 で測定しました。[真偽の検査の測定と同じ入力と設定](predicate-observations.ja.md#再現手順)を使い、`--assume` の値だけを下のように変更しました。

```sh
--assume='pure:foo,non-false:foo,pure:bar,non-false:bar,pure:baz,non-false:baz,pure:@foo,non-false:@foo,pure:@@foo,non-false:@@foo,pure:$FOO,non-false:$FOO,pure:const:FOO,non-false:const:FOO,pure:const:FOO::BAR,non-false:const:FOO::BAR,non-nil:one'
```

抽出した 12,228 件に、対象の Cop をそれぞれ単独で適用しました。分母は各モードで実際に書き換えがあった組数です。`-A` は `-a` で変更されたものも含みます。

| 判定 | `-a` 6,885 組 | `-A` 10,232 組 |
| --- | ---: | ---: |
| 既定 → 上記の前提を追加 | 3,428 → 3,428 | 3,520 → 3,607 |
| `--lean` → `--lean` に上記の前提を追加 | 3,404 → 3,404 | 3,500 → 3,587 |

増えた 87 組は全て `Style/SafeNavigation` の `-A` による変更です。この Cop の 451 組では、`pure:` の指定のみ、または `non-false:` の指定のみで追加採用できたものはそれぞれ 0 組でした。どちらのモードでも採用から保留に変わった組はありません。87 組をファイルに分けて `SiteInventory` で再検査すると、全組で `getters` とファイル全体の入口検査が通りました。

内訳は、`source && source.run` などが 57 組、`source && source&.run` などが 6 組、`non-nil:one` も必要なものが 24 組でした。`one` にブロックを渡す 6 組は最後の 24 組と見た目が似ていますが、前提の対象外です。

一方、[標準ライブラリの保留 125 件](after-laws.ja.md)のうち、この Cop の 14 件はいずれも元の条件分岐で値を複製しません。`nil` を許す前提だけでは、今回の検査で新しく採用できるものは 0 件です。

### 真と扱えることを仮定する場合

上のコマンドの `non-false:` をすべて `truthy:` に置き換えました。`non-nil:one` はそのままです。`653e212` での記録です。

| 判定 | `-a` 6,885 組 | `-A` 10,232 組 |
| --- | ---: | ---: |
| 既定 → 強い前提を追加 | 3,428 → 3,428 | 3,520 → 3,772 |
| `--lean` → `--lean` に強い前提を追加 | 3,404 → 3,404 | 3,500 → 3,752 |

追加の 252 組は `Style/SafeNavigation` が 228 組、`Lint/RedundantSafeNavigation` が 10 組、`Lint/SafeNavigationConsistency` が 14 組です。87 組はこの数に含まれます。`--lean` で増えた 252 組を個別のファイルに分けると、252 組すべてで `getters` とファイル全体の入口検査が通りました。

これは spec の例に登場する名前について前提を置いた計測です。実プロジェクトでその前提が成り立つ割合や修正できる割合を表す数値ではありません。

### 保留した分岐に割り込みを入れる

[63 個の宣言](../tool/cop_audit/spec-assumptions.txt)で `Style/SafeNavigation` の 451 組のうち 306 組が通りました。途中の `baz` にも `pure:baz,non-false:baz` を加えると 312 組になりました。1 組はコメントの並び替えで、138 組は命令列の違いで保留です。

命令列で保留した 138 組は、23 通りの式に 6 種類の受け手を組み合わせると、修正前と修正後の両方をバイト単位で再現できました。[固定した式](../tool/flow_check/mri/navigation.rb)をメソッドに入れ、受け手が毎回同じ真と扱える値を返す場合を MRI で実行しました。

| 修正前の形 | 組数 | 修正前だけで実行された割り込み確認 |
| --- | ---: | --- |
| `x.bar unless x.nil?`、`unless !x` など | 102 | 条件分岐で 1 回 |
| `x.nil? ? nil : x.*(42)` | 6 | 条件分岐で 1 回 |
| 三項演算子の並び | 6 | 条件分岐で 1 回 |
| `results[0] = x ? x.bar : nil` | 6 | 前方ジャンプで 1 回 |
| 三項演算子を引数や `<<` の右辺で使う | 6 | 前方ジャンプで 2 回 |
| `x[1].bar if x[1]` | 6 | この経路では差なし |
| `x && x.one { … }.two(baz) { … }` | 6 | この経路では差なし |

126 組では、最初の分岐またはジャンプの割り込み確認で `Interrupt` を発生させると、修正前だけで例外を受け取りました。例えば `x.bar unless x.nil?` は `nil?` が偽のときに分岐してから `bar` に進みます。`x&.bar` は同じ値なら分岐せずに `bar` に進みます。これは VM の検査箇所で人工的に例外を発生させた結果です。通常の OS シグナルの到着頻度は測っていません。

`non-nil:one/0/block` を加えるとブロック付きの 6 組が追加で通りました。`Style/SafeNavigation` は 318 組、全 Cop の `-A` は元の 3,500 組から 659 組増えて 4,159 組です。

さらに `pure:[]/1,truthy:[]/1` を加えると添字の 6 組も通りました。`Style/SafeNavigation` で 451 組中 324 組です。割り込み確認の差を観測した 126 組とコメントの順が変わる 1 組は保留しました。

[照合手順](../tool/cop_audit/README.md#分岐を含む例と-mri-の試験を照合する)では、特殊命令の有無、修正前後、割り込みなし・1 回目・2 回目の組み合わせで 1,656 回の実行を比較します。

### `false` も呼び出しの対象になる場合

```ruby
item.run unless item.nil?
item&.run
```

`item` が引数でこの式が末尾にある場合、`--assume=nil-comparison,unobserved-branch-polls` で判定できます。`nil` ならどちらも `run` を飛ばし、`false` ならどちらも `false.run` を呼びます。後者で `NoMethodError` が起こる場合も比較します。`item.run if item` では `false` のときに呼び出しの有無が変わるので、この指定だけでは保留します。

[条件の解釈](../tool/flow_check/DecisionStep.lean)は `nil?`、`== nil`、`=== nil`、`!= nil`、`!` を扱います。`!` には `boolean-negation` が別に必要です。二項演算では実際にスタック上の右辺が `nil` であることも確認します。各経路を `nil`、`false`、`true`、それ以外に分け、条件の真偽と、後続の呼び出しに渡す元の値を区別します。値を代入する式では [`unobserved-forward-jumps`](forward-jumps.ja.md) が必要になることがあります。

```ruby
foo.one.two(baz) { |e| e.qux } unless foo.nil?
foo&.one&.two(baz) { |e| e.qux }
```

この例では `pure:foo` が必要です。最初の `foo` が `false` でも同じ値を読み直せなければなりません。真のときだけ読み直しを認める `unobserved-repeat:foo` では足りません。さらに `non-nil:one` が必要です。`one` が `nil` を返すと、変更後だけ `baz` の評価と `two` の呼び出しが消えます。`one` が `false` を返したときはどちらも先に進みます。

[指定から命令ごとの前提を導く証明](../tool/flow_check/DecisionContracts.lean)は、読み取りの対象と引数の個数、実際のテスト、呼び出し先を調べます。どの Ruby メソッドがその条件を満たすかは利用者の前提です。`branchnil` が 2 箇所に現れますが、後ろの分岐は `one` の正常な戻り値から通過すると証明できます。[履歴を増やさない区間の証明](../tool/flow_check/BranchSimulation.lean)により、同じ命令が別の位置で割り込みを確認しても、両者を個別に扱えます。

[計測用の MRI](../tool/flow_check/mri/nil_predicates.rb)で、6 形式、13 入力、修正前後、引数の省略と明示、特殊化の有無、割り込みなしと 1〜5 回目への注入の計 **3,744 回**について、各版の予測と実際の履歴を照合しました。途中で例外が起きる入力や `retry`、`ensure` も含みます。`nil` 以外で `nil?` が `true` を返す場合や、判定だけが例外を投げる場合には、変更後だけ呼び出しに進みます。これは `nil-comparison` の条件から外れます。

[同じ 147 個の宣言での測定](spec-entries.ja.md#nil-と-false-の経路を別々に照合した測定)で、`Style/SafeNavigation` の 451 組のうち、読み直しの経路を広げて 324 組から 336 組、`nil` の判定を加えて 444 組、履歴を増やさない区間を割り込み確認の差がある経路とつないで **450 組** を採用しました。残る 1 組は `x.each do` を含む例です。5 件のコメントが元の順で 1、2、5、3、4 と並び替わるため、`pure:x,truthy:x` を指定してもコメントの比較で保留します。

## 標準ライブラリで強い前提を試す

[単独で検査した 229 件](after-laws.ja.md)のうち、`Style/SafeNavigation` は 21 件です。`s = lstat!; s && s.file?` などの 7 件には `non-false:lstat!` があれば足ります。残り 14 件のうち、次の**測定用の仮定**を加えると 7 件が通りました。`7bfb458` の時点の記録です。

```sh
extra='unobserved-repeat:lstat,unobserved-repeat:lstat!,truthy:lstat,truthy:lstat!,pure:@short,pure:@long,truthy:@short,truthy:@long,truthy:local:single_options,truthy:local:not_style,truthy:local:s,truthy:local:now'
```

| ファイル | 追加採用 | 元の式 |
| --- | ---: | --- |
| `fileutils.rb` | 2 | `lstat && lstat.symlink?` と `lstat!` を使う同様の式 |
| `optparse.rb` | 4 | `if @long` の中の `@long.each` が 2 件、`single_options.scan` と `s.to_f if s` が各 1 件 |
| `time.rb` | 1 | `if now && now.respond_to?(:getlocal)` |

[35 ファイルでの測定](aliases-and-slices.ja.md#234-件を一括で検査する)で `laws` に `,$extra` を追加し、`--lean` を付けて `--commit=all` と `--verify=all` を実行しました。入力の Git tree は `ec37ad9861b2d1080bf618978057e7048badf0f0`、出力は `57e99e8b83e352beb680f79d51d2ff2e4f750fbc` で、18 ファイルを一括検証できました。

元の Unsafe 347 件のうち、[同じ条件で追加前に通った 233 件](semantic-coverage.ja.md)と合わせて 240 件です。RuboCop の再集計では 112 件から 106 件に減りました。別の指摘と重複して消えた 2 件に加えて、変更後の `now&.respond_to?(:getlocal)` に `Lint/RedundantSafeNavigation` が 1 件新しく出るため、単純な引き算とは一致しません。

[キャッシュ番号を復元する検査](../tool/flow_check/SiteCaches.lean)を加えた `09a54a3` でも同じ測定を行いました。`optparse.rb` の `@short.each` がさらに 2 件通り、追加採用は 14 件中 9 件になりました。18 ファイルの `--commit=all` と `--verify=all` に成功し、元の 347 件中 242 件に対応、再集計の残りは 104 件です。出力の Git tree は `318d9fe929287d5b190ef993daa74a06e2c080b4` でした。

[このときの 83 本、125 箇所の条件](entry-conditions.ja.md#多重代入で途中の配列を読む場合)も検査しました。`getopts` では `args.shift` の後の配列の先頭に条件が残ります。

**実際の呼び出しではこの仮定が崩れます。** 例えば `Time.parse` は `now` に `nil` を受け取れます。`lstat!` も失敗時には `nil` を返すことがあり、メモ化されていても 2 回目に割り込み確認が入る場合があります。[実行例と前提が崩れる理由](stdlib-observations.ja.md)に詳しく記録しています。

### 位置引数がある場合の標準ライブラリの試行

[整数の比較を含めて 266 件を採用したとき](integer-order.ja.md#標準ライブラリでの試行)の `laws` に次の宣言を追加し、同じ 35 ファイルで `--lean --commit=all` と `--lean --verify=all HEAD^..HEAD` を実行しました。

```sh
laws="$laws,pure:[]/1,truthy:[]/1,pure:const:Etc,pure:getpwnam/1,truthy:getpwnam/1,pure:getgrnam/1,truthy:getgrnam/1"
```

`Etc.getpwnam(user)`、`Etc.getgrnam(group)`、`options[:content_length_proc]` の読み直しが 1 件ずつ減り、元の Unsafe 347 件中 **269 件**が通りました。18 ファイルの出力の Git tree は `93dc09469ded9bd361b9667e4f47f3a1abd8b5f2` でした。重複で消えた 2 件と新規 1 件を含め、再集計時に残った指摘は 77 件です。前提付きの 13 ファイルで変更された 101 本の ISeq に 152 区間がありました。

`options[:progress_proc]` も見た目は似ていますが、ブロックから外側のローカル変数を読む命令があり、この時点では保留しました。これらの数値は、[実際には崩れる場合のある条件](stdlib-observations.ja.md#引数と添字の読み直しで実行回数が変わる)を使って検査器の適用範囲を測ったものです。

### ブロックから外側の変数を読む場合

```ruby
def probe(tables, key)
  table = nil
  twice do |round|
    table = pick(tables, round)
    inside { table[key] && table[key].perform }
  end
end
```

`pure:[]/1,non-false:[]/1` の下で、内側を `table[key]&.perform` にする変更を検証できます。`table` の値は `twice` の呼び出し中にも変わります。必要なのは、同じ実行で読み直す区間だけ、外側の環境が保たれることです。

[読み取りの照合](../tool/flow_check/SiteReads.lean)では `getlocal_WC_1` と `getlocal` から参照する環境の深さとスロットを読みます。同じ名前でも位置が異なれば保留します。[`Model.captured`](../tool/flow_check/BodyReadVM.lean) は、現在の状態から環境を引く実装の下で、読み出した値以外の状態と作用が保存されることを示します。外側の値を直接検査する `x && x.run` の `x` に、現在のローカル変数用の `non-false:local:x` は使いません。

[計測用 MRI の試験](../tool/flow_check/mri/lexical_reads.rb)では、一段から三段のブロック、受け手と添字の参照先が異なる場合、各回で異なる値、例外、1 回目と 2 回目の分岐での割り込みを含む 288 回を確認しました。`false` を返す反例では `false` が返る場合と `NoMethodError` になる場合に分かれました。

上の標準ライブラリの測定を同じ前提で再実行すると、`open-uri.rb` の `options[:progress_proc]` も通りました。`--commit=all` と `--verify=all` は 18 ファイルで成功し、Git tree は `980d28c0e675e856b32fe71e32d5b6fd7f5804ae` です。元の 347 件中 **270 件**を採用しました。残る 75 件に新規 1 件を加えて 76 件です。前提付きの 13 ファイルでは変更された 102 本の ISeq に 153 区間があり、変更のない親を含めて 1,579 本の 1,702 組の入口を検査しました。105 本に個別の条件が残ります。
