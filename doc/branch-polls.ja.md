# 短絡評価で通らない経路を除く

`item.to_s || fallback` が `item.to_s` に変わる場合、`to_s` が文字列を返せば `fallback` は呼ばれません。一方、MRI は `fallback` を飛ばすときに割り込みを確認します。修正するとその機会が一つ減ります。

```sh
queneau --diff --assume=truthy:to_s,unobserved-branch-polls
```

- `truthy:to_s` は、この形で呼んだ `to_s` が正常に戻ったとき、値が `nil` でも `false` でもないという前提です。`non-nil:to_s` だけでは `false` が残ります。`string-conversion` でもこの条件を満たせます。
- `unobserved-branch-polls` は、検査で特定した分岐の割り込み確認が例外を起こさず、状態も変えず、回数自体も観測されないという前提です。

片方だけでは保留します。どちらも既定では使いません。指定した名前のメソッドを上書きしている場合は、戻り値が前提から外れることがあります。`false` を返す例では修正前だけが `fallback` を呼びました。

## どの分岐を比較から外すのか

```ruby
head? || item.to_s || fallback
head? || item.to_s
```

`head?` の値による分岐は両方に残ります。`item.to_s` まで来たとき、呼び出しと副作用は両方とも一度分です。呼び出しが例外で終われば同じハンドラに進みます。正常に戻った場合は、値を残す式なら `dup` の後の `branchif`、値を捨てる文なら直接の `branchif` で飛びます。このジャンプでの確認だけを比較から外します。

[分岐の検査](../tool/flow_check/BranchPlans.lean)は、前後で対応する命令、到達先、例外処理表、引数を省略したときの入口を確認します。別の経路やハンドラの再開先が、飛ばした区間の内側に入ると保留します。`fallback` に含まれる任意の命令を書き換えてよいという規則はありません。[変更区間内の証明](../tool/flow_check/BranchReturn.lean)で、そこを実行せず対応する次の命令に移ることが必要です。

[`Elision.Matched.onlyPoll`](../tool/flow_check/BranchSimulation.lean) は、指定した位置で記録から外れ得るものが割り込み確認だけであることを示します。実際に届いた割り込みや、別の位置の確認は残ります。[`Elision.file`](../tool/flow_check/BranchEntry.lean) は、前後それぞれの入口から到達する位置にこの条件を置き、モデル内で観測する実行が一致することを示します。同じファイルに[前方ジャンプ](forward-jumps.ja.md)もある場合は、追加のジャンプについて別の前提が必要です。宣言した戻り値や割り込みの条件が実行環境で成り立つかは証明に含まれません。

## 割り込みの位置が変わる例

[計測用のコード](../tool/flow_check/mri/branch_polls.rb)から、例外処理の一部を抜き出しました。

```ruby
def probe(item = self)
  before? || fallback
  value = item.to_s || fallback
  after? || fallback
  value
rescue Interrupt
  :interrupt
ensure
  record(:ensure)
end
```

`before?` と `after?` は呼び出しを記録して `true` を返します。`to_s` は呼ばれた回数を記録し、ここでは文字列を返します。前後とも **2 回目** の分岐で `Interrupt` を発生させました。

| 版 | 割り込みが届いた場所 | 記録した順序 | 戻り値 |
| --- | --- | --- | --- |
| 修正前 | `item.to_s` の直後 | `before, 1, ensure` | `:interrupt` |
| 修正後 | `after?` の直後 | `before, 1, after, ensure` | `:interrupt` |

修正後にだけ `after?` が実行されました。両方に残る `after?` の直後で割り込ませると、修正前は 3 回目、修正後は 2 回目になり、記録も一致しました。

MRI 4.1.0preview2 で **2,160 回**（5 種類の式、修正前後、引数の省略と明示、9 入力、注入なしと 1〜5 回目、命令の特殊化の有無）実行しました。`to_s` が例外や割り込みを起こす例、`retry`、一つのメソッドに 2 区間ある例も含みます。前提が成立する入力について、残る確認地点を順に対応させ、戻り値、副作用、例外処理を照合しました。5 ファイルを実際に `--commit=all` で直して `--verify=all` に通し、どちらの前提を外しても検証が失敗することも確認しました。

## 真偽の両方があり得る場合

`x ? x : fallback` を `x || fallback` に変えると、`x` が `nil` でも `false` でも `fallback` に進みます。`x` が真なら、元の式は `x` をもう一度読み、修正後は最初の値を使います。ここでは `x` が必ず真であるという前提は要りません。

| 対象 | 追加する前提 |
| --- | --- |
| メソッド引数など、そのフレームのローカル変数 `x` | `unobserved-branch-polls` |
| `b ? b : c` の `b` が暗黙の受け手へのメソッド呼び出し | `unobserved-branch-polls,unobserved-repeat:b` |
| `@item ? @item : fallback` | `unobserved-branch-polls,pure:@item` |
| `b[:x] ? b[:x] : b[:y]` の `b` もメソッド呼び出し | `unobserved-branch-polls,pure:b,pure:[]/1` |

`unobserved-repeat:b` は、最初の呼び出しが真の値を返したとき、その後の状態で直ちに呼び直すと同じ値を返し、追加の作用が観測されないという前提です。最初の呼び出しで状態が変わっても構いません。`pure:b` では正常終了する最初の呼び出しにも無作用を仮定します。どちらも再評価で何が起こるかについての条件です。`truthy:b` は再評価の条件を満たしません。[2 回目だけ別の値を返す例](safe-autocorrection.ja.md#同じメソッドを再度呼び出す場合)もあります。

### 割り込みが届く経路を対応させる

```ruby
value = item ? item : fallback
value = item || fallback
```

値を代入してさらに処理が続くとき、MRI は真の側で合流先へ飛びます。例として `item` が `0` のとき、割り込み確認の直前に MRI から記録したスタックの先頭は次のとおりでした。

| 版 | 命令 | 確認時の生の値 | 分岐が消費する値を取り除いた後 |
| --- | --- | --- | --- |
| 修正前 | `jump` | `0` | `0` |
| 修正後 | `branchif` | `0, 0` | `0` |

[`togetherPoll`](../tool/flow_check/BranchFork.lean) は、分岐が消費する値を取り除いた状態で割り込み処理を呼ぶモデルで、両方が同じ状態を渡すことを示します。ここでは割り込み処理が状態を変えても、例外を返してもよく、例外を捕まえる行も対応する必要があります。これらの位置は `paired_polls` に記録します。`unobserved-forward-jumps` は使いません。**生のスタックに残るコピーの違いを観測する仕組みまでは扱いません。** この 2 地点の生の記録を比較から除いても、実際に起きた割り込みが無視されることはありません。

`item` が `false` または `nil` のときは、修正前の `branchunless` でだけ割り込みを確認します。さらにメソッドの末尾では、元の式が合流せずそのまま `leave` に進む場合があります。そのときは真の側でも修正後の `branchif` が一つ増えます。片側にしかない地点は `quiet_at_entry` に記録し、割り込みが届かず状態も変わらないことを仮定します。

[値の再利用](../tool/flow_check/BodyRepeat.lean)と[分岐の証明](../tool/flow_check/BranchChoice.lean)を、同じ本体の別の条件式や数値比較と合成できます。最初の評価で例外が出たら、両方とも同じハンドラへ移ります。正常に返ったときは、実際の値に応じて進む先とそこに渡すスタックを検査します。`retry` 後にも改めて同じ条件が必要です。

[計測用の MRI](../tool/flow_check/mri/branch_choices.rb)で、6 形式、12 入力、引数の省略と明示、変更前後、注入なしと 1〜5 回目の割り込み、特殊化の有無の計 **3,456 回**について、分岐の種類、スタック、処理の順序、実行結果を予想と照合しました。代入する形で `0` を返した場合、対応する 2 地点に割り込みを入れると、ともに `before, miss, ensure, caller` の順で `:interrupt` を返しました。`false` を返した場合、2 回目の割り込みを入れると、修正後だけ `fallback` と `after` を実行しました。再評価時に限って別の値を返す場合や、例外を起こす場合も含みます。`@item` を読み、`@chosen` に書き、`ensure` でさらに `@saved` を更新する形も含め、全 6 ファイルを `--commit=all` と `--verify=all` で確認しました。

## 条件式から真偽値を取り出す場合

`ready? ? true : false` は必ず `true` か `false` を返します。`ready?` という綴りから戻り値の型は決まりません。`nil` が返ると元の式の値は `false`、修正後の値は `nil` です。

```sh
queneau --diff --assume='boolean:ready?,unobserved-branch-polls'
```

`boolean:ready?` は、引数もブロックもない `ready?` が正常に返るときの値が `true` か `false` に限られるという前提です。呼び出しの副作用は両方に残ります。途中で例外になった場合は戻り値の条件を使わず、例外が届く先を比較します。`boolean:match?/1` は位置引数が 1 個、`boolean:find?/0/block` は位置引数がなくブロックを付けた呼び出しに適用します。受け手のクラスは限定しません。

| 元の式 | 修正案 | 値に関する条件 |
| --- | --- | --- |
| `ready? ? true : false` | `ready?` | `boolean:ready?`。`truthy:ready?` では `0` が返る可能性が残る |
| `ready? ? true : other` | `ready? \|\| other` | `boolean:ready?` で十分。`nil` ならどちらも `other` に進む。`0` なら元は `true`、修正後は `0` |
| `ready? ? false : true` | `!ready?` | `boolean-negation`。`ready?` は任意の値を返せる。`!` の再定義で `:called` を返す例では元の `false` と変わった |
| `x.nil? ? true : false` | `x.nil?` | `nil-comparison` から真偽値だと分かる。戻り値だけを約束する `boolean:nil?` でもよい |

`-a` で `zero?` が `:yes` を返すときの[実行例](safe-autocorrection.ja.md#条件式の戻り値)があります。`boolean:zero?` はこの例では成り立ちません。仮定は実行時の契約で、Queneau はそのメソッドの全実装を検査しません。

[Lean の検査](../tool/flow_check/DecisionSite.lean)は、条件の評価、分岐する向き、両側のリテラルの値、合流先、例外処理表を調べます。値を判定する `branchunless` が消える場合は `unobserved-branch-polls` が必要です。`value = ready? ? true : false` のように、真の側から合流先への `jump` も消える場合は `unobserved-forward-jumps` も必要です。メソッド末尾で両側がそのまま `leave` に進む場合は後者を要求しません。

[計測用の MRI での確認](../tool/flow_check/mri/boolean_results.rb)は 5 形式、10 入力、引数の省略と明示、変更前後、注入なしと 1〜5 回目の割り込み、特殊化の有無の計 **2,400 回**です。呼び出しが例外を起こす場合、`retry`、2 箇所の変更、戻り値の前提が成立しない場合も含め、結果と処理順序、確認時のスタックを予想と照合しました。真の値を代入する例で 2 回目の確認に割り込ませると、どちらも `:interrupt` を返しましたが、修正前は `before, miss, ensure, caller`、修正後は `before, miss, after, ensure, caller` の順でした。5 ファイルを一つのコミットにして `--verify=all` で確認し、必要な 4 個の前提を一つずつ外すと保留になることも確かめました。

## 複数の条件を短絡評価する場合

`foo? && bar && baz? ? true : false` を `foo? && bar && baz?` に変えると、`bar` まで来た時の結果は次のようになります。

| `bar` の戻り値 | 修正前 | 修正後 |
| --- | --- | --- |
| `nil` | `false` | `nil` |
| `false` | `false` | `false` |
| `true`、`0` など真の値 | `baz?` を呼んで真偽値にする | `baz?` を呼んでその値を返す |

`bar` には `non-nil:bar` で足ります。`baz?` には `boolean:baz?` を使います。最後に `0` が返ると、修正前の `true` と異なるためです。`foo?` はこの例では `non-nil:foo?` でも `boolean:foo?` でも確認できます。

一方、`foo? && bar? ? false : true` を `!(foo? && bar?)` に変えるときは、`!` が Ruby 標準の否定であればどちらも真偽値を返します。この場合に使う `boolean-negation` は `foo?` や `bar?` の戻り値を制限しません。

[探索処理](../tool/flow_check/DecisionSearch.lean)は、普通の呼び出しと次の呼び出しの間にある命令をたどり、同じ値が残る候補を探します。[Lean の検査](../tool/flow_check/DecisionSite.lean)は、`nil`、`false`、`true`、それ以外の真の値のうち前提が許す全ての行を要求します。最後の行では最初に受け取った値をそのまま保持します。たとえば `0` と `true` を同一視しません。各行の命令と飛び先を実際の ISeq に照らし、続きの対応先とそこに渡すスタックを確認します。途中の呼び出しが例外になれば、戻り値の前提を使わずに例外処理へ進みます。

この検査で取り出した条件分岐には、修正の両側で `unobserved-branch-polls` が必要です。途中で合流するため取り出した分岐には、両側に残るものもあります。実行された割り込み確認が状態を変えず、割り込みを届けず、回数を観測しないと仮定します。代入先に向かう前方ジャンプを取り除くときは `unobserved-forward-jumps` も必要です。比較の対象に残したほかの分岐や呼び出しでは例外や割り込みが発生しても構いません。

[計測用の MRI](../tool/flow_check/mri/boolean_paths.rb)で 8 形式、82 入力、引数の省略と明示、変更前後、注入なしと 1〜6 回目の割り込み、特殊化の有無の計 **36,736 回**を照合しました。入力には 4 種類の値の 64 通りの組み合わせ、途中の例外、`retry` を含めました。上の表で `bar` が `nil` の場合には、実際に両側で `baz?` を呼ばず、修正前は `false`、修正後は `nil` を返しました。`foo? && bar?` の両方が `true` で代入する例では、3 回目の確認に割り込ませると修正前は `:interrupt`、修正後は確認が 2 回で終わり `true` でした。

8 ファイルの修正を `--commit=all` にまとめて `--verify=all` で確認し、使用した 7 個の前提を一つずつ除くといずれも保留になりました。

### `&.` で呼び出しを飛ばす場合

`target&.ready?(argument) ? true : fallback` と `target&.ready?(argument) || fallback` を、`--assume=unobserved-branch-polls,boolean:ready?/1` で比較できます。

| `target` の結果 | 両側で起こること |
| --- | --- |
| `nil` | `argument` と `ready?` を飛ばし、`fallback` を評価する |
| `false` | `argument` を評価し、`false` に対して `ready?` を呼ぶ。メソッドがなければ例外になる |
| `true` またはその他のオブジェクト | `argument` を評価し、その値を引数に `ready?` を呼ぶ |

`boolean:ready?/1` は、呼び出しが正常に戻ったときの値を `true` または `false` に限定します。`nil` が呼び出しを飛ばしてそのまま残る経路にこの前提は使いません。`ready?` が `0` を返した実験では、元の式の値は `true`、修正後は `0` でした。

[Lean のモデル](../tool/flow_check/DecisionModel.lean)では、`branchnil` が選ぶ経路を `branchunless` から区別します。[実行経路の検査](../tool/flow_check/DecisionWalk.lean)では、その経路の入力で実際に飛ぶ分岐だけを、割り込みに関する前提の候補にします。`&.` の判定は両側に残りますが、`nil` ならそこでの割り込み確認も前提に含まれます。代入の右辺では `ready?` が `true` を返したとき、元の `jump` と修正後の `branchif` の割り込みを対応付けられます。`nil` でこの `branchif` を通過する経路は、そこでの割り込みを制限しません。

[計測用の MRI](../tool/flow_check/mri/nil_choices.rb)で、代入、二段の `&.`、メソッド末尾の 3 形式を調べました。11 入力、変更前後、省略可能な引数の有無、特殊化の有無、注入なしと 1〜5 回目の割り込みを合わせて **1,584 回**です。引数の評価と呼び出しでの例外、`retry`、`ensure`、前提に反する値も含めて、経路ごとに結果と副作用を照合しました。

### nil への呼び出しが増える場合

`if x&.respond_to?(:work)` と `if x.respond_to?(:work)` の違いは、`x` が `nil` のときに現れます。次の例で `x` はローカル変数です。

```sh
queneau --diff --assume='nil-result:respond_to?/sym/work:false,unobserved-branch-polls'
```

- `nil-result:respond_to?/sym/work:false` では、`nil.respond_to?(:work)` が正常に `false` を返し、例外、割り込み、記録に残る呼び出し、状態の変化がないと仮定します。引数なしの呼び出しは `nil-result:名前:戻り値` で表せます。指定できる戻り値は `nil`、`false`、`true` です。
- `unobserved-branch-polls` は、この例では `nil` の経路で消える `branchnil` の割り込み確認に使います。続く `branchunless` では、両側で条件をスタックから取り除いた後の状態と飛び先を対応付けます。割り込みの結果は成功でも例外でもかまいません。

[検査する命令と前提](../tool/flow_check/DecisionNil.lean)には、引数の有無、シンボルの名前、メソッド名が含まれます。`x` が `false`、`true`、そのほかの値なら両側で同じ呼び出しを通り、返り値にも副作用にもこの仮定を置きません。値をそのまま返す場合、`nil` と `false` の差が残るので保留します。

[計測用の MRI](../tool/flow_check/mri/nil_dispatch.rb)で、代入後の判定、条件内の代入、`unless` の 3 形式を確認しました。12 入力、変更前後、引数の省略と明示、特殊化の有無、注入なしと 1〜5 回目の割り込みで **1,728 回**です。`retry` や `ensure` に進んだ場合も、呼び出し、割り込み位置、戻り値を各版について照合しました。[前提が成り立たない例](semantics.ja.md#値を真偽に限ってよいのはどこか)もあります。

### 条件の数と括弧の位置を変えた検査

[条件式の生成ツール](../tool/flow_check/experiments/conditional_trees.rb)は、異なるメソッド呼び出しを 2〜6 個順番に並べ、すべての括弧の付け方と `&&`、`||` の組み合わせを作ります。RuboCop の修正件数とは別のテストです。`expr ? true : false` と `expr`、`expr ? false : true` と `!(expr)` をメソッドの末尾、代入の右辺、呼び出しの引数に置きました。

戻り値の条件は、ISeq を見ずに式の構造から選びました。左辺の値が `&&` の結果として残るのは偽のとき、`||` の結果として残るのは真のときだけです。たとえば `(x && y) || z` で `x` が偽なら `z` に進み、真なら `y` に進みます。どちらでも `x` 自体の値は最終結果にならないため、`x` の戻り値には仮定を置きません。真の側だけで値が残るときの `boolean` は十分条件で、`nil` を許してもよい場合があります。

1,618 通りの式に `nil`、`false`、`true`、`0` を与える計 5,745,184 通りを Ruby で調べました。肯定形に使った戻り値の条件を満たす 769,792 通りは、すべて真偽値を返しました。選んだ宣言を 1 個ずつ外した 6,764 箇所のそれぞれに、その宣言だけを満たさず結果が変わる入力がありました。否定形では `!` が標準の否定と仮定します。

| MRI でコンパイルして Lean で比較した組 | 採用 | 保留 |
| --- | ---: | ---: |
| 元の順序で、式ごとに選んだ前提を指定 | 9,708 | 0 |
| 最初の演算子の `&&` と `\|\|` を入れ替える | 0 | 9,708 |
| 先頭の二つのメソッドを入れ替える | 0 | 9,708 |
| 最初のメソッドに引数を追加 | 0 | 9,708 |
| 必要と予想した前提を 1 個ずつ外す（割り込みと否定も含む） | 0 | 41,326 |

この件数は 6 個までの生成例に対する測定です。Lean の[経路の証明](../tool/flow_check/DecisionWalk.lean)には、式に使う呼び出しを 6 個までとする制限はありません。探索で証明を見つけられなければ保留します。

## 同じ末尾をまとめる場合

```ruby
if source
  finish
else
  prepare
  finish
end
```

```ruby
unless source
  prepare
end
finish
```

メソッドの末尾にある場合、修正前は条件を満たさない側で `branchunless`、修正後は満たす側で `branchif` が飛びます。`source` が何を返しても、`prepare` を呼ぶかどうか、`finish` に進むかどうかが一致する必要があります。`prepare` が例外で止まる場合も同様です。[分岐の向きが違う場合の探索](../tool/flow_check/DecisionSearch.lean)では、`nil` と `false` と `true`、その他の真と扱われる値のすべてで、残る命令とスタックを照合します。`source` が真偽値を返すという前提は必要ありません。

割り込みの機会には差があります。例えば `source` が `true` なら、修正後だけ `finish` を呼ぶ直前に割り込みを確認します。`unobserved-branch-polls` は、その差を観測せず、この確認で割り込みが届かず状態も変わらないという前提です。

### 標準ライブラリの `pp.rb`

2026 年 12 月 27 日に [270 件の試行](repeated-reads.ja.md#ブロックから外側の変数を読む場合)の前提に `unobserved-branch-polls` だけを加え、同じ `rubocop -a` 後の 35 ファイルに `--lean --commit=all` を実行しました。`lib/pp.rb` の `MatchData#pretty_print` にあるブロックで、1 周目に `Style/IdenticalConditionalBranches` が二つの `q.pp self[i]` をまとめ、2 周目に `Lint/EmptyConditionalBody` が空の分岐を整理しました。前回と差のあるファイルはこの 1 本です。最終差分では、同じブロックの数値比較と分岐の向きを一緒に検査しました。

5 周で収束し、18 ファイルをまとめた 1 コミットの `--verify=all HEAD^..HEAD` にも成功しました。元の Unsafe 347 件のうち **272 件**が採用され、2 件は他の修正に伴い消えました。元の保留 73 件と新たに現れた 1 件が残りました。Git tree は `ec60653ec45a51e2756029c788407486bd7743bb` でした。前提付きの 13 ファイルでは、変更された 102 本の ISeq で 156 区間を記録し、変更のない親を含む 1,579 本の 1,702 組の入口を検査しました。156 区間には分岐の対応表 1 件と両側の割り込み確認 2 件を含みます。測定用の仮定には[成り立たない具体例](stdlib-observations.ja.md#引数と添字の読み直しで実行回数が変わる)もあります。

### 標準ライブラリの `timeout.rb` と `time.rb`

同じ入力と前提に `nil-result:respond_to?/sym/timeout_after:false` と `nil-result:respond_to?/sym/getlocal:false` を加えました。`Lint/RedundantSafeNavigation` による修正は、1 周目の `timeout.rb` と 2 周目の `time.rb` に 1 件ずつです。`time.rb` では 1 周目の `Style/SafeNavigation` で初めて `&.` が現れたので、元の候補に数えた増分は `timeout.rb` の **1 件**です。

```ruby
if now and now.respond_to?(:getlocal)  # 元の条件
if now&.respond_to?(:getlocal)         # 1 周目
if now.respond_to?(:getlocal)          # 2 周目
```

この測定では `truthy:local:now` を引き継ぎました。元と最終版を比較すると、最初の判定が必ず次に進むので、`now` の読み直しを 1 回省けます。`--verify=all` は中間版の通過に依存せず、この理由で両端を検査しました。`now` が `nil` になる入力は、この前提の外にあります。

元の 347 件から **273 件**を採用し、関連する変更で 2 件が消え、72 件が残りました。5 周で収束し、`--commit=all` と `--verify=all HEAD^..HEAD` が 18 ファイルで成功しました。Git tree は `1e8833605f58fcb756fa65ff76d08539c6301fd0` です。前提付きの 13 ファイルで変更した ISeq は 102 本、記録した区間は 158 件でした。元の測定と同じく[成り立たない前提](stdlib-observations.ja.md#引数と添字の読み直しで実行回数が変わる)も含む参考値です。

### 条件を省いた呼び出しを元の版と比べる

`now` に `nil` が入る場合まで含めるため、上の試行の `truthy:` をすべて `non-false:` に置き換えました。`non-false:local:now` なら、`now` は `false` 以外の値を取れます。`nil` のとき、元の式では短絡し、最終版では `nil.respond_to?(:getlocal)` を呼びます。この呼び出しが作用を起こさず `false` を返せば、どちらも条件が成立しません。両方の `branchunless` は値を取り除いた後に同じ状態で割り込みを確認します。この位置での例外も比較します。`if` の外に値を返す場合は `nil` と `false` の差が残るので、この理由では採用できません。

`now` が真なら、[読み直しの証明](../tool/flow_check/DecisionReplay.lean)で最初の判定直後の状態から同じ値を復元し、[残る呼び出しの入口](../tool/flow_check/DecisionLanding.lean)を対応づけます。メソッドを読み直す場合、最初の呼び出しで起きた作用は残ります。`unobserved-repeat:` には、真の値が得られたときの 2 回目が無作用で同じ値を返すという条件があります。

[計測用の MRI](../tool/flow_check/mri/guarded_dispatch.rb)で、読み直すものが変数かメソッドか、行き先が中間版か最終版かを組み合わせました。4 形式、15 入力、変更前後、引数の省略と明示、特殊化の有無、注入なしと 1〜5 回目の割り込みで **2,880 回**です。比較したのは各版の予測と実際の記録です。2 回目だけ `nil` を返す、または例外を送出する入力では前提が崩れ、呼び出し先や例外が変わりました。

同じ試行で `lib/optparse.rb` の `make_switch` に 1 件増えました。初期化では 9 個の値を `opt_reverse` で並べ直し、`not_style` に `nil` を入れます。ブロックを実行した後では値が変わって構いません。[代入元の検査](repeated-reads.ja.md#多重代入から値を追う)は、呼び出しや割り込みから正常に戻るたびに `false` 以外という性質が保たれることを前提にします。任意のブロックについてこの前提が成り立つことは証明していません。

元の 347 件のうち **274 件**を採用し、重複で 2 件が消え、71 件が残りました。5 周で収束し、Git tree は `ba7bb3f11beee0f323907efa843f10892817456a` でした。18 ファイルで `--commit=all` と `--verify=all HEAD^..HEAD` が通りました。`--commit=cop` でも同じ Git tree になり、20 コミットを `--verify=cop` で 1 件ずつ検査し、同じ範囲の `--verify=all` でも両端が通りました。前提付きの 13 ファイルでは 103 本の ISeq に 184 区間を記録しました。変更のない親も含めて 1,579 本、入口は 1,702 組です。この試行にも[実際の入力で崩れる前提](stdlib-observations.ja.md#引数と添字の読み直しで実行回数が変わる)が含まれます。

## RuboCop 1.93.0 の spec での測定

[本体の修正案](spec-entries.ja.md)のうち `Lint/UselessOr` には `-A` で 70 組、`-a` で 0 組ありました。14 種類のメソッドが各 5 組です。

| 追加した前提 | `-A` で採用 |
| --- | ---: |
| 14 種類の `truthy` のみ | 0 / 70 |
| `string-conversion` と `unobserved-branch-polls` | 5 / 70 |
| [14 種類の `truthy` と `unobserved-branch-polls`](../tool/cop_audit/branch-assumptions.txt) | 70 / 70 |

`Style/RedundantCondition` は `-a` と `-A` に同じ 66 組がありました。`unobserved-branch-polls` だけで採用したのは 0 組、そこに `unobserved-repeat:b` を加えると 18 組です。代わりに 10 個の `pure` 宣言を加えると **33 組**になりました。33 組のうち 29 組は `pure` を `unobserved-repeat` に変えても再現できました。変更したことで呼び出しの順序が変わる式や、真の側に `true` を返す式は、この読み直しの証明には入りません。

`nil-comparison`、`boolean:zero?`、`boolean:empty?`、`boolean:foo?/1` も指定すると `Style/RedundantCondition` は **46 / 66 組**になりました。内訳はそれぞれ 3、6、1、3 組の増分です。`zero?` と `foo?` はそれぞれ 1 組ずつ、`&.` で呼び出しを飛ばす経路が含まれます。

[キャッシュの復元](forward-jumps.ja.md#インスタンス変数に代入する場合)で 3 組、[命令を対応付ける探索](../tool/flow_check/JumpGraph.lean)で 2 組増えました。例えば `x = if b then b else return 1 end` と `x = b || (return 1)` では、どちらの命令列にも `return` を実行する `leave` の直後に `putnil` が残ります。通常の実行ではそこに進みません。条件付きループでも入口から飛び越す `putnil; pop; jump` が残る場合があります。探索で残った命令を両側の順番どおりに対応付け、命令の内容、行き先、例外処理をほかの命令と同様に確認します。一方にだけ命令が残ればこの対応付けはできません。

`Style/IfWithBooleanLiteralBranches` の `-A` の 62 組では、`unobserved-branch-polls` に `boolean-negation` を加えると 28 組、[比較演算子などの `boolean` 宣言](../tool/cop_audit/boolean-assumptions.txt)も加えると 58 組、さらに `non-nil:bar` を加えると **62 組**を確認できました。`&&` または `||` を含む 10 組が含まれます。`-a` では候補がありませんでした。

`unobserved-branch-polls` と `boolean-negation` を使うと、`Style/NestedModifier` は 19 組中 5 組から 15 組、`Style/SoleNestedConditional` は 65 組中 32 組から 56 組になりました。両モードに同じ組がありました。後者では `unobserved-forward-jumps` でさらに 1 組通りました。`unless` を含む場合には [`!` の定義で結果が変わる例](safe-autocorrection.ja.md#入れ子の条件式)があります。

[本体の spec 全体での増分](spec-entries.ja.md#複数の条件と合流先を対応付けた測定)と同様に、これらは候補の種類を調べるために仮定を置いた測定です。標準ライブラリの 347 件とは母集団が異なります。

[spec の抽出](spec-entries.ja.md)で作ったディレクトリを `out`、[計測用にビルドした MRI](forward-jumps.ja.md) のディレクトリを `MRI` とした再現用のコマンドです。

```bash
ruby tool/flow_check/mri/branch_polls.rb "$MRI/miniruby"
ruby tool/flow_check/mri/branch_choices.rb "$MRI/miniruby"
ruby tool/flow_check/mri/boolean_results.rb "$MRI/miniruby"
ruby tool/flow_check/mri/nil_choices.rb "$MRI/miniruby"
ruby tool/flow_check/mri/nil_dispatch.rb "$MRI/miniruby"
ruby tool/flow_check/mri/guarded_dispatch.rb "$MRI/miniruby"
ruby tool/flow_check/mri/boolean_paths.rb "$MRI/miniruby"
root=$PWD
out=$(cd "$out" && pwd)
tools="$root/tool/cop_audit"
(cd tool/flow_check && lake build flow-check)
bundle exec ruby tool/flow_check/experiments/conditional_trees.rb 6
mkdir -p "$out/branch"
(
  cd "$out/branch" || exit 1
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n' > .rubocop.yml
  rows=("$out"/{parser,index-parser}_{prism,whitequark}.jsonl)
  jq -c 'select(.cop == "Lint/UselessOr")' "${rows[@]}" > or.jsonl
  branch=$(paste -sd, "$tools/branch-assumptions.txt")
  for flags in "${branch%,*}" string-conversion,unobserved-branch-polls "$branch"; do
    BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
      "$flags" example.rb or.jsonl | jq .summary
  done
  jq -c 'select(.cop == "Style/RedundantCondition")' "${rows[@]}" > choose.jsonl
  extra='pure:b,pure:a,pure:x,pure:@b,pure:updated_during,pure:test,pure:do_something,pure:b/1'
  poll=unobserved-branch-polls
  repeat='unobserved-repeat:b,unobserved-repeat:a,unobserved-repeat:x,unobserved-repeat:foo'
  repeat="$repeat,unobserved-repeat:updated_during,unobserved-repeat:test,unobserved-repeat:do_something"
  for flags in "$poll" "$poll,unobserved-repeat:b" "$poll,$extra,pure:foo,pure:[]/1" "$poll,$repeat"; do
    BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
      "$flags" example.rb choose.jsonl | jq .summary
  done
  jq -c 'select(.cop == "Style/IfWithBooleanLiteralBranches")' "${rows[@]}" > boolean.jsonl
  for cop in NestedModifier SoleNestedConditional; do
    jq -c --arg name "Style/$cop" 'select(.cop == $name)' "${rows[@]}" > nested.jsonl
    BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
      "$poll,boolean-negation" example.rb nested.jsonl | jq .summary
  done
  bits=$(paste -sd, "$tools/boolean-assumptions.txt")
  for flags in "$poll,boolean-negation" "$poll,boolean-negation,$bits" "$poll,boolean-negation,$bits,non-nil:bar"; do
    BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
      "$flags" example.rb boolean.jsonl | jq .summary
  done
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
    "$poll,$extra,pure:foo,pure:[]/1,nil-comparison,$bits" example.rb choose.jsonl | jq .summary
  base="$(paste -sd, "$tools/spec-assumptions.txt"),pure:baz,non-false:baz,non-nil:one/0/block"
  base="$base,pure:[]/1,truthy:[]/1,array-index,pure:arr,literal-interpolation,unobserved-forward-jumps"
  base="$base,$(paste -sd, "$tools/result-assumptions.txt"),$(paste -sd, "$tools/navigation-assumptions.txt")"
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
    "$base,$branch" example.rb "${rows[@]}" | jq .summary
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
    "$base,$branch,$extra" example.rb "${rows[@]}" | jq .summary
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
    "$base,$branch,$extra,$bits" example.rb "${rows[@]}" | jq .summary
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
    "$base,$branch,$extra,$bits,closed-captures" example.rb "${rows[@]}" | jq .summary
)
```
