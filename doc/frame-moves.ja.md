# ローカル変数への代入と末尾の return

[配布時の 89 件とコミット後の再検証](delivery-results.ja.md) · [別の配布物での検証](#別の配布物での検証) · [別のメソッドの修正と一括で検証する](mixed-frames.ja.md)

```sh
queneau --lean --sources=iseq,flow,guards --explain --preview
```

`guards` では、呼び出しを含まない短い区間の実行結果を比べられる。たとえば次の二つは途中のスタックが違う。左から順に代入しても、2 番目に読む `y` の値が変わらなければ、最後には同じ値が同じ場所に残る。

```ruby
a, b = x, y
use(a, b)
```

```ruby
a = x
b = y
use(a, b)
```

## 読み出しと書き込みの順序

`x` を読み終えたところから始める。スタックの先頭を左に置き、その下の値は省略した。

| 修正前 | スタック | 修正後 | スタック |
| --- | --- | --- | --- |
| `y` を読む | `y, x` | `a` に書く | 空 |
| `swap` | `x, y` | `y` を読む | `y` |
| `a` に書く | `y` | | |
| `b` に書く | 空 | `b` に書く | 空 |

最初の 3 命令と 2 命令の出口で、スタック、全ローカル変数、`self`、外部状態、割り込み確認の履歴が一致する。後続の書き込みも共通の命令として検査する。[`Frames.commute`](../tool/flow_check/FrameMove.lean) は任意の入力について、スタックやスロットが足りないときの失敗も含めてこの一致を示す。読み出しの対象はローカル変数、`nil`、`self`、`0`、`1`、同じリテラル表の `putobject`。書き込む先は現在のフレームの `setlocal_WC_0` に限る。

次の違いは残る。

- `a = 1; a, b = 2, a` では `b` は 1。順に `a = 2; b = a` と書くと 2 になる。同じスロットを読み書きする順序は変えない。
- `a, b = x, read` で `read` が例外を送出すると、書き込みが済んでいるかどうかで `rescue` から見える `a` が変わる。書き込みを呼び出しの前に移さない。先頭の `x` が呼び出しでも、その命令と入力が両版で同じ場合は比較できる。
- 多重代入そのものの値を返す場合、配列を返すか最後に書いた値を返すかで違う。[`optparse.rb` の登録処理](stdlib-observations.ja.md)もこの形。式の後半を含むファイル全体で比較する。

## 到達できない末尾

`return x` の `return` を省くと、`leave; putnil; leave` が `leave` だけになる場合がある。最初の `leave` は残り、割り込みを確認する。途中の命令に分岐する経路がなく、引数の初期値の入口にも例外処理の境界や継続先にもなっていない場合だけ、後ろの 2 命令を飛ばせる。[`Terminal.check`](../tool/flow_check/BodyTerminal.lean) で、戻るときに保存した次の PC での例外処理も調べる。`throw` から `leave` に変わる場合には使えない。

## ファイル全体での保証

1. [`Frames.screen`](../tool/flow_check/FrameFile.lean) は両端の IBF を読み、リテラル表、全 ISeq の対応、呼び出し情報と個数、ローカル変数表、捕捉情報などを照合する。MRI が予約した末尾の空の呼び出しスロットも両側で同じ必要がある。
2. [`Frames.validate`](../tool/flow_check/FramePlan.lean) は候補の区間を元の命令に戻って検査する。先頭から末尾まで隙間や重なりがなく、全分岐先、引数の入口、順序を保った例外処理表の各行が対応する。`swap` がある側は最大スタックサイズが 1 大きくてもよい。`opt_new` は最適化された経路、通常の呼び出しへの経路、例外を区別する。変更した ISeq に `opt_case_dispatch` があれば保留する。
3. [`Frames.binary`](../tool/flow_check/FrameFile.lean) は検査成功から、各 ISeq の入口と対応する省略可能引数の入口について [`Agreement`](../tool/flow_check/FrameMachine.lean) を導く。途中の命令数は異なってよい。モデル上の最終結果、例外、無効な実行の有無、停止しない実行、割り込み確認と局所操作以外の命令への入力の任意の有限の先頭部分が一致する。呼び出しのたびに値や外部状態が変わってもよい。繰り返しの回数に上限はない。

共通の命令は両版で同じ入力に同じ作用を返すモデルで扱う。MRI の C 実装そのもの、メモリやスタックの枯渇、ソースや PC の観測、行トレースから値を変える処理を証明したものではない。`--compare=trace-events` または `--compare=node-ids` を指定すると ISeq の一致を要求する。`guards` を指定していない場合の判定は変わらない。

`--explain` では `proof.kind` は `internal`。`paths` に `local-write` または `unreachable-tail` と、元の命令位置および両版の命令の範囲が出る。`slot` は EP の -3 から数えた 0 始まりの番号。説明用の情報を採用の根拠として再利用しない。

## 工程 13a の実測

[工程 12 の初期候補](pristine-results.ja.md#工程-12b-配布時の初期候補)を同じ順序と内容で再検査した。MRI 4.1.0preview2、RuboCop 1.93.0、Lean 4.24.0。`--lean --sources=iseq,flow,guards` に宣言と型の許可を追加していない。初期候補の照合は既定との比較と説明を含めて 807.3 秒。他の検査と並行して実行した。

| 配布時の候補 | 指摘 | 工程 12 の採用 | 工程 13a の採用 | 増 | 減 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `correction_safe=true` | 2,828 | 2,069 | 2,157 | 88 | 0 |
| `correction_safe=false` | 349 | 119 | 119 | 0 | 0 |
| 合計 | 3,177 | 2,188 | 2,276 | 88 | 0 |

増えた 88 件は 88 組で、既定の比較も保留した。`Style/RedundantReturn` は `resolv.rb` 70、`ipaddr.rb` 9、`optparse.rb` 4、`delegate.rb`、`monitor.rb`、`prettyprint.rb`、`time.rb` が各 1。保留 11 件のうち `nop` を挟む形が 6、`throw` が変わる形が 4、`splatarray` が消える形が 1。もう 1 件は `pp.rb` 487 行の `Style/ParallelAssignment`。`$VERBOSE` の読み書きを残し、`putnil` とローカル変数への代入を入れ替えた。別に `tool/test-coverage.rb` 91 行の `a, b = base_dir, cur_dir` も採用した。これは 35 ファイルの集計外。

RuboCop 本体、Rails、RSpec の[公式 spec と `-a` 後の標準ライブラリ](proof-coverage.ja.md#工程-11-履歴と配布物での再検査)は、宣言なしでも従来の宣言を渡しても全入力で採否と根拠が一致した。各 145.9、52.8、35.9、399.6 秒。今回の規則で新たに IBF が読めた件数は 0。既に読めていた IBF から実行を比較できる範囲が増えた。

[固定した入力を再検査する手順](../tool/cop_audit/README.md)で反例と採用例を確認できる。[計測用 MRI](../tool/flow_check/mri/frame_moves.rb) では 8 通りの入力、修正前後、命令の特殊化の有無、割り込みなしと 7 通りの注入で計 256 回実行した。`new` の再定義、2 周目の例外、`retry` と `ensure` を含めて、記録した作用、戻り値、例外、分岐時のスタック、割り込み確認とハンドラの順番は両版で一致した。両側で同じ例外が発生したことも一致に含む。

## 工程 13b 外側のフレーム

`optparse.rb` 1767 行の `has_arg, val = eq, rest` は、ブロックの中から親のメソッドのローカル変数を参照する。ファイルを分割せず `Style/ParallelAssignment` が提案した 1 か所だけを直した。

| 操作 | 修正前の PC | 修正後の PC | 所属する ISeq とスロット |
| --- | ---: | ---: | --- |
| `eq` を読む | 190 | 190 | ブロック 156 の 1 |
| `rest` を読む | 192 | 194 | 親メソッド 59 の 0 |
| `swap` | 194 | なし | ブロックのスタック |
| `has_arg` に書く | 195 | 192 | ブロック 156 の 0 |
| `val` に書く | 197 | 196 | 親メソッド 59 の 1 |

同じスロット番号 0 でも `rest` と `has_arg` は別のフレームにある。[`Parent.valid`](../tool/flow_check/FrameParent.lean) は直上の親とローカル変数を所有するメソッドが同じこと、ブロックを作る `send` が親に一つあること、変数表を EP 側からたどった位置と捕捉情報を確認する。親に書く場合は書き込み可能な捕捉に限る。読み出し直後の代入先も特定し、両版で共通のアドレスを得られないと保留する。`--explain` の `parent`、`readSlot`、`nextWrite` がそれぞれの位置を示す。

MRI の [`getlocal` と `setlocal`](https://github.com/ruby/ruby/blob/30054fe83a/insns.def#L73-L99) は深さとオフセットで場所を決める。[`vm_env_write`](https://github.com/ruby/ruby/blob/30054fe83a/vm_insnhelper.c#L538-L579) の書き込みは GC を起こさない設計になっている。C の実装との対応は人が確認した範囲であり、Lean で C を検証したわけではない。

[`Frames.transfer`](../tool/flow_check/FrameMove.lean) は親の値を現在の外部状態から読む。ブロックのスロットと親のスロットに同じ番号を使っても、修正前後で次の書き込みに渡す値が親から読んだ値と一致する。親への書き込みは移動せず、同じ状態で同じ命令を実行する。その作用は共通の実行環境に委ねる。直上の親がブロックの場合、親の書き込み自体を動かす場合、多重代入の式の値を使う場合は、この規則では扱わない。

[計測用 MRI の試験](../tool/flow_check/mri/frame_moves.rb)は親の変数を読む 3 通りの入力とブロックの終了時点の割り込みも加え、合計 484 回。2 回目の呼び出しの途中で `Binding#local_variable_set` が親の値を `false` から `nil` に変えたときも、両版で 1 回目は `false`、2 回目は `nil` を使用した。2 回目だけの割り込みも確認した。[別の試験](safe-autocorrection.ja.md#メソッドを抜ける時点の例外)では、`rescue` の対象区間の違いで `Interrupt` が呼び出し元まで届く例があり、`nop` を挟む `return` の削除は保留している。

[`fileutils.rb` の 7 件](guard-laws.ja.md#同じ値を使う場合ともう一度呼ぶ場合)は `non-false:lstat!` が必要なまま。配布時の `stat!` を加えた 8 件で、宣言なし、`non-false:lstat!` だけ、`unobserved-repeat:lstat!` だけ、両方を比較した。採用はそれぞれ 0、7、0、7 件。`stat!` は 4 通りとも保留である。

[工程 13a](#工程-13a-の実測)と同じ 3,177 件を 724.3 秒で再検査し、`optparse.rb` の 1 件だけが保留から採用に変わった。採用数は 2,277 件で、`correction_safe=true` が 2,158 件、`false` が 119 件。工程 12 に比べて 89 件増、採用減と宣言の削減は 0。公式 spec と `-a` 後の 347 件は採否と根拠が全入力で同じだった。本体、Rails、RSpec、標準ライブラリの順に 162.4、36.0、24.1、313.5 秒。これらは他の測定と並行して実行した時間で、検査器の速度差を示す値ではない。

## 工程 15 分岐先に同じ命令が並ぶ場合

`resolv.rb` の `Resolv::DNS::Config#single?` では、次の 2 か所の修正を順に検査できた。ところが別のメソッドの `return` も一緒に削ると、3 回とも親子の比較に通るのに、最初と最後を直接比較すると保留になった。

```ruby
if @nameserver_port.length == 1
  return @nameserver_port[0]
else
  return nil
end
```

```ruby
return @nameserver_port[0] if @nameserver_port.length == 1
nil
```

ISeq 152 の PC 20 はどちらも `leave`。その直後の PC 21 には両版とも `putnil` がある。修正前はこの `putnil` に到達せず、条件が偽のときは PC 12 から 23 に飛ぶ。修正後は 12 から **21 に飛ぶ**。従って対応させるのは修正前の 23 と修正後の 21 である。

[対応表の候補を作る処理](../tool/flow_check/FramePlan.lean)が同じ命令を順番に並べると、21 同士を対応させてしまう。そこで `leave` の直後が分岐先や別の入口に当たるかを候補作成時にも調べ、入口のない側だけを削除候補にする。対応表の検査条件は変えていない。分岐先を `leave` に移したり、`nil` を別の値に変えたりする[対照例](../tool/flow_check/FrameTests.lean)は保留する。

[配布時からの 3 回の修正](../tool/cop_audit/pristine_frames.rb)をまとめて比較すると、正方向と逆方向で同じ 3 区間が対応した。計測用 MRI の試験には、条件が成立して値を返す場合と成立せず `nil` を返す場合を追加した。入力 13 通り、修正前後、命令の特殊化の有無、割り込みなしを含む 11 通りの組み合わせで 572 回実行し、各組で記録が一致した。指定した割り込み位置まで到達しない実行も含む。

## 別の配布物での検証

規則を選ぶのに使わなかった [30 個の gem](../tool/cop_audit/frame-gems.txt) の `lib` から 1,773 ファイルを集めた。RuboCop 1.93.0 本体の下表の 3 Cop に限定し、`NewCops: enable`、`TargetRubyVersion: 4.1` で検査した。Rails と RSpec の拡張も入力に含めた。これらの拡張の Cop を有効にした試験は[別の集計](extensions.ja.md)である。

[初期候補の測定](../tool/cop_audit/README.md#別の-gem-で代入と-return-を調べる)は配布時のファイルに指摘を一つだけ反映して比較した。`--lean --sources=iseq,flow,guards` に宣言や型の許可を追加していない。`csv-3.3.7/lib/csv.rb` はソースのエンコーディングが対象外。検査器で読めなかった IBF は 0 件。46 件はすべて `correction_safe=true` だった。

| Cop | 初期候補 | `a145a05` | `3880d0f` | 追加 | 保留 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Style/RedundantReturn | 18 | 4 | 17 | 13 | 1 |
| Style/ParallelAssignment | 9 | 0 | 1 | 1 | 8 |
| Style/GuardClause | 19 | 2 | 2 | 0 | 17 |
| 合計 | 46 | 6 | 20 | 14 | 26 |

最初に matrix、csv、RuboCop 本体、rubocop-rails、rubocop-rspec の 1,281 ファイル、次に残り 25 個の 492 ファイルを調べた。個別判定の所要時間はそれぞれ 31.0 秒から 25.2 秒、17.2 秒から 17.1 秒。採用減はなく、先に採用済みの 6 件の根拠は変わらなかった。

- `return` の削除は matrix 9 件、csv 1 件、getoptlong 3 件を新たに採用。resolv-replace の 1 件は[戻り時の例外](safe-autocorrection.ja.md#戻り時に例外が発生する場合)で差が出た。
- power_assert 3.1.0 の `lib/power_assert/parser.rb` 37 行で `verbose, $VERBOSE = $VERBOSE, nil` を分ける修正を採用。ローカル変数に保存する操作と `putnil` を入れ替え、グローバル変数への書き込み位置は保つ。`$VERBOSE` が `true`、`false`、`nil` のとき、`valid_syntax?` に `'1'` と `'if'` を渡した。結果は順に `true` と `false` で全 6 回とも `ensure` が元の値を復元した。
- 多重代入を分けると、右辺のメソッドから初期化途中のインスタンス変数を読める場合がある。[ast と benchmark の対照例](safe-autocorrection.ja.md#多重代入の右辺から代入先を読む)はどちらも保留。残りの保留すべてで実行差を確認したわけではない。

### コミットと再検査

同じ 30 個から 2 通りの履歴を独立に作った。初版の Git ツリーは `c490cd325784909475b44c0c40d3a578ec484ca5`。`-j2 --explain` を指定し、時間は作成と対応する検証を秒単位で示した。他の検査と並行した 1 回ずつの値である。

| 検査器 | 変更ファイル | `cop` のコミット数 | `cop` 作成／検証 | `all` 作成／検証 | 共通の最終ツリー |
| --- | ---: | ---: | ---: | ---: | --- |
| `a145a05` | 5 | 2 | 83.3／3.0 | 80.8／2.9 | `41d1e9a0861cf85e2da1389d5e28ba1edc22b098` |
| `3880d0f` | 8 | 3 | 69.1／4.6 | 80.0／3.9 | `b9aff861a62e41c5bd5fdcb5282153fb1a4a4c6b` |

両検査器とも `--commit=all` は 1 コミット。`--verify=cop` と `--verify=all` で作成時と同じ証明を得た。新たな 14 件は、どちらの履歴でも初版から最終版を直接比較した証明に、元の ISeq と命令位置で 1 回ずつ現れた。1 ファイルで複数件をまとめて直すので、コミット数や変更ファイル数は指摘数とは一致しない。

`3880d0f` では `-j1` に変えてもう一度実行した。`cop` の作成は 70.8 秒、`all` は 84.8 秒。コミット作成と検証の出力 6 本は `-j2` とバイト単位で一致した。対照として保存済みの検証結果のコピーで power_assert の元の PC を 1 ずらす、スロットを変える、同じ区間を二重に載せる、という 3 通りを試した。[対応の検査](../tool/cop_audit/pristine_sites.rb)は毎回その 1 件だけを対応不明とした。これは集計用ツールの検査で、Lean は保存済みの説明を証明としては読み込まない。

## 次の入力は三つの外側の変数への代入

配布時の `optparse.rb` 485 行にある `OptionParser::Completion#complete` では、補完の候補を順に調べる。次の代入の直後に `next` がある。

```ruby
canon, sw, cn = k, v, kn
```

`Style/ParallelAssignment` でこの 1 か所を直すと、三つの代入に分かれる。ブロックの命令列は次のようになる。数値は MRI の命令のオペランドで、`WC_0` はブロック、`WC_1` は外側のメソッドを参照する。

| 配布時 | 修正後 |
| --- | --- |
| `getlocal_WC_0 5, 4, 3` の順に三つ読む | `getlocal_WC_0 5`、`setlocal_WC_1 5` |
| `opt_reverse 3` | `getlocal_WC_0 4`、`setlocal_WC_1 4` |
| `setlocal_WC_1 5, 4, 3` の順に三つ書く | `getlocal_WC_0 3`、`setlocal_WC_1 3` |
| `putnil`、`leave` | `putnil`、`leave` |

[補完を実行する試験](../tool/cop_audit/distribution_tests.rb)で文字列化すると同じキー、異なる候補、同じ値を持つ候補を使った。最後の入力は `compare_by_identity` で別の文字列三つをキーにし、同じブロックの代入を 2 回通る。`complete('ab')` の 5 通りの結果は修正前後で一致した。対照として `sw = v` を `sw = kn` に変えると、最初の結果が `["ab", :string]` から `["ab", "abc"]` に、最後の結果が `["ab", 2]` から `["ab", "abc"]` に変わった。[再現手順](../tool/cop_audit/README.md#配布時の-pp-と-optparse-の回帰テスト)

`3880d0f` では元の修正も対照例も保留する。`opt_reverse` と外側への書き込みの効果を共通の外部処理に委ねているため、最初の書き込みの時点で異なるスタックを渡すと同じ結果を仮定できない。工程 13b の例は書き込みの手前で両版の状態が一致していた。次に必要なのは、実際のフレームとスロットを特定し、書き込みの途中で観測できる情報を MRI と照合すること。外部処理が読み取れる情報を根拠なく減らすことはできない。

### 外側の変数への書き込みをどこまで証明できるか

2026 年 12 月 29 日に [`18d7f7d`](https://github.com/hanachin/queneau/commit/18d7f7d155b8800131716bbde7b5c79ef2ed1fce) を基準に調べた。**書き込みの効果を限定すれば、任意の個数で、最後の状態も書き込み順も一致する。** 現在の検証器はそれより多くの情報を観測するので、この修正は保留を続ける。既定の比較条件も `--lean` の採用条件も変えていない。

#### 読み出す値が変わらない条件

[`ParentStores.same`](../tool/flow_check/experiments/ParentStores.lean) は、`getlocal_WC_0` で読んだ値だけを `setlocal_WC_1` で書く区間を扱う。次の条件で、まとめて読み、`opt_reverse` で順序を戻して書く場合と、1 個ずつ読んで書く場合を比較した。

- 読むスロットには入口で値がある。読み書きの組と順序は両版で同じ。
- 書き込みの効果は、外側の状態、書き込み先、書く値で決まる。スタックに残る他の値は使わない。外側の状態には、更新した変数や書き込み履歴を持たせられる。
- 書き込みは正常に終わり、子のローカル変数を変えない。区間内に呼び出しや分岐、割り込み確認、行イベントによる介入はない。

読み出す値をすべて先に積むと、スタックの上から `kn`、`v`、`k` になる。反転後は `k`、`v`、`kn` の順で書く。分割後も各読み出しの前に子の値が変わらないので、同じ順で同じ更新が行われる。`ordered` はこの入力での書き込み先と値の列を示す。`same` では更新の順序交換や、異なる二つの値が等しいことを仮定していない。

#### 実ファイルの命令と対応させる

[`fragment` と `checked`](../tool/flow_check/experiments/ParentStores.lean) は、両端の IBF を読み、取り出した区間の命令が定理に合うときに何が言えるかを検査する。配布時の `optparse.rb` のブロックは ISeq 199、外側のメソッドは 107。外側を示す参照と両方の変数表、区間と直後の命令、行イベント、区間途中への分岐の有無を確認した。試験では `sw = kn` と取り違えた対照例で、2 個目の読み出しだけが不一致になることも調べた。ここで証明するのは、その入口に来たときの区間の実行まで。ファイル全体の入口からの証明には接続していない。

[計測用 MRI](../tool/flow_check/mri/parent_stores.rb) で、キーが異なる三つの候補を用意し、代入を 2 回実行した。下の表は専用命令が有効な場合。無効な場合の各 PC は表の値に 4 を足したもの。数は各書き込み命令に入るときにスタック上にあった値の個数を表す。

| 書き込み先 | 配布時の PC | 配布時の個数 | 分割後の PC | 分割後の個数 |
| --- | ---: | ---: | ---: | ---: |
| `canon` | 43 | 3 | 37 | 1 |
| `sw` | 45 | 2 | 41 | 1 |
| `cn` | 47 | 1 | 45 | 1 |

行フックなしの補完では、記録した割り込み確認は専用命令ありで 28 回、なしで 27 回。両版と 1 行に並べた対照例で、各設定内の確認の順序と分岐での入力が一致した。上表の区間内は 0 回で、直後の `putnil`、`leave` の復帰時に確認があった。

MRI `30054fe83a` の [`insns.def`](https://github.com/ruby/ruby/blob/30054fe83a46d4a413cff6267e25360513a45a3f/insns.def#L77-L99) では、`getlocal` は環境を読み、`setlocal` は `vm_env_write` に環境、位置、値を渡す。[`vm_env_write`](https://github.com/ruby/ruby/blob/30054fe83a46d4a413cff6267e25360513a45a3f/vm_insnhelper.c#L538-L574) には環境の種類に応じた GC のための書き込み処理もある。実装を読んだことと、この処理が上の条件を常に満たすという証明は区別する。

#### 現在の検証器で保留する理由

[`Machine.advance`](../tool/flow_check/Machine.lean) は `opt_reverse` を実行できる。一方、[`Frames.advance`](../tool/flow_check/FrameMachine.lean) は `opt_reverse` と `setlocal_WC_1` で、命令と実行前の状態を履歴に残す。行イベントを無視しても次の差がある。

1. `different` が示すように、履歴に残る命令は配布時に反転が 1 個多い。最初の二つの書き込みのスタックも異なる。
2. 外側への書き込みには、現在は状態全体を読める外部処理を使う。`differentStacks` で、スタックの深さを記録する同じ処理に両版を渡しても、`3, 2, 1` と `1, 1, 1` に分かれた。`differentReads` では最初の書き込みで子の `v` を変え、2 番目に書く値が変わった。いずれも実行モデルが許す処理の例。

これとは別に、実際の Ruby で [`TracePoint` と `Binding` を使って `v` を変える例](stdlib-observations.ja.md#optparserb-の補完中に代入の途中を観測する)も確認した。`--compare=trace-events` を指定しない場合、行イベントへの介入は比較の対象外。1 行のまま分割すればこのフックは入らないが、履歴とスタックの差は残る。

再開する場合は、親フレームとスロットを確定し、外側の変数を読む別のブロックや `Binding` も同じ更新を見ることを示す必要がある。書き込みで観測する情報を絞るには、現行の実行モデルとの対応、観測の変更点と根拠が必要になる。

#### 再現手順

[計測用 MRI の作成](lean-flow.md#照合の再現)で用意した `miniruby` を使う。`probe` はそのビルド先。リポジトリのルートから次を実行する。

```sh
cd tool/flow_check
lake build FrameMachine experiments.Observation
ruby mri/parent_stores.rb "$probe/miniruby"
```

配布時、3 行に分けた版、1 行に並べた版、誤代入の版の SHA-256 を照合し、各版を別々のプロセスで実行する。読み込んだ ISeq の `to_binary` をそのまま Lean に渡す。検証器がプロジェクトの入力コードを実行する経路は追加していない。
