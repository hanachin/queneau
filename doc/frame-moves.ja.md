# ローカル変数への代入と末尾の return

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
