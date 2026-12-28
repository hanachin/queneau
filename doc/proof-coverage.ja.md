# 命令から分かることを増やす

[計画と完了条件](plan.ja.md#次の工程) · [検証の手順](development-cycle.ja.md) · [工程 0〜5 の点検](progress-review.ja.md)

同じ修正が、同じ前提で新しく通ったか、以前必要だった前提を外しても通ったかを調べる。前提の追加と置き換え、採用の減少、実行すると差が出た例も分けて記録する。

## 工程 6　比較の基準

2026 年 12 月 28 日に [9a6fa56](https://github.com/hanachin/queneau/commit/9a6fa563511b99b897ef5f07d87d963e3273a011) の検査器を使った。測定時の HEAD は [379741f](https://github.com/hanachin/queneau/commit/379741f6aa0b7c4668e6086ea5d4cefd5ce6731b)。両者の差は文書だけ。MRI 4.1.0preview2 `30054fe83a`、Prism 2.1.0、RuboCop 1.93.0、Lean 4.24.0、Linux x86-64。所要時間は他の検査も並行した 1 回の実時間。

### 修正案を一つずつ比べる

[抽出と比較の手順](../tool/cop_audit/README.md#同じ入力で二つの検査器を比較する)で、各モードを同じ元コードから独立に実行した。表の「宣言なし」は `--lean --sources=iseq,flow,guards`。「宣言あり」は測定用に本体 160、拡張 193、標準ライブラリ 66 個の宣言を追加したときの**合計**。実際には成り立たない[仮定の例](stdlib-observations.ja.md)がある。時間は二つの設定と `--explain` を合わせたもの。

| 入力 | モード | 比較 | 宣言なし | 宣言あり | 両モード計 |
| --- | --- | ---: | ---: | ---: | ---: |
| RuboCop 1.93.0 | `-a` | 6,885 | 3,404 | 4,229 | 185.4 秒 |
| 同上 | `-A` | 10,231 | 3,500 | 5,086 | |
| rubocop-rails 2.38.0 | `-a` | 652 | 0 | 202 | 60.9 秒 |
| 同上 | `-A` | 1,581 | 0 | 204 | |
| rubocop-rspec 3.11.0 | `-a` | 401 | 79 | 79 | 29.4 秒 |
| 同上 | `-A` | 475 | 79 | 79 | |
| MRI の `lib/*.rb`、`-a` 適用後 | `-A` | 347 | 117 | 272 | 292.2 秒 |

- 公式 spec は延べ 20,225 組。両モードに同じ修正を含む。工程 5 に保存した全組と、両版のハッシュ、判定、説明が一致した。固定した入力で同じ記録同士を比較しても差は 0。入力番号の順序を入れ替えた場合、採用増と減が相殺する場合や、欠落、重複、別の設定、説明の欠落は[テスト](../test/cop_audit_snapshot_test.rb)で区別した。
- 空の作業先で上流の spec を再実行し、本体 2 パーサー、`project_index` 2 パーサー、拡張 2 種 × 2 パーサーの出力が保存分と一致した。`project_index` の抽出だけは rubydex 0.4.4 を使える Ruby 3.4.9 で実行した。そこからの RuboCop の再実行と全比較は MRI 4.1。Rails の数値例の乱数の種も[再現手順](../tool/cop_audit/README.md#拡張の修正を再実行する)に含めた。[入力と設定のハッシュ](../tool/cop_audit/fixed_inputs.sha256)が変われば集計前に止まる。
- 標準ライブラリは [35 ファイルの手順](../tool/cop_audit/README.md#コミット時と履歴の説明を比べる)で得たツリー `ec37ad9861b2d1080bf618978057e7048badf0f0`。`erb.rb`、`mkmf.rb`、`securerandom.rb` は UTF-8 以外で対象外。32 ファイルの 347 件はすべて Unsafe。表では各指摘の置換だけを元のファイル全体に適用した。

### 複数の修正を重ねる

同じ初期ツリーから始め、別々の作業先で `--commit=cop` と `--verify=cop`、全履歴の `--verify=all` を実行した。既定も Lean も 4 コミット、変更は 15 ファイル。既定では 229 件、宣言なしの Lean では 230 件が収束後も残った。コミット作成にはそれぞれ 124.4 秒、190.8 秒かかった。

[66 宣言の履歴](../tool/cop_audit/check_history.sh)では `-j2` で `--commit=all` も別に実行し、1 コミットと 20 コミットの親子、両端を再検査した。変更は 18 ファイル、最終ツリーは `ba7bb3f11beee0f323907efa843f10892817456a`。説明の有無で他の出力が一致し、説明はコミット時と履歴の再検査で一致した。4 回の作成と再検査で 1,097 秒。[前回と同じツリー](branch-polls.ja.md#条件を省いた呼び出しを元の版と比べる)で、当初の指摘のうち 274 件を採用、重複で 2 件が消え、71 件が残った。`pp.rb` では二つの置換をまとめると分岐の末尾を共有できる。単独で検査した表の 272 件とは異なる。途中から現れた指摘は分母に加えていない。

### 同じ条件式で呼び出し結果を変える

[固定した式の検査](../tool/cop_audit/README.md#分岐と代入を組み合わせて検査する)で、条件と代入、受け手、メソッドを組み合わせた 1,728 組を試した。`Lint/RedundantSafeNavigation` の `-a` による変更は 0 組、`-A` は 576 組。各組で 96 入力 × 3 通りの返り値を試し、戻り値や例外、呼び出しの回数・順序、ローカル変数の値を比較した。全体で 69.8 秒。

| 対象 | 宣言なしで採用 | `preserved-stack` だけで追加 | 差を観測し保留 | 差を未観測で保留 |
| --- | ---: | ---: | ---: | ---: |
| 条件式に置き、実際に修正された 576 組 | 128 | 72 | 290 | 86 |
| 式の値を返す 1,728 組を直接置換した対照実験 | 384 | 216 | 870 | 258 |

常に `:itself` を返す試験だけでは、条件式で差を観測したのは 262 組。初回だけ `nil`、常に `nil` も試すと、さらに 28 組の差が分かった。いずれも保留。番号 146 の `if x; x = audit; return 42 if x&.respond_to?(audit); end` は、初回だけ `nil` の場合、修正で呼び出しが 1 回から 2 回になり、戻り値が 0 から 42 に変わった。毎回 `nil` なら修正後は `TypeError`。番号 434 の `if (y = x); return 42 if x&.respond_to?(audit); end` はどの入力でも差を観測せず、この版では保留した。両者を[結合テスト](../test/lean_guard_paths_check.rb)に固定した。

### 実コードで調べる位置

[履歴の説明](explain.ja.md#コミットを再検査する)で両端を検査した。範囲は命令位置で、末尾を含まない。行番号は初期ツリーでの位置。

| 入力 | ISeq | 修正前 → 後 | 外せるかを調べる宣言 |
| --- | ---: | --- | --- |
| `lib/optparse.rb` 1648 行 | 49 | 333–335 → 333–335 | `non-false:local:not_style` |
| `lib/time.rb` 257 行 | 11 | 335–337 → 335–337 | `non-false:local:now` |

両方に `unobserved-branch-polls` が残る。`time.rb` にはさらに `nil-result:respond_to?/sym/getlocal:false` が必要だった。1 個ずつ外して、個別の修正、コミットの親子、両端を区別する。

## 工程 7 代入と分岐

[工程 6 の検査器](https://github.com/hanachin/queneau/commit/861157e1fd9ae065567bb78c3030f6e5b09d4a80)と同じ入力で比較した。`-a` の提案は 0 組、`-A` の提案は 576 組。宣言なしで **128 → 168 組**。`preserved-stack` を加えた合計は **200 → 232 組**。採用から保留に変わった組はない。

| 以前 | 今回 | 組数 | 根拠または差を観測した条件 |
| --- | --- | ---: | --- |
| 宣言なし | 宣言なし | 128 | 以前のまま |
| 宣言が必要 | 宣言なし | 8 | `x = false` の後、`x ? false : 1` では `1` だけが残る |
| 宣言が必要 | 宣言が必要 | 64 | スタックに残した値を割り込み確認の後も使う |
| 保留 | 宣言なし | 16 | コピーと元の値が同じ |
| 保留 | 宣言なし | 8 | `if (y = x)` の内側の `x = y if x` で分岐しない |
| 保留 | 宣言なし | 8 | `x = false` の後、`x ? nil : 1` で `nil` 側に進まない |
| 保留 | 保留 | 290 | 元の 3 通りで実行差あり |
| 保留 | 保留 | 4 | 2 回目だけ `nil` を返す |
| 保留 | 保留 | 50 | 分岐の割り込み確認でローカル変数を書き換えて復帰 |

以前に差を観測できなかった 86 組のうち、32 組を証明し、残り 54 組は実行差を確認した。宣言を外せた 8 組は 86 組の外にある。式の値を返す対照実験 1,728 組では宣言なし 504 組、宣言で追加 192 組。[再現手順](../tool/cop_audit/README.md#代入2-回目の戻り値と割り込みを区別する)の 3 回の検査は順に 74.4 秒、88.5 秒、12.1 秒。

### 434 のコピーと 146 の呼び出し

```diff
 if (y = x)
-  return 42 if x&.respond_to?(audit)
+  return 42 if x.respond_to?(audit)
 end
```

番号 434 の [`--preview --explain`](../test/lean_guard_paths_check.rb) には次の経路が出る。`prism_guards` で採用し、`kind` は `internal`。

| PC | 命令 | この経路で分かること |
| ---: | --- | --- |
| 7 | `getlocal_WC_0` | スロット 1 の `x` を読む |
| 9 | `dup` | 同じ値が二つ積まれる |
| 10 | `setlocal_WC_0` | スロット 0 の `y` に代入し、一つを残す |
| 12 | `branchunless` | 真なので飛び先に移らない。ここでは割り込み確認もない |
| 14 | `getlocal_WC_0` | スロット 1 の `x` は直前に調べた値と同じ |
| 16 | `dup` と `branchnil` の先頭 | `x` は真なので `nil` への分岐を省ける |

[`Holds.source` と `Holds.afterWrite`](../tool/flow_check/Facts.lean) は、スタック上の値の由来と、代入後も値が等しいスロットの関係を示す。`Holds.refine` はこの関係に沿って分岐の条件を伝える。[`fixed_edge`](../tool/flow_check/GuardFlow.lean) は、実際に取れる辺と検査で一つに絞った辺が同じことを示す。分岐先に飛ぶときの割り込み確認は残す。片側の再代入、合流の片方だけ `nil`、未知の呼び出しや割り込み後の再読、捕捉した変数を書き換えて `retry` する例は保留。番号 146 も引き続き保留。

### 新たに差を観測した例

- 番号 1010 は `if (x = audit); x = audit; return 42 if x&.respond_to?(audit); end`。`audit` が順に `:itself`、`nil`、`:itself` を返すと、修正前は 2 回呼び出して `0`、修正後は 3 回呼び出して `42`。同じ条件で 1019、1037、1040 にも差がある。
- 番号 413 は `if y; x = y if x; return 42 if y&.respond_to?(audit); end`。`x = false`、`y = true` で開始し、`if x` の分岐で `y` を `nil` に変える。修正前は `audit` を呼ばず `0`、修正後は 1 回呼んで `42`。両版とも割り込み処理から正常に戻り、スタック上の値は変えていない。

[計測用 MRI](../tool/flow_check/mri/guard_resumes.rb) で真偽値 4 通り、書き込みなし、1・2 回目の分岐確認で `x`・`y` のいずれかを更新する計 5 通り、命令の特殊化あり・なしを比較した。`Binding` で変数を更新する試験用の処理を挿入したもので、通常の実行で起きる頻度は測っていない。別の [936 経路](../tool/flow_check/mri/guard_paths.rb)でも、例外、割り込み、再試行を含めて比較した。

### 実際の修正案での変化

工程 6 と同じ固定入力、宣言なしと測定用の宣言ありの両方で、公式 spec 延べ 20,225 組と標準ライブラリ 347 件に**採用増・採用減・宣言削減・根拠の移動はいずれも 0**。本体 234.8 秒、Rails 46.5 秒、RSpec 15.6 秒、標準ライブラリ 252.4 秒。別に[ブロックの固定例](repeated-yields.ja.md#どこまで自動で分かるか)は `yield-truthy` の下で 1 組増えた。

本体の `-a` 8 組と `-A` 15 組で、宣言なしの保留理由に、特定の呼び出しが真を返せば証明できるという条件が出るようになった。15 個の ID のうち 8 個は両モードにある。固定入力を ID とモードで選び、以下の宣言を各組に一つだけ指定すると、旧版では 23 組とも保留、今回は 23 組とも `prism_returns` で採用した。

| 指定した宣言 | RuboCop 1.93.0 の ID |
| --- | --- |
| `truthy:bar` | 2123、2132、2137 |
| `truthy:method` | 4017 |
| `truthy:condition` | 4704、8456、8459、8467、8469、8471、8472 |
| `truthy:do_something` | 5107、5142 |
| `truthy:cond` | 5128 |
| `truthy:===/1` | 11945 |

例えば 2123 の `bar || foo.baz && qux || foo&.quux` で `bar` が必ず真なら変更部分には入らない。この宣言の正しさは確認していない。測定用の 160 宣言には別の根拠 `truthy:foo` があり、この設定では両版とも元から通る。条件を選び直した実験を採用増に含めていない。

[履歴の検査](../tool/cop_audit/check_history.sh)は `-j2` で 1,124.4 秒。66 宣言の `cop` と `all` とも前回と同じツリーになり、コミット作成と再検査の出力が説明まで一致した。宣言なしの既定と Lean でも `-j1` で 4 コミットずつ作り、各親子と両端の検査が通った。作成は順に 173.1 秒、184.2 秒。両方とも工程 6 の各設定と同じ結果だった。

`bundle exec rake test` 264 件、RuboCop 215 ファイル、Lean との結合テスト 18 本 316 件、[本体の反例](../tool/cop_audit/README.md#本体の反例を再検査する) 62 例、[計測用 MRI の試験](../tool/flow_check/mri/test.sh)が通った。Lean のテスト、50,625 組のグラフの全探索、[主要な定理](../tool/flow_check/Axioms.lean)を確認した。依存する公理は `propext`、`Classical.choice`、`Quot.sound` の範囲だった。

## 工程 8 実コードで前提を外す

[工程 7](https://github.com/hanachin/queneau/commit/ef9e34bf6c8e56a5404e22815fae92de4bf6e75a)の検査器から始めた。標準ライブラリの 2 件では宣言を外せなかった。別に調べた RDoc では、以前は IBF の読み取りエラーになった 69 件が判定でき、うち 57 件を追加の宣言なしで採用した。

### どこで外部の値が必要になるか

[最初に選んだ 2 件](#実コードで調べる位置)の `Style/SafeNavigation` の修正を、1 件ずつ元のファイル全体に適用した。`--lean --sources=iseq,flow,guards` で各行の宣言だけを指定し、`prism_combined` の説明と両版の命令位置を照合した。次に元の指定から一つずつ外すと、5 通りすべてで `ISeq` の差が残った。[再現手順](../tool/cop_audit/README.md#標準ライブラリのローカル変数に関する宣言を外す)

| ファイル、レコード、PC | 命令から分かること | 指定して残った前提 |
| --- | --- | --- |
| `optparse.rb` 49、333–335 | 条件で読んだ値が真なら同じ値を受け手にできる。`opts.each` から戻った後に `not_style` を読む | `non-false:local:not_style`、`unobserved-branch-polls`、`unobserved-forward-jumps` |
| `time.rb` 11、335–337 | `make_time` の仮引数 `now` が真のときは、両版で `respond_to?(:getlocal)` を呼ぶ | `non-false:local:now`、`unobserved-branch-polls` |

初期化時の `not_style` は `nil` だが、`each` に渡すブロックから書き換えられる。`now` は `Time.parse` の省略時の値だけで決まらない。[`false` と `nil` を分けた実行結果](stdlib-observations.ja.md#ブロックの後とメソッドの入口で値を変える)では、いずれの `non-false` も反例があった。後続の `Lint/RedundantSafeNavigation` が `now&.respond_to?` の `&.` を外すには、`nil` への呼び出しが観測できる作用なしに `false` を返すという別の宣言も残る。

両ファイルの履歴でも `non-false` 2 個と `nil-result:respond_to?/sym/getlocal:false` を 66 宣言から 1 個ずつ外した。該当する親子の `--verify=cop`、20 コミットの両端と 1 コミットの `--verify=all` の 9 通りすべてで、該当ファイルが保留になった。`proof.difference.record` は最初に異なるレコード。親子では 49 と 11、両端では先に別の修正があるため 37 と 5 だった。これだけから不足した前提の場所は決められない。個別の再検査に 8.4 秒、履歴の 9 通りに 172.6 秒かかった。

### 開始位置が終了位置より大きい ensure

同じ環境の MRI の `lib`・`test`、RuboCop と手元の gem の `lib` から、名前に `Navigation` を含む Cop が作った 405 件を別に調べた。UTF-8 で読み、`TargetRubyVersion: 4.1`、`NewCops: enable` で、指摘 1 件ずつ両版の SHA-256 とファイル全体を比較した。追加の宣言はない。2 件は工程 7 でも今回も採用、402 件は両方で保留だった。残る RDoc の `Style/SafeNavigation` 1 件は以前は読み取りエラーで、今回は比較して保留した。RDoc の下表と重複する。入力の母集団は標準ライブラリ 35 ファイルの測定とも異なる。

RDoc 8.1.0 の `lib/rdoc/parser/ruby.rb` の `visit_def_node` には、計測用 MRI で開始 263、終了 127、継続先 343 の `ensure` 行があった。[短くした例](../tool/flow_check/mri/samples/frames.rb.txt)でも開始 30、終了 12、継続先 38 になる。

```ruby
def split_ensure(x)
  case x
  when B
    return unless b
  else
    return
  end
  c
ensure
  log
end
```

[MRI の `vm.c`](https://github.com/ruby/ruby/blob/30054fe83a/vm.c#L3278-L3288) の選択条件は `start < pc && pc <= end`。この行に該当する PC はない。他の行から同じ `ensure` が呼び出される可能性は残る。[読み取り](../tool/flow_check/IBF.lean)では子 ISeq と位置の上限を検査し、逆転した範囲は子を持つ `ensure` だけに限定した。`IBF.reversed_ensure` と `Site.Exec.reversed_inactive` がこの範囲が選ばれないことを示す。6 項目をすべて同じ順序で保持し、[区間の移動を伴う規則](../tool/flow_check/SiteProgram.lean)には渡さない。[位置を変える試験](../test/lean_flow_check.rb)で一致が崩れること、範囲外・別種・子なしの逆転行は拒否することを確認した。

### RDoc のファイル全体で検査できた件数

[同じ RDoc の 1 ファイル](../tool/cop_audit/README.md#rdoc-の-ensure-を含むファイルを比べる)で、全 Cop の `-A` による初期候補を調べた。表の Safe と Unsafe は各指摘の `correction.safe`。以前からの保留を読み取りエラーと分けた。使用したファイルの SHA-256 は `fa5b9f727ad4cc988195b458d6a35cf13f72b2db8fbb2b2cd37a4be0fd94d2c7`。

| 以前の状態 | 今回の状態 | Safe | Unsafe |
| --- | --- | ---: | ---: |
| 読み取りエラー | `prism_iseq` | 52 | 3 |
| 読み取りエラー | `prism_flow` | 2 | 0 |
| 読み取りエラー | `ISeq` の差で保留 | 7 | 5 |
| コメントか変数名の差で保留 | 同じ理由で保留 | 2 | 2 |

Unsafe の 3 件は `Lint/AmbiguousRange` 1 件と `Lint/AssignmentInCondition` 2 件。両 Cop を指定して `rubocop -a` で 0 件、`-A` で 3 件の修正を確認した。比較できるようになった件数は 69、採用は **57 / 73 件**。同じ条件で保留から採用になった件数は **0**。個別比較は工程 6 の検査器で 8.1 秒、今回 16.9 秒。前者は 69 件で比較前に失敗したため処理速度の比較には使えない。

別に `ruby.rb` として Git に入れ、同じ設定で全 Cop を 4 周して収束させた。`--commit=cop` は 35 コミット（63.7 秒）、`--commit=all` は 1 コミット（55.6 秒）。最終ツリーはともに `c5c5f6ee0a1c10890771760bfcf443d7c7cb61cb`。各親子、両端、一括コミットの再検査が通り、それぞれ対応する説明も一致した。

[計測用 MRI](lean-flow.md#照合の再現)との照合で、RDoc と最小例を含むテストファイルの 2 入力 127 ISeq、配布物直下の `lib/*.rb` 35 入力 2,316 ISeq、MRI と RuboCop の 2,466 入力 92,751 ISeq で相違はなかった。これらの標本には重複がある。

### 工程 7 からの増減と再検査

同じ入力の公式 spec 延べ 20,225 組と標準ライブラリ 347 件では、宣言なし・測定用の宣言ありの両方とも、採用増減、宣言削減、根拠と保留理由の変更は 0 件だった。本体 265.7 秒、Rails 56.2 秒、RSpec 34.8 秒、標準ライブラリ 284.6 秒。別に上記 405 件の抽出と照合に 221.5 秒かかった。これらの結果から、**保留中の実コードで前提を減らす目標は未達**。RDoc の 57 件は検査できる入力の拡大として記録した。

[履歴の検査](../tool/cop_audit/check_history.sh)は `-j2` で 1,240.0 秒。66 宣言の `cop` と `all` のツリー、作成と再検査の出力が説明まで工程 7 と一致した。`bundle exec rake test` 264 件、RuboCop 218 ファイル、Lean との結合テスト 18 本 317 件、本体の反例 62 例、計測用 MRI、Lean のテストと公理の確認が通った。追加した定理の依存は `propext` と `Quot.sound`。

## 工程 9 ブロックの前に読んだ受け手

[工程 8](https://github.com/hanachin/queneau/commit/7c6d6c3df5b7961c84ae9b4bc6580eb821898053)と同じ条件で、[以前の先読みと読み直し](progress-review.ja.md#ブロックを実行する回数を変える)を含む [9 個のメソッド](../tool/flow_check/mri/receiver_fixtures.rb)を別ファイルにした。`Lint/RedundantSafeNavigation` は `-a` で 0、`-A` で 9 件を修正した。以下は `--lean --sources=iseq,flow,guards` で判定した結果。[指定例と証明範囲](repeated-yields.ja.md#ブロックの前に読んだ受け手)

| `--assume` | 工程 8 | 今回 |
| --- | ---: | ---: |
| 指定なし | 0 | 0 |
| `preserved-stack` | 0 | 0 |
| `sync-yield:audit` | 0 | 6 |

- **6 件**　引数の評価より前に `x` を読んだ場合。代入だけ、作用のある呼び出し、`ensure`、`retry`、`redo`、`break` で `prism_block_guards` が通る。`sync-yield:other` に変えるとすべて保留する。
- **1 件**　`audit` の後に `x` を読み直す。初期値 `true` で `audit` がブロックを呼ばなければ修正前後とも `42`。1 回と 2 回では修正前 `0`、修正後 `42`。この違いは同期呼び出しの約束を守っても残る。
- **2 件**　ブロックからの `return`、ブロック付き呼び出しの入れ子は証明の範囲外。

[計測用 MRI との照合](../tool/flow_check/mri/receiver_guards.rb)では、実際に実行した 9 組の IBF を各設定で読み直した。6 件について、入力 3 通り（`true`・`false`・`nil`）、呼び出し方 7 通り、割り込みの指定 14 通りの **1,764 組**で観測が一致した。うち 309 組は `Interrupt` で終了した。呼び出しは 0・1・2 回、2 回目で例外、2 回目の後処理で例外、再試行も失敗、`rescue` の対象外の例外。割り込みは指定なしのほか、分岐、メソッド・ブロックからの復帰、例外処理表での選択やフレームを取り除くときに注入した。2 回目だけの注入も含む。

親の `dup` と飛ばない `branchnil` は入力が `true` であることを確認して除き、その後の親の PC を 3 語分対応付けた。子・例外処理の PC は動かさず、計測した命令、スタック、親のローカル変数、ポーリング、作用、例外と原因、結果を比較した。計測用 MRI での値の表現は `nil`・真偽値・小整数・その他のオブジェクトの区別まで。シグナルは使わず、該当する割り込み確認位置で例外を発生させた。

[親子と両端](../test/lean_guard_paths_check.rb)は `simple`・`break`・`reread` の 3 ファイルで調べた。`--commit=cop` と `--commit=all` はともに 2 ファイルを 1 コミットにし、対応する `--verify` は `sync-yield:audit` の指定があるときだけ通った。[両側で例外処理表の 6 項目を一つずつ変えた 12 通り](../test/lean_flow_check.rb)も保留した。誤った入力は Lean だけに渡した。

```sh
(cd tool/flow_check && lake build flow-check)
bundle exec ruby test/lean_guard_paths_check.rb -n /LeanReceiverGuardsTest/
bundle exec ruby test/lean_flow_check.rb -n /break_handler_must/
ruby tool/flow_check/mri/receiver_guards.rb "$instrumented_miniruby"
```

### 固定した標本と説明の変化

工程 8 と比べた。公式 spec 延べ 20,225 組と標準ライブラリ 347 件の採否、前提、根拠の移動はすべて 0 件。宣言なしと測定用の宣言ありで別々に比較した。`send` を読めるようになり、保留時に `proof.difference.instruction` が加わった。全差分からこの項目だけを除くと各行は同一だった。同じ組を複数の設定で数えている。

| 標本 | 宣言なしで命令を特定できた行の増加 | 宣言ありでの増加 | 計測時間 |
| --- | ---: | ---: | ---: |
| 本体 | 591 | 443 | 364.4 秒 |
| Rails | 68 | 68 | 78.2 秒 |
| RSpec | 264 | 264 | 33.8 秒 |
| 標準ライブラリ | 7 | 0 | 270.3 秒 |

[工程 6 の手順](../tool/cop_audit/README.md#同じ入力で二つの検査器を比較する)の比較結果は、次のように検査できる。

```sh
jq -e 'all(.changes[];
  .change == "reason" and
  .from.proof.difference.instruction == null and .to.proof.difference.instruction != null and
  ((.from | del(.proof.difference.instruction)) == (.to | del(.proof.difference.instruction))))' comparison.json
```

`bundle exec rake test` 264 件、RuboCop 220 ファイル、結合テスト 18 本 322 件、本体の反例 62 例、計測用 MRI の全試験、Lean のテスト、50,625 組のグラフの全探索が通った。2,466 入力 92,751 ISeq を使った MRI 内部との照合で差は 0。[追加した定理](../tool/flow_check/Axioms.lean)の依存は `propext`、`Classical.choice`、`Quot.sound` の範囲だった。

標準ライブラリで 66 個の前提を指定した履歴の作成・再検証には `-j 2` で 21 分 10 秒かかった。`cop` の 20 コミットと `all` の 1 コミットで最終ツリーと理由が一致し、通常表示、詳細表示、再検証、直接比較の記録は工程 8 とバイト単位で同じだった。

## 工程 10 引数と外部の根拠

[実験と残る前提](argument-evidence.ja.md)では、どの入力で契約を使えるかを出典別に測った。型解析を有効にする実験では、公式 spec の断片に不足する実装、呼び出し元、署名をそろえている。公式 spec での増加とは区別する。

[10a の位置引数](argument-evidence.ja.md#10a-位置引数)では、`684711a` と比較して、工程 6 で固定した 20,225 件と標準ライブラリ 347 件の採否、根拠、説明に変更はなかった。`bundle exec rake test` 265 件、RuboCop 225 ファイル、結合テスト 19 本 332 件、本体の反例 62 例、計測用 MRI の全試験、Lean のテスト、50,625 組のグラフの全探索が通った。`Flow.Scoped.External.actuals` の公理は `propext`、`Classical.choice`、`Quot.sound`。

[10b のキーワード](argument-evidence.ja.md#10b-キーワードとオーバーロード)では、`d8ff2e9` と比較して同じ 20,225 件と 347 件で採否、根拠、説明の変化は 0 件だった。`bundle exec rake test` 265 件、RuboCop 226 ファイル、結合テスト 19 本 340 件、本体の反例 62 例、計測用 MRI の引数試験 44 組、Lean のテスト、グラフ 50,625 組の全探索が通った。`Flow.Scoped.Call.exact` と `Flow.Scoped.External.actuals` は `propext`、`Classical.choice`、`Quot.sound` に依存する。

[10c のブロック](argument-evidence.ja.md#10c-ブロック)では、`ca5f97a` と比較して同じ 20,225 件と 347 件で採否、根拠、説明の変化は 0 件だった。所要時間は本体 343.5 秒、Rails 66.2 秒、RSpec 29.5 秒、標準ライブラリ 260.2 秒。位置引数 11 組とキーワード 14 組も各 4 設定で再検査し、採否、必要な許可、署名と推論の回答が一致した。

`bundle exec rake test` 266 件、RuboCop 229 ファイル、結合テスト 19 本 352 件、本体の反例 62 例、計測用 MRI の全試験、Lean のテスト、グラフ 50,625 組の全探索が通った。既存の引数 44 組に加え、ブロックを渡す 288 組を計測した。`Flow.Scoped.External.blocks` と `Flow.ClosedGuards.binary_effects` の公理は `propext`、`Classical.choice`、`Quot.sound`。
