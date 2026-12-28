# 修正の根拠をたどる検証記録

[開発計画](plan.ja.md) · [完了条件と再開手順](development-cycle.ja.md) · [外部の型情報](type-evidence.ja.md)

## 工程 0 既知の差を再検査する

出発点は [91a4cbc](https://github.com/hanachin/queneau/commit/91a4cbc70c8b4910ef2dfc28c1068b3f082e63a0)。MRI 4.1.0preview2（`30054fe83a`、Prism 2.1.0、Linux x86_64）、RuboCop 1.93.0、Lean 4.24.0、RDoc 8.1.0 で[本体の 35 Cop、62 例](safe-autocorrection.ja.md)を再検査した。

[入力と修正後のコード](../test/fixtures/autocorrection/core.jsonl)と[観測・設定・期待した判定](../test/fixtures/autocorrection/observations.jsonl)は `id` で対応する。従来の 42 例に未収録の 20 例を追加し、`extra_splat` の配列の空白を文書に合わせた。各例で `rubocop -a` の JSON に `corrected: true` と `correction.safe: true` があり、固定した修正後のソースと一致した。

| 比較条件 | 入力 | 採用 | 保留 | 対象外 |
| --- | ---: | ---: | ---: | ---: |
| 既定 | 62 | 11 | 50 | 1 |
| `--lean --sources=iseq,flow,guards` | 62 | 5 | 56 | 1 |
| 上の Lean 比較に各例の `assume` を追加 | 26 | 11 | 15 | 0 |
| 既定で採用した例に各例の `control` を追加 | 11 | 0 | 11 | 0 |

下の 2 行は別々の部分集合。宣言を選んだ 26 例は、宣言なしの Lean 比較で全件保留された。宣言のない 36 例には追加の仮定を置いていない。全行で `matched` はファイルが修正後の内容と一致し、`held` と `skipped` は元のままだったことを確認した。

### 観測から外れていた差

- 既定では名前の参照 5 例、`__LINE__` 1 例が通った。`blockproc` では `Proc#parameters` と `local_variables` に現れる名前が `x` から `_x` に変わる。Lean を選ぶと、この 6 例は Ruby 側で保留となった。
- 残る 5 例は両設定で命令列が一致した。`prism` と `rdoc` は `--sources=ast`、`trace` は `--compare=trace-events`、`coverage` と `error_pos` は `--compare=node-ids` を指定すると保留になった。型情報の追加ではこれらの観測は増えない。
- Lean 比較での保留 56 例のうち、名前 16、行番号 1、コメント 1 は Ruby 側で判定を終えた。38 例は Lean が一致を確認できなかった。`data` は `__END__` を含み、どちらの設定でも構文検査で対象外になった。

### 実際には成立しなかった仮定

| 宣言を追加して通った例の `id` | 観測した差と成立しない条件 |
| --- | --- |
| `nil_compare`、`non_nil` | `==` または `!=` が通常の nil 判定と異なる。 |
| `void`、`nested_modifier`、`nested_sole` | `!` が出力を伴うか、真偽の反転と異なる値を返す。 |
| `condition_result` | `zero?` が真偽値以外の `:yes` を返す。 |
| `repeated_value` | `value` の呼び出しがカウンタを更新する。 |
| `subclass_hash`、`subclass_array`、`inspect_number` | コンストラクタや `inspect` が宣言と異なるクラスの値を返す。 |
| `early_read` | 条件式が `@count` を更新し、読み直す値が変わる。 |

11 例とも宣言を外すと保留に戻った。`assume` は反証用に選んだ条件であり、安全な設定の推奨値ではない。観測すると決めた範囲で、前提がすべて成り立つのに差が出た新たな例はこの 62 例からは見つからなかった。保留は非等価の証明を意味しない。

### 再検査

```sh
(cd tool/flow_check && lake build flow-check)
bundle exec ruby tool/cop_audit/counterexamples.rb --observe tool/flow_check/.lake/build/bin/flow-check
bundle exec ruby test/policies_test.rb
bundle exec ruby test/lean_effects_check.rb
```

`--observe` は固定した例のコードを一時ディレクトリに置き、修正前後の Ruby や RDoc を別プロセスで実行する。コメントは Prism で読む。引数を省くと自動修正と採否だけを再検査する。[CI の回帰テスト](../test/lean_effects_check.rb)でも例の実行は行わない。判定が変わる、入力と結果が対応しない、RuboCop の修正が変わる、指定した観測が変わる場合は検査を失敗させる。

## 工程 1 どの呼び出しにどんな条件が要るか

`current_user&.name` から `&` を外す提案を、宣言を指定せずに検査した。工程 0 の版では両方の ISeq が違うことまで分かった。`--assume=non-nil:current_user` を加えると通るが、同名の他の呼び出しにもその宣言が及ぶ。今回は**変更したメソッド内の一つの送信**に絞って十分条件を求める。条件が分かっただけで採用することはない。

```sh
checker=tool/flow_check/.lake/build/bin/flow-check
(cd tool/flow_check && lake build flow-check)
bundle exec ruby tool/cop_audit/conditions.rb "$checker" <<'JSONL'
{"path":"a.rb","versions":["def f(a,b); a.current_user; b.current_user&.name; end","def f(a,b); a.current_user; b.current_user.name; end"]}
JSONL
bundle exec ruby test/lean_conditions_check.rb
```

[調査用の出力](../tool/cop_audit/conditions.rb)は 1 行 1 組。`inputs` にはパスと修正前後のソースの SHA-256 が入る。この例は `status: pending`。`unresolved` に次の条件が 1 件残る。

| 項目 | 値と読み方 |
| --- | --- |
| `origin` | `ibf`。MRI が出力した両版のバイナリから Lean が求めた。 |
| `record` と `pc` | ISeq 1 の 7 ワード目（どちらも 0 始まり）。`a.current_user` は位置 2 で別の呼び出し。 |
| `route` | `[0, 2, 4, 5, 7]`。両版で入口から同じ命令を実行し、正常に次へ進んでこの位置に到達する経路。 |
| `rootBefore`、`rootAfter` と `nodeBefore`、`nodeAfter` | メソッド定義は両版ともノード 10、送信は両版ともノード 7。ID は版ごとに読む。 |
| `method`、`flags`、`argc` | `current_user`、16、0。受け手を指定した引数なしの送信。 |
| `required` | `non-nil`。この送信から正常に戻ったとき、スタック先頭の値が `nil` でなければ足りる。例外で戻らない場合の値は要求しない。 |

`x = current_user; x && x.name` を `x = current_user; x&.name` にする場合は `non-false` が返る。`nil` は両方でそのまま返る。`false` なら修正後だけ `name` を呼ぶ。この二条件を取り違えた応答は通らない。`truthy` は両方を含意する。`current_user && current_user.name` で 2 回目の送信を消す案はこの検査の対象外。

[ScopeProof.lean](../tool/flow_check/ScopeProof.lean) は[既存の呼び出しの検査](../tool/flow_check/CallContracts.lean)を利用する。`location` は両版の命令列上の経路・呼び出し・ノードとの対応を、`agreement` は変化のある全 ISeq について、応答を満たす実行で観測が一致することを示す。実行モデルの範囲で、同じ外部操作と割り込み処理、オブジェクト生成時の条件を仮定し、呼び出し、割り込み確認、終端と状態を比較する。MRI 実装とモデルの対応、Ruby 側のソースの識別や外部資料の正しさは別に検査する。

[応答の照合](../tool/flow_check/ScopeWire.lean)では Lean が両版の IBF と証明を保持する。次の 1 回の応答について要求番号、対象の識別子、全箇所、順序、条件の含意を照合する。複数メソッドの片方だけ、別の入力、位置の改変、古い応答、重複、介在する別の検査はいずれも不採用になった。`--assume` の広い宣言を暗黙に補う処理はない。

### どれだけの保留に条件が付いたか

[公式 spec の抽出と再適用](../tool/cop_audit/README.md#保留した組の十分条件を調べる)を使った。`--lean --sources=iseq,flow,guards` 相当で、手動の宣言は指定していない。`blocked` はソース上の条件、`unsupported` は今回の検査では条件を出せない形。`pending` と `unsupported` はどちらも保留。`matched` だけが採用済み。

| 入力 | 組数 | matched | blocked | pending | unsupported |
| --- | ---: | ---: | ---: | ---: | ---: |
| RuboCop `-a` | 6,885 | 3,404 | 517 | 1 | 2,963 |
| RuboCop `-A` | 10,231 | 3,500 | 1,132 | 13 | 5,586 |
| Rails `-a` | 652 | 0 | 10 | 0 | 642 |
| Rails `-A` | 1,581 | 0 | 36 | 1 | 1,544 |
| RSpec `-a` | 401 | 79 | 20 | 0 | 302 |
| RSpec `-A` | 475 | 79 | 22 | 0 | 374 |

本体の `-A` は `Lint/RedundantSafeNavigation` の 12 組が `non-nil`、`Lint/SafeNavigationWithEmpty` の 1 組が `truthy`。後者は `-a` にも含まれる。Rails は `Rails/SafeNavigationWithBlank` の 1 組が `non-nil`。モード別の延べ 15 組について、前後 30 箇所を MRI の `ISeq#to_a` の `node_ids`・呼び出しデータと Prism のノードで照合し、すべて一致した。固定した 62 例は 5 採用、18 がソース検査で保留、残り 39 は入力対象外の 1 例を含め条件を得られなかった。

同じ修正結果は `-a` と `-A` で共有し、全 3 系列の条件の調査は 12.7 秒（再適用を除く）。条件の抽出だけを追加し、通常の採否は変えていない。対応は、共通の一本道の先頭 32 命令以内にある通常の送信を変更 ISeq ごとに一つまで。条件が出ないことから非等価とは判断できない。

### 採否の変更に備えた基準

2026 年 12 月 28 日に本体 1.93.0、rubocop-rails 2.38.0、rubocop-rspec 3.11.0 で測定した。後の比較のために、モードごとに入力番号、Cop、宣言なしの結果と測定用の宣言を加えた結果を保存した。宣言のある場合は次の通り。時間は Ruby からの比較と Lean の両方を含み、他の検査と並行して測った参考値。

| 入力 | 宣言 | `-a` の採用 | `-A` の採用 | 両設定、両モードの時間 |
| --- | --- | ---: | ---: | ---: |
| 本体 | [160 個](spec-entries.ja.md#160-宣言の再現手順) | 4,229 | 5,086 | 46.6 秒 |
| Rails | 上に [33 個の別名](method-aliases.ja.md)を追加 | 202 | 204 | 19.0 秒 |
| RSpec | 同じ 193 個 | 79 | 79 | 8.5 秒 |

[標準ライブラリの 35 ファイル](branch-polls.ja.md#条件を省いた呼び出しを元の版と比べる)には `rubocop -a` 適用済みの同一入力に同じ 66 個の宣言を指定し、`--lean --commit=all -j1` を実行した。252.1 秒で 5 周、20 ステップ、18 ファイル変更。Git tree は `ba7bb3f11beee0f323907efa843f10892817456a`。前の測定と全候補の判定ログも一致した。`--verify=all HEAD^..HEAD` は 5.8 秒で成功した。測定用の仮定の中には、[実際に成り立たない例](stdlib-observations.ja.md)もある。
