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

## 工程 2 命令から値の性質を導く

[工程 1 の版](https://github.com/hanachin/queneau/commit/4f8b3c7ae9d2957e78a0db9e5ee6436134958160)では `(x = false)&.name` の安全呼び出しを外す変更を保留した。`dup` が値を複製し、`setlocal` が片方を取り出して変数に代入する。スタックに残るもう片方が `false` だと分かれば、両方で `name` を呼ぶ。メソッドが例外を送出する場合も同じ。

[Facts.lean](../tool/flow_check/Facts.lean) の `Fits.detach` と `Holds.write` で、古いローカル変数との対応を捨てても残った値の性質が維持されることを示した。`nil` に代入し直した場合や `false` を真とみなす必要のある変更は通らない。

### 根拠をたどる

[GuardFlow.lean](../tool/flow_check/GuardFlow.lean) の探索で通った命令を [GuardTrail.lean](../tool/flow_check/GuardTrail.lean) に残す。`explained` は、記録した命令をその経路に沿って正常に実行すると、その地点の値が表示した性質を満たすことを示す。取り除いた命令対については、別途、状態と観測を保つことを検査する。経路を実行する入力が存在することまでは要求しない。表示用の経路は証明に成功した後で取得する。出力用の上限は延べ 4,096 命令・地点で、超過時は詳細を省略する。

次の例はすべて `def f(x,a,b); …; end` の中で `&.` を `.` に変える比較。数値は ISeq 1 の入口から数えた修正前のワード位置。

| 修正前 | 根拠 | 判定 |
| --- | --- | --- |
| `x&.name if x` | 位置 2 の `branchunless` を分岐せずに通り、位置 4 で同じスロット 2 を読み直す。位置 6 では真 | `prism_guards` |
| `if x; y=x; y&.name; end` | 位置 4 でスロット 3 を読み、6 で 0 に代入、8 で 0 を読む。位置 10 では真 | `prism_guards` |
| `(x = false)&.name` | 位置 0、2、3 で `putobject`、`dup`、`setlocal_WC_0`。位置 5 に残る値は非 nil | `prism_guards` |
| `y=x ? a : b; y&.name if y` | 両経路が合流後に `y` を検査する。どちらも位置 18 では真 | `prism_guards` |
| `y=x ? false : 1; y&.name` | 位置 13 に 2 通りで到達。`0 → 2 → 8 → 9 → 11` では真。`0 → 2 → 4 → 6 → 9 → 11` では `jump` を挟む | 通常は保留。`preserved-stack` を指定すると後者も非 nil で `prism_preserved_stack` |
| `y=x ? nil : 1; y&.name`、`y=x ? false : nil; y&.name` | 片方から `nil` が届く | どちらも保留 |
| `if x; audit; x&.name; end` | 呼び出しを挟んだため、同じ変数が非 nil である根拠が途切れる | 保留 |

```sh
checker=tool/flow_check/.lake/build/bin/flow-check
(cd tool/flow_check && lake build flow-check && lake env lean LinearTests.lean)
bundle exec ruby tool/cop_audit/conditions.rb "$checker" <<'JSONL'
{"path":"a.rb","versions":["def f(x,a,b); x&.name if x; end","def f(x,a,b); x.name if x; end"]}
JSONL
bundle exec ruby test/lean_guard_paths_check.rb
```

`Lint/RedundantSafeNavigation` が実際に提案する `work if (y = false)&.respond_to?(:work)` の修正が宣言なしで通った。[三項演算子の後の呼び出し](guard-flow.ja.md#合流点に届く値)は `--assume=preserved-stack` を付けた場合だけ採用・コミットでき、同じ宣言で `--verify=cop` が通った。宣言を外して再検証すると保留に戻った。

### 割り込み確認を残す理由

[Suspension.lean](../tool/flow_check/Suspension.lean) の `Preserved` が求めるのは、割り込みから正常に戻ったときの演算用スタックの一致。`jump` の時点までにローカル変数へ代入済みだった場合、復帰時に変数を読み直して同じ値だとは言えない。ヒープの更新、例外、後続の割り込みも許す。`GuardIBF.preserved_checked` は、利用者が条件を指定しており、宣言なしの検査では通っていないことを要求する。`binary_effects` が比較する呼び出し、割り込み確認、終端は宣言なしの場合と同じ。

[Lean の実行モデル上の対照](../tool/flow_check/LinearTests.lean)では、割り込み処理がローカル変数を変更し、さらに演算用スタックにある `1` を `nil` に変更した。`&.` の除去により呼び出しが 0 回から 1 回に変わった。`protect` でスタックだけ復元すると、ローカル変数が変わっても両方 1 回になった。これは任意の割り込み処理を許すモデルでの例で、実際の MRI がこのようにスタックを書き換えたという観測ではない。

### MRI での照合

[計測用 MRI の作成手順](lean-flow.md#照合の再現)で作った `miniruby` を使った。次の検査は固定した例だけを実行する。

```sh
ruby tool/flow_check/mri/guard_paths.rb "$probe/miniruby"
```

[12 通りの式](../tool/flow_check/mri/guard_paths.rb)、3 入力、前後 2 版、専用命令の有無、割り込みを注入しない場合と 1・2 回目の分岐確認で注入する場合で 432 実行。採用例の 7 式は、確認位置の入力、戻り値、例外と記録が対応した。`false` を積んだ `jump` では `false` を直接観測した。実際の OS シグナルは使わず、計測用の処理から `Interrupt` を送出した。

保留した 5 式では、割り込みを注入せず、片側が `nil` の合流 2 式、ブロックでの代入、`Binding#local_variable_set`、`retry` 時の再代入を確認した。いずれも `nil` に対する `&.to_s` から `.to_s` への変更で結果が `nil` から `""` になった。`retry` のケースでは `again` の呼び出し 2 回を記録した。例外処理表を含む変更はこの検査の対象外で、再開後も最初の事実が保たれるとは仮定しない。

### 既存の採否との照合

工程 1 の `4f8b3c7` と同じ入力、設定で修正前後の組ごとに判定を照合した。左は宣言なし、右は工程 1 と同じ本体 160 個、拡張 193 個の宣言を使用。両設定とも採否、判定に使った規則に変化はなかった。[宣言](spec-entries.ja.md#160-宣言の再現手順)はこの測定で選んだもので、利用を推奨する範囲を示すものではない。

| 抽出元 | `-a` 採用数と母数 | `-A` 採用数と母数 | 両設定を合わせた実時間 |
| --- | ---: | ---: | ---: |
| 本体 | 3,404 → 4,229 / 6,885 | 3,500 → 5,086 / 10,231 | 72.4 秒 |
| Rails | 0 → 202 / 652 | 0 → 204 / 1,581 | 17.2 秒 |
| RSpec | 79 → 79 / 401 | 79 → 79 / 475 | 8.6 秒 |

`--assume=preserved-stack` だけを指定した場合も追加採用は両モードで 0 組（本体 22.2 秒、Rails 5.0 秒、RSpec 4.1 秒）。固定した代入・分岐の例で確認した効果はこの標本には現れなかった。工程 0 の 62 例も再実行し、従来の観測と判定が再現した。

[標準ライブラリ 35 ファイル](branch-polls.ja.md#条件を省いた呼び出しを元の版と比べる)で `rubocop -a` 後の同じ入力に `--lean --sources=iseq,flow,guards -j1`、同じ 66 宣言を使った。`--commit=all` の 325 件の判定はすべて一致。いずれも 5 周、変更 18 ファイル、同じ Git ツリー `ba7bb3f11beee0f323907efa843f10892817456a` になった。

| 検査器 | `--commit=all` | `--verify=all` |
| --- | ---: | ---: |
| 工程 1 | 249.50 秒 | 4.27 秒 |
| 工程 2 | 211.18 秒 | 5.56 秒 |
| 工程 2 に `preserved-stack` を追加 | 246.15 秒 | 5.45 秒 |

工程 2 の 66 宣言で `--commit=cop` も別の作業ツリーで実行した。20 コミットの作成に 200.28 秒、`--verify=cop` で全親子の再検査に 11.28 秒。325 件の判定と最終ツリーは `--commit=all` と一致した。他の検査も並行しており、実時間は処理量の目安。変更による速度差の推定には使わない。

計測用 MRI と IBF の照合は 35 入力（2,316 本体、51,626 命令）とコーパス 2,466 入力（92,751 本体、1,846,730 命令）で一致した。

`bundle exec rake test` は 243 件、116,841 アサーション、`test/lean_*_check.rb` の 14 本は計 271 件、8,320 アサーションで失敗なし。`bundle exec rubocop` の指摘は 0 件。[CI](../.github/workflows/ci.yml) と同じ Lean のテスト、主要定理の公理の点検、50,625 グラフの総当たり検査も通った。古い実験用の入力で足りていなかった入口位置とキャッシュの項目は [e04d90d](https://github.com/hanachin/queneau/commit/e04d90d) で補った。

開発用の [SiteInventory](../tool/flow_check/experiments/SiteInventory.lean) は `lake -q exe site-inventory` で実行するようにした。両モードに現れる同一組をまとめた本体 1,586 組で、従来の `lake env lean --run` と JSON 出力がバイト単位で一致し、以前の集計の各組と使った宣言の一覧も一致した。
