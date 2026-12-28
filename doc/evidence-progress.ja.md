# 修正の根拠をたどる検証記録

[開発計画](plan.ja.md) · [完了条件と再開手順](development-cycle.ja.md) · [外部の型情報](type-evidence.ja.md) · [判定ログの読み方](explain.ja.md)

**既定の比較はそのままに、`--lean` で採用できる根拠を増やした。** たとえば、受け手を変数に代入した直後の分岐をたどれば、型の宣言なしで `&.` を `.` に変えられる場合がある。外部の型情報で採用が増えたのは、呼び出し先を特定できるように用意した例。公式 spec の断片から該当する実装を特定できた例はなかった。

| 工程 | 確認したこと |
| --- | --- |
| [0. 反例](#工程-0-既知の差を再検査する) | 62 例の観測差を再現し、観測から外した差と実行時に成立しない仮定を区別した。 |
| [1. 十分条件](#工程-1-どの呼び出しにどんな条件が要るか) | 保留した修正に必要な性質を両版の呼び出し位置に結び付けた。 |
| [2. 命令と経路](#工程-2-命令から値の性質を導く) | 代入と合流をたどり、未知の呼び出しや割り込みを挟むと使えなくなる根拠を調べた。 |
| [3. 外部の型情報](#工程-3-呼び出しごとに外部の根拠を検査する) | RBS、Spinel、TypeProf を同じ 3 例で照合し、許可を与えた場合の追加採用と費用を測った。 |
| [4. 呼び出しの省略](#工程-4-呼び出しを省ける条件を分ける) | 返り値の性質とは別に、正常終了、同じ参照、状態と割り込み確認の一致を検査した。 |
| [5. 説明と履歴](#工程-5-採用と保留を説明し履歴から再検査する) | 公式 spec の延べ 20,225 組と標準ライブラリの履歴で、説明と実際の判定を照合した。 |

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

## 工程 3 呼び出しごとに外部の根拠を検査する

出発点は [3580d68](https://github.com/hanachin/queneau/commit/3580d68142a21c476863ac7f0e37bdfbc394aded)。[使い方と適用範囲](type-evidence.ja.md#使い方と適用範囲)に受け手、署名、解析対象、許可の扱いをまとめた。ここでは何が証明でき、実際の採否がどう変わったかを示す。

### 署名から得た条件を取り除けた例

```ruby
def label
  if (who = current_user)
    run if who&.respond_to?(:name)
  end
end
```

`Lint/RedundantSafeNavigation` が `-A` で `who.respond_to?(:name)` に直した。工程 2 では `current_user` の非 `nil` 性を十分条件として得た。`() -> User` はその条件を満たす手掛かりになる。ところが、この例で値が `nil` なら呼び出しには進まない。

[命令の検査](../tool/flow_check/Facts.lean)で `dup` の正常終了直後の 2 個が同じ値であることを `Holds.copies` に加えた。`setlocal_WC_0` は一方を代入し、`branchunless` は他方を検査する。分岐を通過した場合だけ、新しいスロットの値が真だと導ける。`Fits.linked` と `Holds.write` がこの対応を証明する。未知のメソッド呼び出しや上書きを挟む例、もう一度 `current_user` を呼ぶ例にはこの根拠を適用できない。

この例は `--lean --sources=iseq,flow,guards` だけで `prism_guards` として採用できる。ユーザーの許可、署名、推論の出力は不要。`--types` を付けても内部検査で先に通るため、解析器の起動は 0 回。署名の `User` を `User?` に変えても結果は同じ。追加した 4 式を含む `mri/guard_paths.rb` の 576 実行で、受け入れる例の戻り値、呼び出し記録、例外と割り込み確認の対応を照合した。条件式の後の代入や 2 回目の呼び出しで `nil` に変わる対照例も再現した。

[探索順を変える試験](../test/lean_types_check.rb)では、まず RBS の宣言を読み、非 `nil` を示唆する場合に分岐の検査を試した。その後、署名を `User?` に変えて別ファイルに `nil` の呼び出し元を足し、外部連携を切って同じ命令列を再検査した。代入と分岐がある例は再び採用できた。直接 `current_user&.name` を呼ぶ例は両方で保留した。通常の CLI はこの探索実験の費用を避けるため、内部の検査を先に行う。

### 外部の前提が残る例

[固定したプログラム](../tool/cop_audit/type_evidence.rb)では `Session#current_user` は初期化時に渡された `@user` を返す。通常の呼び出し元は `Session.new(User.new).label`。以下の 3 入力を同じ設定で `-a` と `-A` に別々に渡し、それぞれの前後を再コンパイルした。`who` は `current_user` の戻り値。

| `label` での比較 | RuboCop 1.93.0 | 外部連携なし | 署名か推論への許可がある場合 |
| --- | --- | --- | --- |
| `return if who&.empty?` → `return if who && who.empty?` | `-a` と `-A` | 保留 | `truthy` で採用 |
| `run if current_user&.respond_to?(:name)` → `run if current_user.respond_to?(:name)` | `-A` だけ | 保留 | `non-nil` で採用 |
| 上記の代入を条件に含む例 | `-A` だけ | 内部で採用 | 内部で採用 |

最初の 2 例では RBS、Spinel、TypeProf それぞれで対象の位置を特定し、対応する許可を選ぶと `prism_scoped` で採用できた。最初の例の `-a` と `-A` は同じソース対。`-a` の 1 組は 0 組から 1 組に、`-A` の 3 組は 1 組から 3 組に増えた。3 出典の追加分は同じ組に重なる。いずれも検査の境界を確かめるために組み立てた小さな例で、実プロジェクトの採用率を推定する分母には使えない。

- 呼び出し元に `Session.new(nil).label` を追加すると両推論器は最初の 2 例を保留した。手書きの `() -> User` は変わらないため、RBS だけを信頼した検査は通る。この呼び出しでは署名への仮定が偽になっている。[別の例](type-evidence.ja.md#typeprof-で呼び出し元を変えた実験)で `current_user&.name` を `current_user.name` に変えると、MRI で `nil` が返る代わりに `NoMethodError` が発生した。
- 呼び出し元を戻し、手書きの署名だけを `() -> User?` に変えると、RBS は両方を保留した。手書きの署名を入力にしない両推論器は元の推論を返した。
- RBS と推論を同時に使い、片方が `nil` を許す場合には、指定順にかかわらず非 `nil` の根拠として採用しない。
- 同じファイルの `Session#current_user` に RBS、`Other#current_user` に TypeProf の許可を与えると、両方の修正を一緒に採用できた。片方だけの許可、または `Other.new(nil)` を使う呼び出し元を足した場合には組全体を保留した。

### インスタンスメソッドにも当てはまる宣言

配布用の gem を検査した際に、[b31b892](https://github.com/hanachin/queneau/commit/b31b8929d0ea83ecdc109047e60f0febeaf2649f) の RBS 変換で同名の候補を一つ見落とす例があった。[署名の実例](explain.ja.md#署名を参照した場合と信頼した場合)の `sig/session.rbs` だけを次の内容に置き換えた。

```rbs
class Session
  def current_user: () -> User
  def self?.current_user: () -> nil
end
```

```sh
queneau --lean --preview --explain --only Lint/RedundantSafeNavigation \
  '--trust=rbs:Session#current_user:non-nil' session.rb
```

RBS 4.2.0 のパーサーは両方の宣言を読み、いずれも `instance?` が真だった。2 行目の種類は `:instance`、3 行目は `:singleton_instance`。[変換処理](../lib/queneau/types/signatures.rb)が `:instance` だけを拾っていたため、3 行目を無視して `prism_scoped` で採用していた。これは Queneau の変換処理の問題。署名全体が正しい RBS かどうかや、実行時の戻り値についてはこの観測からは分からない。

[修正後](https://github.com/hanachin/queneau/commit/cbc6dbcfb42e84e3cac84452cbd2853b6a5b82dc)の gem では両方の候補を数え、`missing or ambiguous signature` で保留した。3 行目だけを `def self.current_user: () -> nil` に変えると、インスタンス側の宣言は 2 行目だけになり、採用した。[回帰テスト](../test/lean_types_check.rb)には、`self?.` の宣言だけの場合と、別の名前に付いた場合も含めた。

この修正を `--verify=cop` と `--verify=all` でも確かめた。`session.rb` の変更はどの履歴でも同じ。履歴に通常の宣言だけがあり、作業ツリーで `self?.` の行を足すと、両モードとも履歴を使って `prism_scoped` で採用し、コミット時と同じ根拠を返した。逆に、競合する 2 行が履歴にあり、作業ツリーで 3 行目を取り除くと、どちらも `missing or ambiguous signature` で検証に失敗した。終了状態は 2 で、標準出力は空だった。

### 何をどこで検査するか

[共通の判定](../lib/queneau/types/resolution.rb)は、両版の Prism ノード、メソッド定義、呼び出し形式と解析範囲を確定する。Lean の [Evidence.lean](../tool/flow_check/Evidence.lean) は、解析前に渡した許可と対象の一覧を保持する。解析結果は出典、クラス、メソッド、性質、両版の識別子、命令位置を持つ。解析器ごとの出力形式を Lean には渡さない。

- `origin` は、採用した回答が事前に許可された対象に属し、前後それぞれの版から同じ許可に対する根拠が届いたことを示す。
- `checked` と `certified` は、バイナリを読んだ実際の問い合わせ、すべての変更 ISeq と回答を結び付ける。実行モデルで対応する呼び出しが正常に戻るとき、その性質が成り立つことを前提に、観測する作用列の一致を得る。
- 実行時のディスパッチ、解析器や署名の主張が実際の戻り値に当てはまること、Ruby 側で行う変換と受け手の対応付けは証明の外に残る。型が同じでも、呼び出しを 1 回減らす根拠にはならない。

### 型解析の費用

Linux x86_64、工程 0 と同じ Ruby と Lean、RBS 4.2.0、TypeProf 0.33.2 を使用。[Spinel a04a6953](https://github.com/matz/spinel/commit/a04a69532e31c782655255b6f0ddb2e03ca7bdad) は指定された Prism 1.9.0 を展開して `make -j2 bin/spinel` で作成した。出典ごとに別プロセスで次を 3 回実行した。

```sh
checker=tool/flow_check/.lake/build/bin/flow-check
for origin in none rbs spinel typeprof; do
  bundle exec ruby tool/cop_audit/type_evidence.rb "$checker" "$origin"
done
```

初回、同じペアの再検査、呼び出し元の追加、呼び出し元を元に戻して署名の更新、の順に 3 例で 12 回比較した。個別の時間は 1 例目の比較を開始して判定が戻るまでの実時間の中央値。総時間の中央値は 3 例すべての RuboCop の修正案生成、検査器の起動と終了、外部プロセス、12 回の比較を含み、計測スクリプト自体のロードは含まない。各出典の全試行で 12 回分の判定順が一致した。

| 出典 | 初回 | 再検査 | 呼び出し元変更 | 署名更新 | 総時間 | 外部プロセス起動 | 最大 RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 連携なし | 3.1 ms | 3.1 ms | 7.0 ms | 5.9 ms | 0.52 秒 | 0 | 127.6 MiB |
| RBS | 366.8 ms | 14.6 ms | 9.3 ms | 238.9 ms | 1.15 秒 | 2 | 146.6 MiB |
| Spinel | 71.2 ms | 6.3 ms | 47.2 ms | 48.8 ms | 0.66 秒 | 13 | 139.9 MiB |
| TypeProf | 2,941.0 ms | 8.2 ms | 3,019.0 ms | 3,521.9 ms | 21.24 秒 | 24 | 182.6 MiB |

最大 RSS は `/proc` から約 10 ms 間隔で集計した本体と子孫プロセスの RSS 合計のうち、3 回を通じて観測した最大。共有ページが重複し、短いピークを逃す可能性がある。Spinel は版確認の 1 回を含む。TypeProf は CLI の推論と RBS の読み取りを別プロセスで行う。いずれも小規模な入力での参考値で、常駐サーバーの更新時間とは異なる。

署名の解析を版ごとに繰り返した初期実装は、RBS の起動 12 回、総時間の中央値 2.87 秒。署名の内容とクラス名の集合が同じ場合に宣言の読解だけを再利用し、2 回に減った。呼び出し先、許可、命令位置、入力の識別子、証明は版ごとに検査し直す。推論結果はプロジェクト全体の入力が一致する場合のみ実行中に再利用する。

### 公式 spec と標準ライブラリの再検査

工程 2 と同じ公式 spec の延べ 20,225 組を、外部連携を切り、宣言なしと測定用の 160 宣言（拡張では 193 宣言）で再検査した。`-a` と `-A` の組別の採否と規則は[前の測定](#既存の採否との照合)とすべて一致した。両設定合計で本体 70.0 秒、Rails 19.1 秒、RSpec 7.5 秒。工程 0 の 62 例も観測と判定が一致した。

[十分条件を抽出できた保留](#どれだけの保留に条件が付いたか)の延べ 15 組に、`--types=rbs`、`--types=spinel`、`--types=typeprof` を一つずつ指定した。どの断片も呼び出し元のクラスと実装の対応を確定できず、解析器を起動する前に保留した。位置を特定できた組、追加採用、外部プロセスの起動は各 0。上の固定例のようなクラス定義を足して実績に含めることはしていない。

標準ライブラリ 35 ファイルに同じ 66 宣言と `--lean --sources=iseq,flow,guards -j1` を指定した。連携なしの `--commit=all` に 180.63 秒、`--verify=all` に 4.06 秒。`--types=rbs,spinel,typeprof` を加えた `--commit=cop` に 238.42 秒、20 親子をたどる `--verify=cop` に 12.70 秒。外部プロセスの起動は 0 回で、両方とも 325 件の判定と最終ツリーが工程 2 と一致した。並行して他の試験も実行したので、モード間の速度比較には使えない。

[型の結合テスト](../test/lean_types_check.rb)では、2 つの Git モードで実際に署名を使って同じツリーを作り、作業中の署名を書き換えてから、履歴にある署名で再検査した。履歴側に `User?` を含む別の変更を作ると、作業中の署名が `User` でも再検査は失敗した。

Ruby は 251 件、116,925 アサーション、Lean との結合テストは Spinel を含め 16 本で 287 件、8,510 アサーション。RuboCop の指摘は 0 件。Lean のビルド、実験用テスト、主要定理の公理の点検、50,625 グラフの検査が成功した。計測用 MRI と IBF は工程 2 と同じ 35 入力とコーパス 2,466 入力で一致した。

## 工程 4 呼び出しを省ける条件を分ける

出発点は [a1e72a2](https://github.com/hanachin/queneau/commit/a1e72a2919f915b72e6d09959424f2f6d50086c7)。RuboCop 1.93.0 の `NewCops: enable` で次の修正を再現した。

| 対象 | 修正前 | 修正後 | 提案されたモード |
| --- | --- | --- | --- |
| `Style/SafeNavigation` | `current_user && current_user.name` | `current_user&.name` | `-A` |
| `Lint/RedundantTypeConversion` | `'abc'.to_s` | `'abc'` | `-a` と `-A` |

### 型以外に何が必要か

最初の式で `current_user` が `nil` を返せば、どちらも `nil` で終わる。`false` を返せば、修正後だけが `false.name` を呼ぶ。真と扱う値を返せば、元の式だけがもう一度 `current_user` を呼ぶ。

正常に戻るとき `false` にならないという条件と、読み直しを省けるという条件を分けた。`--lean --sources=iseq,flow,guards` に次の宣言を加え、[同じ修正](../test/lean_omission_check.rb)を検査した。例外処理のないメソッドと、`rescue Interrupt`、`ensure` を含むメソッドで同じ結果になった。

| 与えた前提 | 採否 | 残った条件 |
| --- | --- | --- |
| 宣言なし | 保留 | 最初の戻り値と 2 回目の呼び出し |
| `truthy:current_user` | 保留 | 2 回目の呼び出し |
| `unobserved-repeat:current_user` | 保留 | `false` を除けない |
| `non-nil:current_user,unobserved-repeat:current_user` | 保留 | `false` を除けない |
| `non-false:current_user,unobserved-repeat:current_user` | 採用 | 使用した 2 宣言に依存する |
| `non-false:current_user,pure:current_user` | 採用 | 初回の正常な戻りでも状態を変えないという、より強い前提を使う |

`--trust=rbs:Session#current_user:truthy` だけでは、署名が `() -> User` でも呼び出し回数の変更は通らない。`--trust` が補えるのは[工程 3](#工程-3-呼び出しごとに外部の根拠を検査する)で扱った、呼び出しが両版に残る場合の性質に限る。この例に対して外部の署名と読み直しの宣言を組み合わせる検査は実装していない。

### 同時に成立する実行

[CallOmission.lean](../tool/flow_check/CallOmission.lean) の `complete` と `repeat_iff` で、[既存の読み直しの規則](../tool/flow_check/BodyReads.lean)が求める一致を次の 4 条件に分解した。

1. 2 回目が正常に戻る。
2. 積む値が最初の値と一致する。オブジェクトなら同じ参照を返す。
3. 返した値以外のスタック、ローカル変数、`self`、外部状態が一致する。外部状態には観測対象にした書き込みと作用の順序を含める。
4. 観測する割り込み確認の履歴が一致する。

`cache` は初回の計算の直後に同じ受け手でキャッシュを引けるモデルからこれらを導く。`nil` のときには読み直しを要求しない。`absent` は与えていない条件を、`violated` は実行結果が満たさない条件を返す。開発用の検査では、成立する実行から条件の記録だけを 1 個ずつ外すと、外したものが 1 個だけ不足した。CLI の `unobserved-repeat:` は 4 個をまとめて要求する。個別に免除する指定はない。

[実行例](../tool/flow_check/experiments/OmissionCheck.lean)では、同じ `def label = ...` を MRI でコンパイルした 2 本の IBF を `witness` に渡した。命令位置は専用命令を無効にした場合のワード単位。`demonstrated` はこの検査の成功から、対象が実際に選択された読み直し区間であること、実行に必要な前提、両版の到達と終了、[実行全体の一致](../tool/flow_check/BodyStack.lean)を導く。

- 両方がメソッドの位置 0 から入り、位置 1 の初回の呼び出しで `fill` を記録し、参照 31 を得た。
- `branchunless` と `branchnil` がともに位置 5 を通過した。元の側は位置 9 でキャッシュを読み直した。修正前は 7 ステップ後の位置 12、修正後は 4 ステップ後の位置 7 で、同じ参照を積んだまま `name` に到達した。
- `name` を記録し、`leave` の割り込み確認を経て、9 ステップと 6 ステップで `41` を返した。合流位置、到達時刻、参照、終了時の履歴のいずれかを変えると実行の検査に失敗した。

この具体例の到達確認は有限。`Agreement` 自体にはステップ数の上限はない。両者に同じ実行モデルを使った。宣言を与えても実際の Ruby のメソッドがそのように動くことは証明しない。

### 実行時に条件を一つ変える

[計測用 MRI](../tool/flow_check/mri/omission.rb) で正常例 4 種と対照例 5 種に、2 版、専用命令の有無、分岐での割り込みの有無を掛けて 72 回実行した。専用命令なしでは呼び出し元の各命令の位置とスタック、分岐で確認する値、結果、記録を Lean のモデルと照合した。専用命令ありでは分岐の値、結果、記録を照合した。初回の例外、`name` の例外、`nil` での分岐とその割り込みは両版で一致した。

| 変えた条件 | 修正前 | 修正後 |
| --- | --- | --- |
| 初回に `false` を返す | `false` | `NoMethodError` |
| 同じクラスの別の人を返す | `42` | `41` |
| 2 回目に記録を追加する | `41`、`fill,write,name` | `41`、`fill,name` |
| 2 回目に例外を投げる | `ArgumentError` | `41` |
| `@cached ||= load_user` のキャッシュに当たった分岐で割り込みを確認する | 確認 1 回、注入すると `Interrupt` | 確認 0 回、`41` |

最後の行は注入しなければともに `41` と `fill,name` だった。呼び出しを一つの操作として扱うモデルからは、呼び先の内部の確認は見えない。そこで対照用に呼び先も計測し、この追加分を独立した記録として照合した。実際の OS シグナルやスレッド間の全スケジュールは扱っていない。

### 文字列を返す契約と変換を省く契約

`x.to_s&.strip` → `x.to_s.strip` は呼び出しが残るため、`non-nil:to_s` で通る。`'abc'.to_s` → `'abc'` は `truthy:to_s` でも通らず、`string-conversion` を指定すると通る。`x.to_s` → `x` はその指定でも保留する。

`identity_iff` は、厳密な String がリテラルから積まれるという前提の下で、変換を省ける条件を上の 4 条件に分解する。`reference_is_insufficient` は、変換後も参照を返しながら別の参照を積む具体的な反例を構成する。`Returns` と `Identity` は [StringConversion.lean](../tool/flow_check/StringConversion.lean) の規則。

[別プロセスの MRI](../tool/flow_check/mri/conversion_omission.rb) で `# frozen_string_literal: true` のメソッドを使い、標準の `String#to_s` と 4 通りの差し替えを 40 回照合した。`dup.freeze` を返すと、両方とも `"abc"` で凍結済みでも、同じ凍結リテラルに対する `equal?` が `false` から `true` に変わった。記録を残す、例外を送出する、分岐で割り込みを入れる場合にも元の版だけで差を観測した。これは許可した組み込みの契約を実行環境が破る例。

### 再現と回帰検査

[計測用 MRI のビルド](lean-flow.md#照合の再現)で作った `tmp` を使う。リポジトリのルートから次を実行した。

```sh
(
  cd tool/flow_check
  lake build flow-check omission-check
  lake env lean Axioms.lean
  ruby mri/omission.rb "$tmp/ruby/miniruby"
  ruby mri/conversion_omission.rb "$tmp/ruby/miniruby"
)
bundle exec ruby test/lean_omission_check.rb
```

`Style/SafeNavigation` を単独で指定したプロジェクトで `--commit=cop` と `--commit=all` のツリーが一致し、対応する `--verify` で成功した。2 宣言のどちらかを外すと両方の再検査で失敗した。

採用規則は変えていない。固定した 62 例、[公式 spec](#既存の採否との照合)の延べ 20,225 組、`-a` と `-A`、宣言なしと同じ測定用の宣言ありの記録は工程 3 と組ごとに一致した。公式 spec の再検査は両設定合わせて本体 92.0 秒、Rails 30.5 秒、RSpec 13.3 秒。ほかの試験も同時に実行している。

Ruby は 251 件、116,925 アサーション、Lean との結合テストは 17 本、291 件、8,596 アサーションで失敗なし。RuboCop は 200 ファイルで指摘なし。CI と同じ Lean のビルドとテスト、主要定理の公理の点検、50,625 グラフの総当たりを実施した。計測用 MRI の実行試験、35 入力とコーパス 2,466 入力の IBF 照合も通った。

## 工程 5 採用と保留を説明し履歴から再検査する

出発点は [3093c9b](https://github.com/hanachin/queneau/commit/3093c9bccb59deb2255367fc16f11ff3b8726f14)。[2963905](https://github.com/hanachin/queneau/commit/296390573e79e00b602ba5f97c3ec75031e7b39d) で `--explain` を追加した。[使い方と実例](explain.ja.md)に、同じ呼び出しに署名を参照した場合、信頼した場合、型だけでは足りない場合を収録した。工程 0 と同じ環境で検査した。

### 採用に使った根拠

[比較ごとの記録](../lib/queneau/explanation.rb)には、入力の識別子、判定、実際に一致した方法または保留理由が残る。部分採用では、採用した版を順に記録し、最後に残った案全体を保留した理由を付ける。採用した候補を選ぶ途中で試したすべての組み合わせを列挙する機能はない。

- `x&.name if x` は分岐を通ったときの `x` の性質を、命令位置と経路で説明できた。型の情報源を指定しても、この場合は問い合わせなかった。
- `current_user&.name` は、両方の版で同じ許可を確認したときのみ `scoped` と表示した。RBS の署名と推論ツールの回答を区別し、使用した許可、版、対象の命令位置を記録した。別の呼び出しに適用できる許可や古い版の回答では通らなかった。
- `current_user && current_user.name` を `current_user&.name` に変えるときは、`non-false:current_user` と `unobserved-repeat:current_user` を加えれば通ることを保留のまま確認した。`hypothesis` は両版全体がその組で通った場合に表示する。検査器に渡す宣言には加えない。
- `x.has_key?(:id)` を `x.key?(:id)` に変えるときに `hash-key-alias,boolean-negation` を指定すると、`hash-key-alias` だけで再検査に成功した。ログにはこの 1 個だけが残った。

[補足の問い合わせ](../lib/queneau/lean/report.rb)は採否を決めた後、必要なときだけ別の検査器で行う。[再検査](../lib/queneau/lean/replay.rb)には採用した IBF、コンパイル設定、規則を使う。宣言を減らすたびに実際の比較を行い、最後に表示する組でも検査に通ることを確かめる。`__LINE__` の位置が変わり、二通りの行番号で検査したときは、同じ宣言の組が両方で通ることを要求する。複数ある十分条件の一つを示す。すべての宣言の中で最小であることや実行時の成立は保証しない。

[Site.Details.checked](../tool/flow_check/SiteDetails.lean) は対象の箇所を報告できたときに、同じ宣言で両方の IBF を検査する処理が成功していることを示す。[Differences.earliest と different](../tool/flow_check/Differences.lean) は、正規化した結果が異なり、レコード番号を報告した場合はそこが最初の不一致であることを示す。命令を復号できれば位置も表示する。命令列の差だけから振る舞いの差は導けない。Ruby での整形や各 JSON フィールドの正しさまでを証明する定理ではない。

### 公式 spec で表示と採否を照合する

[工程 2 と同じ入力と宣言](#既存の採否との照合)を使った。[抽出と再検査の手順](../tool/cop_audit/README.md#説明に出た宣言だけで再検査する)の `assumptions.rb` で各組を宣言なしと宣言ありの両方で比較した。`-a` と `-A` に現れる同じ組は両方に数えた。採用数は宣言なしから本体 160 個、拡張 193 個の宣言を与えた場合への変化。時間は各行の二つのモード、二つの宣言設定の合計。

| 抽出元 | `-a` 採用数と母数 | `-A` 採用数と母数 | 説明なし | `--explain` |
| --- | ---: | ---: | ---: | ---: |
| 本体 | 3,404 → 4,229 / 6,885 | 3,500 → 5,086 / 10,231 | 213.95 秒 | 242.75 秒 |
| Rails | 0 → 202 / 652 | 0 → 204 / 1,581 | 40.23 秒 | 49.55 秒 |
| RSpec | 79 → 79 / 401 | 79 → 79 / 475 | 23.31 秒 | 33.83 秒 |

延べ 20,225 組で、説明ありの JSONL から `explanation` を除くと説明なしの出力とバイト単位で一致した。両設定の採否と規則は工程 0 の測定とも組ごとに一致した。宣言なしで保留した組のうち、[工程 1 で十分条件を取り出した 15 組](#どれだけの保留に条件が付いたか)に加えて、本体の `-A` の 8 組で読み直しを省く仮説を示せた。いずれも表示だけで採否は変わらなかった。

宣言で追加採用した延べ 2,817 組で、命令位置ごとに挙げた宣言の和集合が `proof.assume` と一致した。1 個で通ったのは 870 組、2 個は 1,166 組、3 個は 548 組、4 個は 213 組、5 個は 20 組。[再検査用のツール](../tool/cop_audit/recheck_explanations.rb)で入力の識別子を照合し、表示した 272 通りの宣言の組ごとに検査器を起動し直した。61.54 秒で全 2,817 組が同じ規則で通った。これらは既に宣言で採用できた組。説明の追加による新たな採用は 0 組。

### 標準ライブラリのコミットと履歴

[履歴を照合する手順](../tool/cop_audit/README.md#コミット時と履歴の説明を比べる)で、`rubocop -a` 後の 35 ファイルを使った。入力の Git ツリーは `ec37ad9861b2d1080bf618978057e7048badf0f0`。比較条件は `--lean --sources=iseq,flow,guards -j1` と[測定用の 66 宣言](../tool/cop_audit/stdlib-assumptions.txt)。Git の著者と日時を固定し、4 個の独立した作業ツリーで試した。

- 3 ファイルは文字コードで対象外。5 周で収束し、20 ステップ、変更 18 ファイル。[以前の測定](branch-polls.ja.md#条件を省いた呼び出しを元の版と比べる)と同じ `ba7bb3f11beee0f323907efa843f10892817456a` になった。元の 347 件のうち採用 274 件、重複で消えた 2 件、残った 71 件に対応する。これには[実際の入力で崩れる前提](stdlib-observations.ja.md)も含まれる。
- 判定 325 件の内訳は全体を採用 65 件、一部採用 9 件、保留 251 件。1 ファイルの 1 Cop に複数の比較があるため、`decision.explanation` には延べ 357 件が並ぶ。採用 97 件は命令列の一致 38 件と宣言による 59 件。保留 260 件は入力条件で止まった 100 件と、両版の差を報告し、十分条件までは構成できなかった 160 件。
- `--commit=cop` の各 `step` の説明は、20 コミットをたどる `--verify=cop` の説明と逆順で一致。延べ 74 ファイルのうち命令列の一致 34 件、宣言による採用 40 件。`--commit=all` の `complete` の説明は `--verify=all` と一致し、命令列の一致 5 ファイル、宣言による採用 13 ファイル。20 コミットの両端を直接 `--verify=all` で比較してもこの 18 ファイルと同じ説明になった。
- 両モードで使用した宣言の和集合は 65 個。`literal-interpolation` を外しても、残りを同じ順序で指定すれば、履歴の検証で設定一覧以外の出力が一致した。さらに `non-false:local:now` を外すと、どちらも `lib/time.rb` で `verification_failed` を記録し、終了コード 2 で止まった。

| モード | 説明なしで作成 | `--explain` で作成 | 説明なしで検証 | `--explain` で検証 |
| --- | ---: | ---: | ---: | ---: |
| `all` | 199.27 秒 | 282.23 秒 | 5.46 秒 | 19.80 秒 |
| `cop` | 213.09 秒 | 240.02 秒 | 11.52 秒 | 32.64 秒 |

同じモード内で `explanation` を取り除くと、コミット ID を含む作成と検証の JSONL がそれぞれ一致した。`all` の作成時の出力は 64,233 バイトから 385,176 バイトに増えた。説明の取得には、宣言を減らして同じ条件付き証明をやり直す時間も含まれる。公式 spec と標準ライブラリの測定中にはほかの試験も実行した。いずれもこの環境での実時間の一例。

配布物から入力を作り直して `-j2` で全 4 通りを再実行した。`-j1` のときと作成・検証のログ計 8 本がバイト単位で一致した。`rubocop -a` と 20 コミットの両端の再検査も含めて 17 分 41 秒だった。

### 表示した宣言を一つずつ外す

履歴の説明に残った 65 個を元の順序のまま使うと `--verify=all` と `--verify=cop` の両方が成功した。[再検査](../tool/cop_audit/withhold.rb)では毎回ここに戻してから一つずつ外した。61 個は単独で外せた。残る 4 個はその宣言だけを外すとコマンドの指定自体が無効になる。以下の単位で外し、検査に入れる状態で比較した。

| 外した宣言 | 一緒に外した宣言 | 合計 |
| --- | --- | ---: |
| `exception-construction` | `exception:` で指定した例外クラス | 7 |
| `numeric-predicates` | `number:` で指定した値 | 12 |
| `string-concatenation` | `string:` と `utf8:` で指定した値 | 14 |
| `unobserved-branch-polls` | `nil-result:` で指定した 2 個の呼び出し | 3 |

61 個の単独除外も 4 組のまとめた除外も、両モードで全件が命令列の検査で止まった。最後の組を外すと、両端の直接比較は `lib/fileutils.rb`、親子での比較は `lib/time.rb` で最初に止まった。これは固定した宣言と履歴に対する検査結果。宣言を置き換える、別の修正を選ぶ、比較の設定を変えるなど、ほかの方法で同じ結果を得られるかは調べていない。

### 同じ履歴で複数の根拠を使う

[4 ファイルを使った結合テスト](../test/lean_types_check.rb)では、`Lint/RedundantSafeNavigation` が提案した 3 ファイルの修正を同時に採用した。`Guarded` は代入と分岐、`Session` は RBS、`Other` は推論を使った。続いて `Keys` で `hash-key-alias` を使う変更、`Session` で命令列の一致する文字列引用符の変更を採用した。

個々の案を試すときは 1 ファイルの変更だけが解析対象に入る。3 ファイルの修正をまとめたとき、両方の型の検査が使った変更後の `contexts` は個別の案と異なり、互いには一致した。最後の版を初版と直接比較すると、また異なる `contexts` が得られた。各検査で比較するツリーから根拠を取り直している。

作業ツリーの署名を `User?` に変え、`Other.new(nil)` を含む未追跡のファイルを加えても、3 コミットの親子の検査と、両端の検査はそれぞれ記録と一致。TypeProf と Spinel を一つずつ指定しても、最終ツリーは 1 コミットにまとめた場合と同じだった。これに対して履歴の署名に `User?` がある場合は、作業ツリーの署名が `User` でも保留し、失敗の説明に新しい解析対象が現れた。

### 説明と再検証の再現手順

```sh
checker=tool/flow_check/.lake/build/bin/flow-check
(cd tool/flow_check && lake build flow-check && lake env lean Axioms.lean)
bundle exec ruby test/explanation_test.rb
bundle exec ruby test/lean_explanation_check.rb
bundle exec ruby test/lean_types_check.rb
bundle exec ruby tool/cop_audit/counterexamples.rb --observe --check-explanations "$checker"
```

最後の行は[工程 0 の固定例](#工程-0-既知の差を再検査する)のコードを実行する。`--check-explanations` は各設定を `-j1` と `-j2`、説明の有無の 4 通りで照合する。62 例で、既定と Lean の各 62 回、追加宣言の 26 回、対照設定の 11 回、計 161 判定を各 4 通りで再現した。修正後のソースと補足を除いたログが一致し、並列数を変えても説明は一致した。観測差も工程 0 のままだった。

[型の検査](type-evidence.ja.md#どの情報を使うか)では RBS、TypeProf を使用する。Spinel の指定版を `PATH` に入れて `QUENEAU_TEST_SPINEL=1` を設定すると、Spinel の実行も含められる。別プロセスの説明用検査器が不正な応答を返す例、別の入力の説明や宣言を混ぜる例、片方の行番号でだけ比較が失敗する例も検査した。

### 受け手をいつ読むかで採否が分かれる例

工程 2 で保留した `if x; audit; x&.name; end` に近い形を、`--explain` で再検査した。次の `audit` は `f` のローカル変数 `x` を `nil` に書き換えて、シンボル `:itself` を返す。

```ruby
class Receiver
  def remember(scope)
    @env = scope
  end

  def audit
    @env.local_variable_set(:x, nil)
    :itself
  end

  def f(x)
    remember(binding)
    if x
      name = audit
      return 42 if x&.respond_to?(name)
    end
    0
  end
end

p Receiver.new.f(true)
```

もう一つの例では `if x` の内側の 2 行を `return 42 if x&.respond_to?(audit)` に変えた。両例を独立に `--only Lint/RedundantSafeNavigation` で調べた。RuboCop 1.93.0 はどちらも `correction.safe: false` と報告し、`-a` では残し、`-A` では `&.` を `.` に変えた。表はそれぞれの例の中で `&.` の除去だけを比較した結果。

| 呼び出しの形 | `f(true)` 修正前 | 修正後 | `--lean --sources=iseq,flow,guards` |
| --- | ---: | ---: | --- |
| `name = audit` の後で `x&.respond_to?(name)` | 0 | 42 | 保留 |
| `x&.respond_to?(audit)` | 42 | 42 | `prism_guards` で採用 |

最初の例で `x` を読み直すと `nil` になっている。修正前は呼び出しを飛ばすが、修正後は `nil.respond_to?(:itself)` が真を返す。2 例目は `audit` を呼ぶ前に受け手を読み、`&.` が `nil` を検査する。`proof.paths` は位置 9 の `branchunless` を通過し、位置 11 で同じ変数を読み、位置 13 のスタック上の値が真だと示した。呼び出し後も変数が変わらないという仮定は使っていない。

[計測用 MRI の入力](../tool/flow_check/mri/guard_paths.rb)にこの 2 例を追加した。3 入力、修正前後、専用命令の有無、注入なしと 1・2 回目の確認時の割り込みで計 72 実行。`true` を渡した最初の例では、`audit` の後の分岐による割り込み確認が 2 回から 0 回になった。1 回目と 2 回目のどちらに注入しても修正前だけ `Interrupt` になった。2 例目では戻り値、呼び出しの記録と割り込み確認が両版で一致した。

```sh
ruby tool/flow_check/mri/guard_paths.rb "$tmp/ruby/miniruby"
bundle exec ruby test/lean_guard_paths_check.rb
```

[計測用 MRI のビルド](lean-flow.md#照合の再現)の `tmp` を使用。分岐の検査は全 18 式、648 実行。`audit { x = nil; :itself }` のように書き換えをブロック内に移し、`audit` がそのブロックを実行する場合も試した。引数内の呼び出しの例で `true`、`false`、`nil` の結果は両版で `[42, 0, 0]` だったが、呼び出しにブロックが付くため現状の検査では保留する。この有限の観測だけでは採用条件を広げられない。

### 分岐と代入を組み合わせた検査

[再現ツールと集計手順](../tool/cop_audit/README.md#分岐と代入を組み合わせて検査する)で、分岐条件 8 通り、途中の代入や呼び出し 9 通り、受け手 8 通り、呼び出し 3 通りの 1,728 組を生成した。条件式として使う例では `--only Lint/RedundantSafeNavigation` を指定して両モードを元の版から実行した。RuboCop 1.93.0 の `-a` が変更したのは 0 組、`-A` が変更したのは `&.respond_to?(audit)` を含む 576 組。値を返す例では全組で `&.` を `.` に変えた。こちらの変更は人為的に用意した。

| 式の使い方 | 比較した組数 | 追加宣言なしで採用 | `preserved-stack` を許して採用 | 両設定で保留 | 実行差を観測 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 条件式。`-A` の修正のみ | 576 | 128 | 200 | 376 | 262 |
| 式の値を返す。全組 | 1,728 | 384 | 600 | 1,128 | 786 |

採用数は累計。追加宣言なしではすべて `prism_guards` で通り、[割り込みから正常に戻るときのスタックの保存](#割り込み確認を残す理由)を仮定すると、条件式で 72 組、値を返す式で 216 組増えた。これは生成した組み合わせに対する結果で、プロジェクトでの採用率を推定する資料には使えない。

各組で `x` と `y` に `true`、`false`、`nil`、`42` を渡した。`audit` は呼び出し時の両変数を記録する。その後の動作を 6 通りに変えた。変数を更新しない場合、`x` だけ、`y` だけ、または両方を `nil` にする場合、`ArgumentError` または `Interrupt` を送出する場合。正常時の返り値は `:itself`。1 組あたり 96 入力で、戻り値、例外のクラス、呼び出しの記録と終了時のローカル変数を比較した。ここでの `Interrupt` はメソッドが送出する例外。分岐命令への割り込み注入は[計測用 MRI](#mri-での照合)で別に試した。

工程 0 と同じ環境で生成から照合まで 73.22 秒。2,304 組の修正前後を [assumptions.rb](../tool/cop_audit/assumptions.rb) にも渡した。追加宣言の有無でどの規則が通ったかが組ごとに一致した。

実行差はすべて両設定で保留した組にあった。例として番号 5 の条件式は `if x` の中で `return 42 if y&.respond_to?(audit)` を実行する。`x = true`、`y = nil` では、修正前は `audit` を呼ばずに 0 を返した。修正後は `audit` を呼び、`nil.respond_to?(:itself)` が真になるため 42 を返した。差が出なかった保留例については、別の入力でも差がないとは言えない。

## 完了時の確認

[工程 5 の実装](https://github.com/hanachin/queneau/commit/296390573e79e00b602ba5f97c3ec75031e7b39d)に、[受け手を読む順序の回帰テスト](https://github.com/hanachin/queneau/commit/152c3fd1223467972a03781190b0e3ce3a04fdc9)と[履歴を再現するツール](../tool/cop_audit/README.md#コミット時と履歴の説明を比べる)を加えた。配布用の gem の検査で見つかった [RBS の変換](#インスタンスメソッドにも当てはまる宣言)は工程 3 に戻って修正した。以下は工程 0 と同じ環境での結果。

| 検査 | 結果 |
| --- | --- |
| `bundle exec rake test` | 257 テスト、117,027 アサーション。失敗、エラー、スキップは 0。 |
| `bundle exec rubocop` | 208 ファイル、指摘 0 件。 |
| [CI の Lean ビルドと定理の検査](../.github/workflows/ci.yml) | 463 ジョブのビルドに成功。確認した定理の公理依存は `propext`、`Classical.choice`、`Quot.sound` の範囲で、`sorryAx` はなかった。 |
| `test/lean_*_check.rb` 全 18 ファイル | RBS、Spinel、TypeProf を含む 308 テスト、9,006 アサーション。失敗、エラー、スキップは 0。 |
| [有限グラフの照合](../tool/flow_check/exhaustive.rb) | グラフ 50,625 組、関係 405,000 通りを照合した。 |
| [計測用 MRI での照合](lean-flow.md#照合の再現) | 分岐 648 実行を含む `mri/test.sh` が成功。IBF と内部表現の照合は標準ライブラリ 35 入力とコーパス 2,466 入力で一致。 |

配布用の gem も別ディレクトリにインストールし、空のキャッシュから Lean 検査器をビルドした。`--preview --explain` で、署名を信頼した場合の採用、信頼しない場合の保留、呼び出しを省く条件の候補を確認した。

RBS の変換を修正した後、[公式 spec の全入力](#公式-spec-で表示と採否を照合する)を空の作業ディレクトリで 1 組ずつ比較し直した。宣言なしと測定用の宣言ありの両方で `--types=rbs` 相当の設定を加え、`--trust` は指定していない。本体 17,116 組、Rails 2,233 組、RSpec 876 組の各 JSONL が修正前の型連携なしの結果と一致した。型の解析プロセスは 0 回。所要時間は順に 256.37 秒、49.41 秒、15.32 秒。同時にビルドとテストも実行していたため、速度の比較には使えない。十分条件のあった 15 組は 3 出典を個別に試して、全 45 回とも前の結果と一致した。

[標準ライブラリの履歴](#標準ライブラリのコミットと履歴)でも `--types=rbs -j2` で再検査した。`cop` の 20 組と `all` の 1 組で、型連携の設定を除く検証ログが修正前と一致した。外部の根拠を採用した場合の差は[署名のある履歴](#インスタンスメソッドにも当てはまる宣言)で検査した。

ここで扱った実行例や有限グラフの照合は、モデルと実装のずれを探す検査。定理が保証する観測の範囲と、外部の契約を仮定する箇所は、[実行意味論](semantics.ja.md)と[型情報の扱い](type-evidence.ja.md)に記した。
