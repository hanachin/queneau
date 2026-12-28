# 修正の根拠をたどる検証記録

[開発計画](plan.ja.md) · [完了条件と再開手順](development-cycle.ja.md) · [外部の型情報](type-evidence.ja.md)

## 工程 0　既知の差を再検査する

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
