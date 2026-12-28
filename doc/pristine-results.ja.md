# 配布時の Ruby から自動修正を検証する

[計画と完了条件](plan.ja.md#次の工程) · [入力の予備調査](field-review.ja.md) · [工程 6 から 11 の記録](proof-coverage.ja.md)

基準は [38476d9](https://github.com/hanachin/queneau/commit/38476d9fd05dc558116fe7d72898e860ee498796)。工程 12 開始時の [a145a05](https://github.com/hanachin/queneau/commit/a145a050a009c0d79346d4c7b0d53feaeb758530) まで検査器の変更はない。MRI 4.1.0preview2（`30054fe83a`、Prism 2.1.0）、RuboCop 1.93.0、Lean 4.24.0 を使った。ここで「Lean」は特に指定がなければ `--lean --sources=iseq,flow,guards` で、`--assume` や `--trust` を使わない。

## 工程 12a 実行差を再現する

[再現手順](../tool/cop_audit/README.md#配布時の-pp-と-optparse-の回帰テスト)で、[手動で確認した例](stdlib-observations.ja.md#配布時のコードから始めた追加調査)を 10 通りの検査にした。配布時の 2 ファイルを基準に、個別の指摘と同じ Cop の一括修正を区別した。テストを実行する Ruby は、実際に読み込んだファイルのパスも検査する。

| 入力 | 結果 |
| --- | --- |
| `pp.rb` の配布時とクラス定義の最初の修正 | それぞれ 36 テスト成功。`test_basic_object` だけでも成功 |
| `Style/CaseEquality` の 203 行だけ、同じ Cop の 3 件一括 | いずれも `test_basic_object` が `NoMethodError`。単独でも再現 |
| `Style/ClassAndModuleChildren` の 2 段目、同じ Cop の一括 | ファイルは同一。両方とも読み込み時に `TypeError` が起き、テストは始まらない |
| `optparse.rb` の配布時 | 通常と否定形のオプションを両方登録できた |
| `Style/ParallelAssignment` の 1488 行だけ、1490 行だけ | 前者は否定形、後者は通常の登録で `ArgumentError` |
| 同じ Cop の 13 件一括 | 両方の登録で `ArgumentError` |

既定と Lean の両方で、観測した差のある 7 組をすべて保留した。2 段目は中間版と比較し、一括版は配布時と比較した。計測用 MRI のソースツリーでも出力が一致した。CI でも同じ配布物からこの検査を実行する。
