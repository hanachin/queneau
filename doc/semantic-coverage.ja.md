# 標準ライブラリで実行の一致をどこまで示せるか

[意味論の設計と次の課題](semantics.ja.md) · [234 件の測定条件](aliases-and-slices.ja.md#234-件を-1-コミットで検証) · [例外生成の合成](composition.ja.md)

その後、[整数の比較まで含めた測定](integer-order.ja.md#標準ライブラリでの試行)では 347 件中 266 件を採用しました。[RuboCop 本体と拡張の spec](spec-entries.ja.md)については、修正ごとに使った前提を調べています。

**最初の測定では `--lean` と測定用の前提を使い、標準ライブラリの Unsafe 候補 347 件中 233 件が通りました。** その変更を 1 コミットにまとめて比較すると、18 ファイルのうち 6 ファイルは正規化した ISeq が一致しました。残り 12 ファイルでは、変更区間ごとに規則を適用しています。これらのファイルで変更された 76 本すべてを、[各区間の前提から入口以降の実行の一致を導く定理](whole-iseq.ja.md)で検査しました。

## 同じ条件で修正と検証を行う

初回は Queneau `29f09a8`、MRI 4.1.0preview2（`30054fe83a`、Prism 2.1.0）、RuboCop 1.93.0、Lean 4.24.0、Linux x86_64 で測定しました。`lib/*.rb` 35 ファイルのうち、US-ASCII 指定の 3 ファイルを除く 32 ファイルを集計しました。起点は `rubocop -a` が収束した状態です。

| 比較の設定 | 採用した Unsafe | 収束後の Unsafe | 同じ設定での `--verify=all` |
| --- | ---: | ---: | ---: |
| [既定の比較と測定用の前提](aliases-and-slices.ja.md) | 234 | 111 | 18 ファイルすべて通過 |
| 同じ前提を指定し、修正時から `--lean` を使用 | 233 | 112 | 18 ファイルすべて通過 |

両方とも、同じ式に対する別提案 2 件が消えました。これを採用数から除いています。測定用の前提には例外クラス名や変数名の宣言も含みます。[実際には前提が崩れる入力](stdlib-observations.ja.md)があります。

二つの最終版の差は `fileutils.rb` の 1 箇所だけです。234 件の版では `Style/CommentedKeyword` により `def cd` の行末のコメントが直前の行に移り、後続の 3 箇所の `__LINE__` が変わりました。この版を `--lean` で再検証すると `line-numbers` で失敗します。初めから `--lean` を付けるとコメントが行末に残ります。以下は **233 件の版** の測定です。

## 検査が何を示すか

`--verify=all` は親コミットと最終版を直接比べます。途中の修正回数や Cop ごとの判定はここでは数えません。

| `matched_by` | ファイル数 | 検査した内容 |
| --- | ---: | --- |
| `prism_iseq` | 6 | 正規化後の ISeq が一致 |
| `prism_numeric_predicates` | 4 | 数値判定の規則 |
| `prism_endless_slice` | 1 | 末尾までの切り出しの規則 |
| `prism_string_concatenation` | 1 | 文字列生成の規則 |
| `prism_combined` | 6 | ファイル内に複数種類の規則 |

前提付きの 12 ファイルでは [`Site.binary_windows`](../tool/flow_check/SiteMeaning.lean) が、許可された規則、照合した区間、区間を置き換えた後の共通部分の対応を示します。例えば、数値判定を変える区間では、入口の状態が `Ready` の条件を満たすと局所的な結果が等しくなります。区間内に分岐のある一部の変更には[呼び出しと割り込み確認を含む検査](../tool/flow_check/SiteGuard.lean)があります。

当初の [`Composition.binary_sound`](../tool/flow_check/experiments/CompositionIBF.lean) は、他の ISeq がすべて不変であるときに、特定の文字列生成と例外生成の組を検証できました。一括検証では `resolv.rb` だけでも 37 本の ISeq が変わり、12 ファイルのどれにもこの専用検査をそのまま適用できませんでした。

[`Site.Exec.Stack.binary`](../tool/flow_check/BodyStack.lean) による再測定では、12 ファイルの 76 本すべてを、別の変更を含んだまま検証しました。先頭と省略可能引数の入口が計 86 組、終端を含む位置の対応が計 4,541 組あります。**実行時に各区間に入るたびにその条件が成立すれば**、元の命令列の入口から実行した結果が一致します。実際の入力で前提が成り立つかは別の問題です。[前提の検査と実機との照合](whole-iseq.ja.md)も行いました。再測定の入力・出力ツリーは初回と同一です。

[入口の条件を集める検査](entry-conditions.ja.md)では、12 ファイルのすべての ISeq について、区間ごとの条件を入口の値と共通の実行環境に関する条件に置き換えました。変更のない ISeq も含めて 1,535 本、入口 1,656 組が対象です。個別の条件が必要な 77 本には `resolv.rb` の `get_label` が含まれます。この本体が実行する `rescue` だけが変わっています。

## 前提付きの 76 本の ISeq

前提付きの検査に使う `specialized_instruction: false` の IBF から、[リテラル参照を揃えた後](../tool/flow_check/SiteProgram.lean)に変化した ISeq を数えました。規則の適用回数には、同じ式の内側と外側を別々に検査する場合も含みます。

| ファイル | 変更 ISeq | 規則の適用回数 | 複数回適用した ISeq | 例外処理表も省略可能引数の入口もない ISeq |
| --- | ---: | ---: | ---: | ---: |
| `bundled_gems.rb` | 1 | 1 | 0 | 0 |
| `fileutils.rb` | 9 | 10 | 1 | 8 |
| `ipaddr.rb` | 3 | 6 | 3 | 3 |
| `open-uri.rb` | 3 | 8 | 2 | 1 |
| `open3.rb` | 1 | 1 | 0 | 1 |
| `optparse.rb` | 10 | 10 | 0 | 7 |
| `pp.rb` | 1 | 1 | 0 | 1 |
| `resolv.rb` | 37 | 65 | 12 | 23 |
| `rubygems.rb` | 1 | 1 | 0 | 1 |
| `shellwords.rb` | 1 | 2 | 1 | 1 |
| `time.rb` | 8 | 10 | 2 | 6 |
| `un.rb` | 1 | 1 | 0 | 1 |
| 合計 | **76** | **116** | **21** | **53** |

- 70 本で命令列の長さがワード単位で変わりました。60 本は修正前にジャンプ先を持つ命令を含みます。この二つは 55 本で重なります。
- 21 本に複数の適用があり、うち 8 本で異なる種類の規則を使いました。`resolv.rb` の 5 本では、内側で検査した値を外側で使う箇所が計 7 箇所ありました。
- 表の右端の 53 本のうち、数値判定だけが変わったのは 10 本で、計 15 箇所です。
- 例外処理表か省略可能引数の入口を持つ 23 本の内訳は例外処理表だけがあるもの 15 本、省略可能引数の入口だけがあるもの 7 本、両方あるもの 1 本です。
- 116 回の内訳は例外生成 64、数値判定 19、文字列生成 14、戻り値に関する条件付き分岐 7、切り出し 5、特殊変数の別名 4、Hash の別名 3 です。静的な検査で適用した回数です。実行時には通らない区間も、何度も通る区間もあります。

## 複数の規則で同じバイナリを調べるとき

同じ 2 つの ISeq に複数の規則を試す場合、直前の組を 1 つだけ保存し、読み取りと変更箇所の抽出を共有します。両方のバイト列、各ヘッダーのハッシュ値、前提の一覧がすべて等しい場合に限ります。試す規則ごとに判定はやり直します。変更のない本体は、検査に成功し、使用した規則を追加しないことから、省略できます。

[`Site.Exec.Batch.dispatch_eq`](../tool/flow_check/BodyBatch.lean) は、直前の入力にかかわらず、毎回 `Site.Exec.verify` を実行したときと結果が等しいことを示します。採用した本体数、保留、読み取りエラーの内容も含みます。同じ長さとハッシュ値のまま片側のバイナリだけを壊した場合と、ハッシュ値だけを変えた場合を[実際の通信](../test/lean_flow_check.rb)でも検査しました。

[別名の前提も指定した 35 ファイルの測定](global-aliases.ja.md#再現手順)で、ビルド済みの検査器を切り替え、同じ入力に対して `-j3` で 1 回ずつ実行しました。`--commit=all` は 211.1 秒から 90.6 秒、`--verify=all` は 4.28 秒から 1.70 秒になりました。検査 6,199 回、5 周、18 ファイルの出力ツリー、各提案の採否と検証結果は同じです。環境や前提の数で時間は変わります。

## 再現手順

[一括検査の準備](aliases-and-slices.ja.md#234-件を一括で検査する)と同じ `root`、`audit`、`laws`、`BUNDLE_GEMFILE` を使います。新しい測定用リポジトリに `input` コミットを作った時点から次を実行します。

```sh
(
  set -e
  cd "$audit/repo"
  bundle exec "$root/exe/queneau" --lean --commit=all -j3 --assume="$laws"
  bundle exec "$root/exe/queneau" --lean --verify=all HEAD^..HEAD -j3 --assume="$laws"
  bundle exec rubocop --no-parallel --cache false --format json > "$audit/final.json" || test $? -eq 1
)
cd "$root"
(cd tool/flow_check && lake build flow-check composition-check)
bundle exec ruby tool/flow_check/experiments/site_inventory.rb --require-entries "$audit/repo" "$laws" > "$audit/sites.json"
jq '[.files[] | select(.path | test("/(erb|mkmf|securerandom)\\.rb$") | not)
    | .offenses[] | select(.correction.safe == false)] | length' "$audit/pass-2.json" "$audit/final.json"
jq '[.files[].bodies[]?] | {iseqs: length, applications: ([.[].rules[]] | length),
    multiple: (map(select(.rules | length > 1)) | length),
    simple_entry: (map(select((.handlers or .optional) | not)) | length)}' "$audit/sites.json"
```

[集計ツール](../tool/flow_check/experiments/site_inventory.rb)は、明示した前提で親と HEAD の Git オブジェクトを再検査します。[Lean 側](../tool/flow_check/experiments/SiteInventory.lean)では本体の `Site.Exec.check` を通した上で、元のワード位置に戻した規則、到達時に必要な宣言、例外処理の再開位置を出力します。`--require-entries` はこの集計ツールのオプションです。`prism_iseq` 以外のファイルで[全入口の条件](entry-conditions.ja.md#変更がない本体から例外ハンドラに入る場合)を列挙できなければエラーにします。この集計は Queneau の採否に影響しません。

- 入力ツリーは `ec37ad9861b2d1080bf618978057e7048badf0f0`
- 出力ツリーは `47625c6e2d1260d635302ca31c8e7b2e8c353013`
