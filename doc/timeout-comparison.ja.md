# ゼロと比較したときに読んだ整数を使う

`Timeout.timeout` の負の秒数を調べる式に、RuboCop 1.93.0 は二つの修正を提案した。どちらも `-A` の候補だった。

| 配布時の式 | Cop | 修正案 |
| --- | --- | --- |
| `0 > sec` | `Style/YodaCondition` | `sec < 0` |
| 同じ式 | `Style/NumericPredicate` | `sec.negative?` |

最初の式から `sec.negative?` まで、**`integer-order:sec` と `numeric-predicates` の 2 宣言**で検証できた。比較が成立するには、比較の時点で読んだ `sec` が整数で、比較も述語も通常の整数の演算として振る舞う必要がある。すでにこの条件を引き受けていれば、同じ値について `number:sec` も宣言する必要はない。Queneau の既定の判定は変わらない。

- [比較の基準](https://github.com/hanachin/queneau/commit/9d42b18cfc4c83752a11bc38a301505c3a2eb60f)と[検査器の変更](https://github.com/hanachin/queneau/commit/8d8d980fa79a49e8a5bc7d52a57efc1e0da866f3)
- 2026 年 12 月 30 日。MRI 4.1.0preview2（`30054fe83a`）、Prism 2.1、RuboCop 1.93.0、Lean 4.24.0。`--lean --sources=iseq,flow,guards` を使った。外部の型情報は使っていない。
- [検査の再現手順](../tool/cop_audit/README.md#timeout-のゼロ比較を検査する)

## どこから検証するか

`a` を `0 > sec`、`b` を `sec < 0`、`c` を `sec.negative?` とする。引数はそのまま読み出し、代入など別の根拠はないものとした。

| 範囲 | 2 宣言での結果 | 実際に必要だった宣言 |
| --- | --- | --- |
| `a` → `b` | 採用 | `integer-order:sec` |
| `b` → `c` | 保留 | `numeric-predicates` と `number:sec` |
| `a` → `c` | 採用 | `numeric-predicates` と `integer-order:sec` |

`b` を初版にすると、もともと整数リテラルが左にあり、順序を交換する条件が使えたという根拠が両端に残っていない。`integer-order:sec` を、同じ名前のすべての数値判定に広げることはしていない。`a` → `b` → `c` の 2 コミットを用意し、2 宣言だけで[検査](../test/lean_composed_check.rb)すると、`--verify=cop` は後半を保留し、`--verify=all` は両端を採用した。

`--explain` に出た 2 宣言だけを渡しても `a` → `c` の結果を再現できた。片方を外す、ほかの名前を指定する、別のスロットを読む、呼び出し `x.sec` や外側のスコープの変数に替えると保留した。従来の `numeric-predicates,number:sec` でも同じ両端を検証できる。二通りの根拠がどちらも使える場合は、[実際に採用した組](../test/lean_explanation_check.rb)だけを表示する。

## Lean で示した範囲

[配布時の `timeout.rb`](https://github.com/ruby/ruby/blob/30054fe83a/lib/timeout.rb#L280) で、変更したメソッドの ISeq は 7 番、局所変数のスロットは 6 番。修正前の命令位置 26〜32 と修正後の 26〜31 を照合した。右端は含まない。

| 観測 | 修正前 | 修正後 |
| --- | --- | --- |
| 整数のゼロを置く | 26 | なし |
| `sec` を読む | 27 | 26 |
| 実行する演算 | `0 > sec` | `sec.negative?` |

`order_test.producer_pc` の `[27,26]` は二つの読み出し位置。`numeric_source.pc` の `26` は入力に関する条件を確認する区間の先頭を指す。`order_test.intermediate` に出る `<` は比較の向きをそろえるために使う。両端を実行したときに `<` の呼び出しが増えることはない。

1. [`OrderedRead.components`](../tool/flow_check/SiteLaws.lean) は、現在のフレームの `getlocal_WC_0`、スロットから引いた名前、二つの許可を取り出す。比較の左右を交換した命令列が、述語に直す前の命令列と一致することも示す。
2. [`orderedRead_standard` と `orderedRead_requires`](../tool/flow_check/BodyRequirements.lean) は、整数の順序と通常の向きの数値判定から、逆向きの比較に必要な条件を導く。読み出しに至る以前の代入や引数については、既存の入口の条件を使う。実ファイルでは `timeout` の入口 0、3、6 から、先頭の引数がスロット 6 に入る。ファイル全体は 44 本の ISeq と 46 組の入口を検査した。
3. [`OrderedVisits.binary`](../tool/flow_check/experiments/OrderedVisits.lean) は、この種類の書き換えだけを含む IBF の組で、検査器の採用と実行の対応を結ぶ。両端を読み直し、検査で得た全区間を集める。`reported` は報告した各箇所が実際の検査対象であること、`visit` は実行がその箇所に来るたびに必要な条件が適用されることを示す。

最後の定理が求めるのは、**その比較まで来た回に読んだ値**と、そこでの二つの演算と実行の許可。`Read.declared` で既存の前提から導ける。`Read.selected` では実際の二つのスタックでの演算だけを条件にできる。共通部分も含めたモデルの上で、対応する入口からの作用、割り込み確認、例外を含む終了と発散の一致が従う。別の規則を混ぜたファイル全体には、この専用定理をそのまま適用していない。

実行時の入力、メソッドの解決先、比較や述語が通常の演算をすることと、MRI とモデルの対応は条件として残る。`--explain` に引数番号が出ても、その引数の型を推論できたことにはならない。

## 実行を比べた結果

配布時の `Timeout.timeout` は `sec` が `nil` かゼロなら負の検査を飛ばす。引数を読み出した直後の値と、比較に来たときの値が違う場合もある。

[計測用 MRI](../tool/flow_check/mri/timeout_probe.rb) では、スケジューラーを固定し、一つのスレッドで試した。12 入力、修正前後、専用命令の有無、割り込みを挿入しない場合と 7 か所に挿入する場合で **384 回**。専用命令を使わず割り込みを挿入しない組で実行位置、命令のオペランドと IBF を照合した。

- 9 入力の 144 組では、受け取った値、ブロックと `ensure` の記録、戻り値か例外、割り込み確認の記録が一致した。`zero?` の途中で例外が出る場合、比較の直前に `TracePoint` で `12` を `-7` に変えた場合も含む。後者は双方で `ArgumentError` になった。
- 残る 3 入力は前提を崩す対照。割り込みで先に抜けない場合に下の差を確認した。割り込み位置は先頭・比較・ジャンプに関する 3 か所と、ブロックとメソッドをそれぞれ正常に抜けるとき、例外で抜けるときの 4 か所。任意の時刻に別スレッドが割り込む挙動まで試したわけではない。

[通常の MRI](../tool/cop_audit/timeout_values.rb) では、RuboCop が作った二通りの修正案と元のファイルを別プロセスで読み込んだ。整数 513 個、`nil`、浮動小数点数 3 個、有理数 2 個と、ブロックの正常終了、`IOError`、`Interrupt` を組み合わせた。各版 1,557 回で、正常終了、`IOError`、`Interrupt` が各 261 件、負の値で `ArgumentError` が 774 件。ブロックに渡る値と `ensure` の実行順も一致した。試した浮動小数点数と有理数で結果が一致しても、整数についての証明は適用できない。

### 前提が崩れた例

| 入力や実装 | `0 > sec` | `sec < 0` | `sec.negative?` |
| --- | --- | --- | --- |
| `Complex(1, 2)` | `NoMethodError`（`>`） | `NoMethodError`（`<`） | `NoMethodError`（`negative?`） |
| `coerce` と `<` で負と判定されるオブジェクト | `ArgumentError` | `ArgumentError` | `NoMethodError`（`negative?`） |
| 整数 `-17`。この呼び出しだけ `negative?` が例外を出す | `ArgumentError` | `ArgumentError` | `RuntimeError` |
| 比較の直前に `12` を `nil` に変更 | `ArgumentError` | 未測定 | `NoMethodError`（`negative?`） |

最後の行は計測用 MRI の結果。RBS 4.2.0 の `stdlib/timeout/0/timeout.rbs` 113 行は `sec` を `Numeric?` としている。`Complex` も含むため、`integer-order:sec` をこの署名から自動で満たすことはできない。[以前の反例](held-assumptions.ja.md#実際のファイルで結果が変わった例)も引き続き成立する。

## 採用数の変化

### 配布時の `timeout.rb`

2 Cop だけで修正すると、旧版は `sec < 0` で止まり、新版は `sec.negative?` まで進んだ。どちらも同じ 2 宣言を渡した。設定で有効な全 Cop をかけた場合も旧版と新版の差はその 1 行だけだった。

| 対象 | 収束した周 | `--commit=cop` ／ `--commit=all` | `--verify=all` で通った区間 | 新しい最終ツリー |
| --- | ---: | ---: | ---: | --- |
| 2 Cop | 2 | 1 ／ 1 | 1 / 1 | `5262da77a61c98195b0bad24901eb59ace5caf91` |
| 全 Cop | 4 | 18 ／ 1 | 171 / 171 | `7b69e54b5f300baeed4097701f5d1c40d5a872bc` |

Cop 別と一括の各履歴で `--verify=cop` と `--verify=all` を実行した。最終ツリーと両端の説明が一致し、`--explain` を外しても説明以外の出力は同じだった。区間の列は Cop 別の履歴から任意の始点と終点を選び、各区間を直接 CLI で検証した数。これらの履歴では `0 > sec` を直接 `sec.negative?` に直すので、途中に `sec < 0` は現れない。

### `rubocop -a` 後の標準ライブラリ

[測定用の 66 宣言](../tool/cop_audit/stdlib-assumptions.txt)を両版で固定した。`number:sec` は含まれていない。初版は 35 ファイルに `rubocop -a` をかけた版。うち 3 ファイルは文字コードのため Queneau の検査対象外。残り 32 ファイルにあった Unsafe の 347 件を数えた。

| 判定 | 変更前 | 変更後 |
| --- | ---: | ---: |
| 1 件ずつ試す。Lean、宣言なし | 117 | 117 |
| 1 件ずつ試す。Lean、66 宣言 | 272 | **273** |
| 収束までの間に実際に採用した指摘 | 274 | 274 |
| 別の修正と重なって消えた指摘 | 2 | **3** |
| 最後まで残った指摘 | 71 | **70** |

個別判定では、`timeout.rb` 282 行の `Style/NumericPredicate` が増えた。収束させたときに **274 件が 275 件にならない** 理由は、同じ場所に出た別の指摘の扱いにある。

- 旧版では `Style/YodaCondition` を採用した。`sec < 0` でも `Style/NumericPredicate` が残った。
- 新版では `Style/NumericPredicate` を先に採用し、`Style/YodaCondition` の指摘が消えた。残る 345 件の分類は変わらなかった。
- 両版で `pp.rb` の `Style/IdenticalConditionalBranches` 2 件は、単独では保留、同時に直すと採用された。新版の採用数は `273 − 1 ＋ 2 = 274`。後から現れて採用した 34 件はこの中に含めていない。

[履歴を再現する集計](../tool/cop_audit/README.md#最初の指摘がどうなったかを調べる)で、初版の 347 件を指摘 ID、パス、位置、修正前後の SHA-256 で照合した。異なる修正前後の組も 347 組。初版から各 Cop が採用した版を再現し、各コミットの内容を確認した。名称だけで採用数を推定していない。

`-j2` で 5 周、18 ファイルを変更。Cop 別の 20 コミットと一括の 1 コミットは同じツリー `2d5c88fcc2e6521bb0b166b053e473e12af56cdb` になった。[旧版](branch-polls.ja.md#条件を省いた呼び出しを元の版と比べる)との差は `timeout.rb` の 1 行。説明の有無を含めて作成と検証に計 15 分 26 秒。インストールした gem の `--verify` でも、親子と両端で同じ検証記録を再現できた。

両形式の説明に出た宣言は 64 個。`literal-interpolation` と `number:fraction_digits` は使われなかった。64 個だけで再検証し、続いて一つずつ外した。依存する宣言も同時に外した。両形式とも 64 通りすべてで保留になり、`integer-order:sec` を外すとどちらも `timeout.rb` で止まった。

初版と 20 コミットで作れる[全 210 区間](../tool/cop_audit/README.md#履歴の途中から途中までを検査する)を、66 宣言で `--verify=all` に渡した。210 区間すべてで検証が通った。

### 配布時の Unsafe の指摘

`rubocop -a` をかける前のファイルでも、初版にある Unsafe の提案を 1 件ずつ試した。宣言の内訳は[数値の前提を外した実験](number-intervals.ja.md#指摘を一つずつ判定する)と同じ。数値の宣言を外した 29 個の組にも `numeric-predicates` と `integer-order:sec` は残る。

| 宣言 | 標準ライブラリ 349 件 | 20 gem の 678 件 | 別の 10 gem の 228 件 |
| --- | ---: | ---: | ---: |
| なし | 119 → 119 | 26 | 62 |
| 29 個 | 230 → 231 | 59 | 70 |
| 30 個 | 232 → 233 | 69 | 72 |
| 36 個 | 241 → 242 | 59 | 70 |
| 37 個 | 243 → 244 | 69 | 72 |

増えたのはどの組でも `timeout.rb` 280 行の 1 件。`-a` 後の 282 行と同じ式なので、別の成果として足していない。gem ではどの設定でも差がなかった。

全配布物の `Style/NumericPredicate` 142 件のうち、左が整数のゼロだったのは 11 件。Prism の呼び出し位置と指摘位置を照合した。37 宣言で、この 11 件は 10 → 11 件、142 件全体は 47 → 48 件。宣言なしの Lean では 0 件だった。

- [GetoptLong](ordered-predicates.ja.md) 9 件は `numeric-predicates,integer-order:length`。
- `Timeout.timeout` 1 件は `numeric-predicates,integer-order:sec`。
- `Time.apply_offset` の `0 < off` 1 件は `numeric-predicates,number:off`。同じメソッドの `off < 0` も `number:off` を使う。

## 回帰検査

- [実行した仕様例](spec-entries.ja.md)は RuboCop 1.93.0、rubocop-rails 2.38.0、rubocop-rspec 3.11.0 の `-a` と `-A` で計 20,225 行。重複を含む。各版の判定・説明の差は 0 件。[本体 62 件](safe-autocorrection.ja.md)と[拡張 16 件](extensions.ja.md)の実行記録も一致した。配布時の標準ライブラリに対する宣言なしの比較は 3,177 組中 2,277 組で、変更前と記録が一致した。
- [`pp.rb` と `optparse.rb`](mixed-frames.ja.md)の 2 ファイルで、既存の 11 宣言のまま Cop 別の 69 コミットと一括の 1 コミットが同じツリー `e504bd236b89f3e2f4e89a33cfb0a084b4743c59` になった。両端の検証と親子の検証を実行した。3 Cop に絞った 2 宣言の履歴と、[`time.rb` と Matrix](composed-methods.ja.md) の 2 Cop、1 宣言の履歴も再検証した。
- [命令と MRI の照合](lean-flow.md#照合の再現)は 2,466 入力、92,751 本の ISeq。命令、分岐と参照の検査が通った。左の数値、比較演算子、右の述語を変えた 72 通りのうち、2 宣言で通したのは左が整数ゼロで演算が対応する 3 通り。[Lean のテスト](../tool/flow_check/BodyTests.lean)では、分岐先、例外処理表、スロット、定数を変えた対照例も検査した。
- 専用の[IBF の組](../tool/flow_check/mri/timeout_pairs.rb)は実ファイルを含めて 9 組。比較 2 か所、別メソッド、`rescue` を含む例と実ファイルの 4 組を検証。別の数値の前提を要する変更を混ぜる、読み出すスロットを替える、外側の変数を読む、同名の呼び出しを使う、ゼロが右にある式から始める、の 5 組はこの専用の検査では通らなかった。
- [実装の CI](https://github.com/hanachin/queneau/actions/runs/52687024299) と[履歴追跡の CI](https://github.com/hanachin/queneau/actions/runs/52688422001) は Ruby と Lean の両方で成功。手元でも通常テスト 277 件、117,201 アサーション、Lean 連携テスト 23 本で 428 件、18,680 アサーション、RuboCop 305 ファイルが通った。主要な定理には Lean の標準公理以外の依存を検出しなかった。
