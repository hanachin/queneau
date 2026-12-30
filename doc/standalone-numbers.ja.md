# 一つのファイルの一つの名前だけに数値の前提を置く

`lib/prime.rb` で剰余をゼロと比べる式を直すには、次のように指定できる。

```sh
queneau --assume=file-number:lib/prime.rb:% --diff
```

ここで仮定するのは、`lib/prime.rb` で **`%` が返した値**をゼロと比較したときに、`zero?` などの述語を使っても同じ結果と効果になること。別のファイルの `%` や、同じファイルの `size` には前提を置かない。指定した名前の読み出しすべてに及ぶため、[同名の変数とメソッド](#同じ名前の変数とメソッド)には区別がつかない。

[指定できるパスと名前](assumption-laws.ja.md#数値をゼロと比較する) · [全 Cop の一括検証](standalone-histories.ja.md) · [全体への宣言と併用した測定](file-numbers.ja.md) · [再現手順](../tool/cop_audit/README.md#ファイルごとに数値の前提を変える)

## どの式に効くか

以下を `lib/prime.rb` と `other/prime.rb` に置いた。同じ内容で、パスだけが違う。

```ruby
def divisible?(n)
  n % 7 == 0
end

def empty_count?(items)
  items.size == 0
end

def stored_count?(items)
  n = items.size
  n == 0
end
```

```sh
queneau --lean --sources=iseq,flow,guards -j2 \
  --only Style/NumericPredicate --preview --explain \
  --assume=file-number:lib/prime.rb:%
```

`zero?` を使う修正が採用された式を、[両版の検査結果](../test/lean_numbers_check.rb)と CLI の説明で確認した。表では `--assume` のみを変えた。

| `--assume` に渡した宣言 | `lib/prime.rb` | `other/prime.rb` |
| --- | --- | --- |
| なし | なし | なし |
| `file-number:lib/prime.rb:%` | `n % 7` | なし |
| `file-number:missing/prime.rb:%` | なし | なし |
| `file-number:lib/prime.rb:size` | `items.size` | なし |
| `numeric-predicates` | `items.size` と `n` | `items.size` と `n` |
| `numeric-predicates,file-number:lib/prime.rb:%` | 3 式すべて | `items.size` と `n` |

最後の行でも、`%` の修正に必要な宣言は `file-number:lib/prime.rb:%` だけ。`size` と `n` を扱うときに `numeric-predicates` を使った。`n` は代入元をたどって判定している。

`items` が `"hello".each_line` の場合、`size` は `nil` になり、[書き換えると例外が発生する](file-numbers.ja.md#ファイル指定が制限する範囲)。`%` だけを許可したときはこの二つの比較を保留できる。

## 同じ名前の変数とメソッド

```ruby
def check(xs, size)
  [xs.size == 0, size == 0]
end
```

RuboCop 1.93.0 の `Style/NumericPredicate` では `-a` が両方を指摘し、`-A` は両方を修正した。[同じファイルでの比較と実行](../test/lean_numbers_check.rb)では次の結果になった。組み込みのメソッドは変更していない。

| 条件 | 修正後の配列 | `check([], 1)` | `check([], nil)` |
| --- | --- | --- | --- |
| 既定、または宣言なしの Lean | `[xs.size == 0, size == 0]` | `[true, false]` | `[true, false]` |
| `numeric-predicates` | `[xs.size.zero?, size == 0]` | `[true, false]` | `[true, false]` |
| `file-number:lib/report.rb:size` | `[xs.size.zero?, size.zero?]` | `[true, false]` | `NoMethodError` |

最後の行では、`--stdin lib/report.rb` で検査した二つの命令区間に同じ宣言が現れた。`--explain` の `numeric_source.kind` は `xs.size` が `result`、引数 `size` が `local` だった。`check([], nil)` では引数が前提を満たさず、`nil.zero?` が例外を送出した。`--stdin other/report.rb` に替えると、この宣言ではどちらの修正も保留された。

### 同じ比較を 2 回通る場合

[反復と例外のテスト](../test/lean_numbers_check.rb)では `items.map` の中で `xs.size == 0` を比較した。`NoMethodError` は同じブロックの `rescue` で捕まえて `:absent` を返し、`ensure` で後始末を記録する。比較は `file-number:lib/sample.rb:size` だけで採用された。名前を `%` に替えるか、別ファイルで検査すると保留になった。

| 順に渡した値 | 修正前 | 修正後 |
| --- | --- | --- |
| `[]` と `[1]` | `[true, false]` | `[true, false]` |
| `[]` と `"abc".each_line` | `[true, false]` | `[true, :absent]` |
| `[]` と `size` で `Interrupt` を送出する列挙子 | 後始末の後に `Interrupt` | 後始末の後に `Interrupt` |

両版とも毎回 `ensure` を通った。2 行目では修正後の 2 回目だけ `rescue` が先に動いた。宣言が必要なのはこの命令が実行されるたびで、1 回目の値を確認するだけでは足りない。3 行目では `size` の呼び出し中に `raise Interrupt` を実行した。非同期の割り込みが届く時刻は測っていない。

## Lean が確かめる範囲

[従来のファイル指定](file-numbers.ja.md#lean-が確かめること)は、すべてのファイルで `numeric-predicates` が有効なときに、対象の名前を追加するものだった。単独指定では、ファイルと名前の許可自体に、**その値の比較と述語の対応**を含めた。[数値として扱う条件](../tool/flow_check/SiteLaws.lean)も見直し、数値リテラル、`size` などの戻り値、代入元の検査、ローカル変数の整数順序から別の値を許可できないようにした。

- [`scoped_dispatch` と `scoped_inspect`](../tool/flow_check/experiments/FileNumberAudit.lean) は、直前のキャッシュや説明の有無によらず、検査に成功したときに選ばれた対応表を扱う。
- 同じファイルの `ScopedPlan.standalone` は、`numeric-predicates` がないとき、対応表の数値比較ごとに両版のパスと値の名前を取り出せることを示す。途中の探索で加えた名前や、代入をたどって得た根拠だけではこの条件を満たせない。
- `Witness.standalone` は、その区間で必要な宣言を元の指定から選べること、選んだ宣言だけで同じ区間の許可を確認できることを示す。ゼロを左に置いた `0 < obj.x` を `obj.x.positive?` にまとめて直す場合には `integer-order:x` も必要になる。ローカル変数の `0 < n` は `n` についての数値の前提で比較できる。

### 説明に必要な宣言が残るか

[`Site.Details.scoped_report`](../tool/flow_check/experiments/FileNumberReport.lean) は Lean が返す JSON の `sites` までを扱う。数値比較を扱う検査モードで報告が得られたとき、異なる ISeq の組で採用した数値比較ごとに、次の 6 項目が対応表と一致する行が少なくとも一つある。

| 項目 | 対応する値 |
| --- | --- |
| `record` | ISeq の番号 |
| `before` と `after` | 初版と修正版の開始・終了位置 |
| `rule` | 選択した比較規則の番号 |
| `subject` | 比較対象を読み出す名前 |
| `requires` | この区間に必要な宣言だけのリスト |

`numeric-predicates` がなければすべての数値比較が対象。併用した場合はファイル指定で許可した比較が対象になる。`site_member` は、多重代入や割り込みの行を追加しても、対象の行が配列から失われないことを示す。

さらに `Witness.exact_without_global` は、ファイル指定で許可した比較について、**同じ命令区間で同じ比較規則を使い、`numeric-predicates` を使わない限り、表示した宣言は必要かつ十分**であることを示す。その区間で許可が下りるのは、指定した宣言が `requires` のすべてを含む場合に限る。

この証明は成功した報告を対象にする。報告が大きすぎて `unavailable` になる場合、行の一意性、上の 6 項目以外、JSON の文字列化と Ruby 側の表示は含まない。比較については、パスとソースの対応や IBF へのコンパイルが正しく行われることを前提としている。実行時の値が宣言どおりか、宣言を減らして探索し直せば同じ対応表が見つかるかも別に調べる必要がある。

### 一つの比較に二つの根拠がある場合

ファイルの中に、次の 4 メソッドがあるとする。3 個の宣言をまとめて指定した。

| 修正前 | 修正後 | その区間だけに使った宣言 |
| --- | --- | --- |
| `def f(n); 0 > n; end` | `def f(n); n.negative?; end` | `file-number:lib/sample.rb:n` |
| `def g(n); n < 0; end` | `def g(n); n.negative?; end` | `file-number:lib/sample.rb:n` |
| `def h(xs); xs.size == 0; end` | `def h(xs); xs.size.zero?; end` | `numeric-predicates` |
| `def ord(n); 0 > n; end` | `def ord(n); n < 0; end` | `integer-order:n` |

1 行目は [`numeric-predicates` と `integer-order:n` の組でも通る](timeout-comparison.ja.md)。ファイル指定を先に使って許可したときは、説明にもその 1 個が出る。調査時にはここに `numeric-predicates` まで表示する場合があった。4 行をまとめて直すにはどちらにしても 3 個必要になるため、ファイル単位で宣言を外す試験だけでは違いが現れなかった。

[テスト](../test/lean_numbers_check.rb)では宣言の順序を逆にした場合と、無関係な 5 個を追加した場合も調べた。各行をその行に表示された宣言で再検査するとすべて採用され、宣言を外すとすべて保留になった。

### コンパイルした例での照合

[計測用 MRI](../tool/flow_check/mri/file_numbers.rb) で 16 例の修正前後をそれぞれ 2 パスでコンパイルし、計 64 個の IBF を作った。復元したデータは MRI 内部の記録と一致した。[Lean の試験](../tool/flow_check/experiments/FileNumberTests.lean)では次を確認した。

- 16 例で全体への宣言を外し、修正前後で両方のパスを入れ替えたり、必要な宣言を一つずつ外したりした。判定と説明はそれぞれ 366 回。採用できたときは、同じ規則をその区間に必要な宣言だけで許可でき、代入元の根拠を使っていないことも確認した。
- [前回の 12 例](file-numbers.ja.md#同じ内容を別のパスに置く)では併用時の 300 回の判定と 216 回の説明も再検査した。対象には外側の変数、例外処理、別のメソッドの多重代入、分岐時の割り込み確認を扱う規則との合成が含まれる。
- Lean が文字列化した JSON を読み直した。単独指定で許可した 96 回と併用時の 36 回は、ファイル指定が必要な箇所に宣言が過不足なく現れた。単独指定に対する対照の 270 回は `unavailable` だった。ファイル指定と整数の順序の宣言が同じ比較に使える場合も、2 パスと宣言順 2 通りの計 4 回でファイル指定だけが表示された。
- 作業用コピーで [説明の生成](../tool/flow_check/SiteDetails.lean)を 2 通り変更した。必要な宣言を空の配列に替えると `fileReport` で `requires` の一致を示せず、比較の行自体を追加しないと `site_member` で配列にその行があることを示せなかった。

## 指定した範囲と採用件数

2026 年 12 月 30 日。MRI 4.1.0preview2（`30054fe83a`）、Prism 2.1、RuboCop 1.93.0、Lean 4.24.0。[前回](file-numbers.ja.md#どの修正を選べるか)と同じ標準ライブラリ 35 ファイルと 30 gem、計 1,808 ファイルを使った。ツリーは `d5164c6e6f1a054e0785b2d07f8af76add6c27dd`。

RuboCop の `Style/NumericPredicate` は `-a` で 144 件を指摘して 0 件を修正し、`-A` で 144 件を修正した。Queneau は文字コードのため 4 ファイルを除外した。うち `mkmf.rb` の 2 件を除く **142 件**が比較対象。既定と宣言なしの Lean はどちらも 142 件すべてを保留した。

### 一つの Cop でどこが直ったか

`--lean --sources=iseq,flow,guards --only=Style/NumericPredicate --commit=all -j2 --explain` で比較し、各コミットに `--verify=all` を実行した。ファイル指定をする行では `%` と `x` だけを対象にした。Prime は 1 ファイル、BigDecimal は `bigdecimal.rb` と `bigdecimal/math.rb` の 2 ファイルを指す。

| ファイル指定 | 全体に対する追加の宣言 | 変更ファイル | 修正箇所 |
| --- | --- | ---: | ---: |
| なし | `numeric-predicates` | 8 | 12 |
| Prime の `%` | なし | 1 | **10** |
| Prime の `%` | `numeric-predicates` | 9 | 22 |
| Prime と BigDecimal の `%` | なし | 3 | 12 |
| `time.rb` の `%` | なし | 1 | 2 |
| BigDecimal の `x` | なし | 2 | 12 |
| Prime の `%`、BigDecimal の `%` と `x` | なし | 3 | 24 |
| 同上 | `numeric-predicates` | 10 | 36 |
| `%` と `x` が使われた全 8 組 | なし | 6 | 29 |
| 同上 | `numeric-predicates` | 12 | 41 |
| なし | `numeric-predicates,number:%,number:x` | 12 | 41 |

11 通りで作成時と検証時の説明が一致した。初版の指摘と最終版の修正を、[ファイル、入力のハッシュ、ISeq 番号、命令区間、名前、値の出所、規則、必要な宣言](../tool/cop_audit/README.md#1-cop-で直した箇所を初期指摘と照合する)で照合し、重複や過不足はなかった。所要時間は合わせて 42 分。ほかの試験も並行していた。

Prime だけを指定した版では 4 行の 10 か所が変わった。説明を付けず `-j1 --commit=cop`、`--verify=cop` でも検査し、同じツリー `13b8ddc34d4be374089336a6feefc18f02b62b74` とファイルごとの判定方法になった。`numeric-predicates` を併用した 22 件、36 件、全体に指定した 12 件、41 件のツリーは前回の実装とも一致した。

### 8 組の一部だけを指定するとき

`%` と `x` の各 4 パスを独立に指定して、[256 通りをすべて比較](../tool/cop_audit/file_numbers.rb)した。各回とも、ファイル指定だけで 142 件、`numeric-predicates` も付けて 142 件。合計は 72,704 回で、同じ指摘を違う条件で繰り返し検査した数になる。

- 単独指定では 36,352 回中 3,712 回を採用した。8 組のいずれかに対応する 29 件はそれぞれ、その宣言を指定した 128 通りでのみ採用された。
- 併用時は 36,352 回中 6,784 回を採用した。差の 3,072 回は `numeric-predicates` だけでも通る 12 件が 256 通りすべてで採用された分だった。

採否に加えて、宣言とその出典を該当するファイルのものに置き換えたときに、修正前後のハッシュ、命令位置、値の出所を含む説明全体も一致した。所要時間は[表示を直す前](#一つの比較に二つの根拠がある場合)に 376 分 20 秒、修正後に 217 分 17 秒。並行した処理が異なるため、速度の比較には使えない。両方で [集計ファイル](../tool/cop_audit/README.md#ファイルごとに数値の前提を変える)の SHA-256 は `502c455a910518a7bfd6dffed9ade768f1b0db462716e3ad0463623b527d78e2` だった。

## `pp.rb` と `optparse.rb` の修正で使う場合

[多重代入と別のメソッドの修正をまとめた 2 ファイル](mixed-frames.ja.md)で[履歴を作り直した](../tool/cop_audit/README.md#数値の前提を-arity-に限定する)。この例で数値として比較する値は `OptionParser#callback!` の `cb.arity` だけだった。そこで `numeric-predicates` を `file-number:lib/optparse.rb:arity` に置き換えた。数値以外の宣言は変えていない。

```sh
q=(queneau --lean --sources=iseq,flow,guards --explain
   '--assume=file-number:lib/optparse.rb:arity,global-alias:$>:$DEFAULT_OUTPUT')
"${q[@]}" --commit=all --only=Style/NumericPredicate,Style/ParallelAssignment,Style/SpecialGlobalVars
"${q[@]}" --verify=all HEAD^..HEAD
```

この 3 Cop では、`pp.rb` の `$>` を `$DEFAULT_OUTPUT` にする修正で別名の宣言を使う。`optparse.rb` の `(arity = cb.arity) < 0` を `(arity = cb.arity).negative?` にする修正では、比較に使うメソッドの結果にファイルの宣言を使う。**別のメソッドの多重代入を分ける修正に必要な宣言は、両ファイルとも 0 個。**

| 対象 | 宣言数 | Cop 別 / 一括 | 最終ツリー |
| --- | ---: | ---: | --- |
| 上の 3 Cop | 2 | 3 / 1 | `b19d7ec46d5dac9ae04c1a12099c48d5fdfe1f27` |
| 全 Cop | 11 | 69 / 1 | `e504bd236b89f3e2f4e89a33cfb0a084b4743c59` |

作成と検証には、3 Cop で 1 分 57 秒、全 Cop で 17 分 4 秒を要した。`numeric-predicates` を使った場合と各コミットのツリーが一致した。各形式について、3 Cop の 10 回と全 Cop の 267 回の判定、履歴を検証したときの説明も照合した。差は宣言とその出典、コミット ID に限られた。

初版と最終版の検証は 2 ファイルとも `prism_composed` で通った。`optparse.rb` でファイル指定を使ったのは ISeq 60 の比較 1 か所。多重代入の位置は `optparse.rb` の ISeq 156 と `pp.rb` の ISeq 0。表示された宣言を一つずつ外すと 3 Cop で 2 / 2 通り、全 Cop で 11 / 11 通りが保留になった。

この二つのファイルでは、`arity` というローカル変数をゼロと直接比べる修正はなかった。将来そのような比較が追加されれば、そちらもファイル指定の対象になる。比較の前提をこの一つの呼び出しに限定できたわけではない。

[この修正で動作が変わり得る入力](stdlib-observations.ja.md#コールバックの-arity-が整数を返さない場合)では、宣言の範囲を変えても違いは残る。上の 2 設定と下の 1 宣言、9 宣言の計 4 設定で、初版と両形式の最終版を使い、`English` の有無と `arity` の戻り値を変えて計 48 回実行した。通常の `Proc#arity` では毎回 `[:callback, nil]` になった。比較演算にだけ応じるオブジェクトを返すと、初版は同じ結果で、最終版はいずれもコールバック実行前に `NoMethodError`（`negative?`）になった。

### 数値以外の宣言も外すとどうなるか

`file-number:lib/optparse.rb:arity` の 1 個だけを指定し、全 Cop を実行した。

```sh
q=(queneau --lean --sources=iseq,flow,guards --explain
   --assume=file-number:lib/optparse.rb:arity)
"${q[@]}" --commit=all
"${q[@]}" --verify=all HEAD^..HEAD
```

**Cop 別 66 コミットと一括 1 コミットは同じツリー `d1ad0b5fe966c72865c1f0390f75d26e99c7e18e` になり、いずれも親子と両端を検証できた。** `pp.rb` の多重代入も採用され、両ファイルでの特殊変数の別名への変更は保留された。初版と最終版で `optparse.rb` は `prism_composed`、`pp.rb` は `prism_guards` を使った。

**数値の宣言を付けなかった 65 コミットの版との差は、`cb.arity` を比較する 1 行だけ。** `pp.rb` は同一だった。全体に `numeric-predicates` を指定した場合とは、両形式の各コミットのツリーがすべて一致した。271 回の判定と検証結果に、宣言、その出典とコミット ID 以外の差はなかった。

| 指定 | Cop 別 / 一括 | 初版から両形式の作成と検証 |
| --- | ---: | ---: |
| 宣言なしの Lean | 65 / 1 | 11 分 47 秒 |
| `file-number:lib/optparse.rb:arity` | 66 / 1 | 16 分 0 秒 |
| `numeric-predicates` | 66 / 1 | 15 分 47 秒 |

時間は並行していた処理の影響を含む。3 Cop の版、全 Cop で 11 宣言を使った版と `arity` だけの版は、[二つの根拠がある場合の説明](#一つの比較に二つの根拠がある場合)の修正前後で履歴を作り直した。各コミットの ID とツリー、作成と検証の出力も一致した。再実行した設定には、再実行時の所要時間を記載した。

### 特殊変数の別名を変えずに 69 コミットをまとめる

11 個から `global-alias:` の 2 個だけを外し、残る 9 個で全 Cop をもう一度適用した。特殊変数の別名を使う前提が不要になり、**採用した他の修正をすべて残せた**。

```sh
q=(queneau --lean --sources=iseq,flow,guards --explain
   --assume=file-number:lib/optparse.rb:arity,string-concatenation,string:s,string:pretty_head,program-name-alias,endless-slice,utf8:sub,utf8:ljust,utf8:r)
"${q[@]}" --commit=all
"${q[@]}" --verify=all HEAD^..HEAD
```

- Cop 別の 69 コミットと一括の 1 コミットの最終ツリーは `7ce75d43ea06961d08338e90115a920a5ed6ab7e`。両方で親子と両端を検証できた。作成と検証には 16 分 42 秒を要した。
- 11 宣言の結果から、`pp.rb` の `$DEFAULT_OUTPUT` 1 か所を `$>` に、`optparse.rb` の `$ERROR_INFO` 7 か所を `$!` に戻すとこの 2 ファイルにバイト単位で一致した。
- 9 個のどれか一つを外すと、9 通りすべてでその宣言が使われたファイルの検証が保留になった。`arity` を数値扱いする前提は残る。

### テストと実行結果

同じ MRI に付属する `test_pp.rb` と `optparse` のテストに加えて、`PP.singleline_pp(:queneau)` と `OptionParser.new.parse!(["--no-such-option"])` を実行した。次は `English` を先に読み込まなかった場合。

| 一括で使った宣言 | MRI のテスト | 出力先を省いたとき | 未知のオプション |
| --- | ---: | --- | --- |
| 配布時 | 275 件成功 | `:queneau` を出力 | `OptionParser::InvalidOption` |
| 全 Cop で宣言なし | 275 件成功 | 同じ | 同じ |
| 全 Cop で `arity` の 1 個 | 275 件成功 | 同じ | 同じ |
| 全 Cop で別名を除いた 9 個 | 275 件成功 | 同じ | 同じ |
| 3 Cop で 2 個 | 275 件成功 | `NoMethodError`（`<<`） | 同じ |
| 全 Cop で 11 個 | 212 件成功、63 件失敗 | `NoMethodError`（`<<`） | `NoMethodError`（`set_option`） |

宣言なしの版では、`<` に応じ、`negative?` を持たない値を `arity` が返した場合も、`English` の有無によらず配布時と同じくコールバックが実行された。数値の修正を含む 4 設定とは違いがあった。

`-rEnglish` で実行すると、すべての版で 275 件が成功し、両方の呼び出しが配布時と一致した。各実行で `--seed 12345` を使い、メソッドの定義元と `English` の読み込み状態も照合した。[`$>` と `$!` の別名](stdlib-observations.ja.md#一括で検証した版と-english-の読み込み)についての宣言は、実行環境でその別名が有効だと仮定する。

[5 設定の途中の区間と、誤ったコミットを加えた場合の検査](standalone-histories.ja.md#多重代入と別のメソッドの修正をまとめる)も記録した。

## 以前の 48 件はどこまで同じか

[前の測定](timeout-comparison.ja.md#採用数の変化)の 37 宣言では、142 件中 48 件を採用した。まずその 48 件が何を根拠にしていたかを調べ、該当する値のファイルと名前だけで同じ指摘が通るかを試した。各行は前の行に宣言を加えたもの。`integer-order:length` を除く宣言はすべて `file-number:`。件数は指摘 ID で照合した。

| 以前に使った根拠 | 該当件数 | 宣言数の累計 | 元の 48 件のうち採用 | それ以外で採用 |
| --- | ---: | ---: | ---: | ---: |
| `number:` による名前の指定 | 25 | 11 | 25 | 0 |
| `size`、`length`、`arity` の戻り値 | 8 | 15 | 33 | 0 |
| ゼロとの左右の交換も必要な `length` | 9 | 16 | 42 | 0 |
| 代入元、ブロックの仮引数、逆向きの比較に関する条件 | 6 | 22 | 48 | **1** |

各行を `--only=Style/NumericPredicate --commit=all` と `--verify=all` でも調べた。変更したファイルは順に 7、11、11、15。元の 142 件と比較して、各行で採用した 25、33、42、49 件の命令区間がすべて最終版に残り、ほかの指摘は直らなかった。[4 設定の作り方](../tool/cop_audit/README.md#以前の数値比較の根拠をファイルごとの指定に移す)。

3 行目で加えたのは `integer-order:length`。GetoptLong の `length` のファイル指定は 2 行目で既に使っている。

**最後の 6 件を名前で許可し直すと、前提の範囲が変わる。** 以前は次の情報を使っていた。この 6 件を足した結果の 49 件を、同じ条件で 1 件増えたとは数えられない。

- [4 件の代入元](number-stores.ja.md) は Time の `fraction_digits`、Matrix の `size`、OpenStruct の `len`、BigDecimal の `int_part`。代入先の名前を指定すると、ほかの代入元や同名の引数にも前提が及ぶ。
- [Open3 の `i`](number-scope.ja.md) では特定のブロックの第 2 引数に限定していた。
- [Timeout の `sec`](timeout-comparison.ja.md) では `0 > sec` で整数を読み出すことを使った。`sec` を指定すると、`sec < 0` から始まる場合も数値として扱える。

### 代入元と代入先の名前での違い

4 件の代入について、`file-number:` で指定する名前を変えてみた。まず各ファイルで値を得たメソッドの名前を指定し、次に代入先の変数名に替えた。どちらも 4 宣言で、`numeric-predicates` は付けていない。

| ファイルと行 | 代入元 | 代入先 | 代入元の名前で許可 | 代入先の名前で許可 |
| --- | --- | --- | --- | --- |
| `time.rb` 773 行 | `to_i` | `fraction_digits` | 保留 | 採用 |
| `matrix.rb` 145 行 | `size` | `size` | 採用 | 採用 |
| `ostruct.rb` 284 行 | `length` | `len` | 保留 | 採用 |
| `bigdecimal.rb` 203 行 | `to_i` | `int_part` | 保留 | 採用 |
| `matrix.rb` 2,014 行 | 仮引数 | `size` | 採用 | 採用 |

142 件のうち、前者で 2 件、後者で 5 件を採用した。個別の検査は順に 1 分 38 秒と 1 分 43 秒。インストールした gem から数値比較だけを一括修正し、初期の指摘と突き合わせた。作成と検証には順に 1 分 41 秒、1 分 44 秒を要した。前者の最終ツリーは [Matrix だけを指定した場合](#matrix-の同じ名前に及んだ例)と同じで、後者は `6e528313a93771a886f7bde864c7f32059045066` だった。どちらのコミットも `numeric-predicates` だけで再検証すると、Matrix で保留になった。[再現手順](../tool/cop_audit/README.md#代入元と代入先の名前を指定し分ける)

`file-number:` はゼロと比べる値の名前を指定する。`n = x.to_i` の後で比較するのは `n` なので、`to_i` を指定しても `n` には及ばない。Matrix の 2 件は、どちらの指定でも `size` という名前に前提を置いた結果だった。

[`numeric-predicates` で実際に代入元をたどった](number-stores.ja.md) 4 件の命令位置は次の通り。ISeq 番号と PC はそれぞれの指摘を一つだけ直したときのもの。値を得た命令、代入、読み出しの PC は両版で一致した。

| 代入先 | ISeq | 値 → 代入 → 読み出し | 比較の命令区間（前 → 後） | 修正前 → 修正後の SHA-256 の先頭 |
| --- | ---: | --- | --- | --- |
| `fraction_digits` | 5 | 5 → 8 → 18 | `[20,24)` → `[20,23)` | `50baad04e6` → `d1508dae4a` |
| `size` | 12 | 2 → 5 → 7 | `[9,13)` → `[9,12)` | `4edcd8831c` → `19569e708e` |
| `len` | 14 | 2 → 5 → 64 | `[66,70)` → `[66,69)` | `28b77ed37d` → `fc43266a47` |
| `int_part` | 7 | 496 → 499 → 501 | `[503,507)` → `[503,506)` | `417dc85230` → `4c59c3354a` |

`size` と [`int_part`](number-validation.ja.md#bigdecimal-の指数が負かどうか) は代入の直後に読む。ほかの 2 件では間に処理がある。4 件とも、代入先の名前だけを許可した場合にも `numeric_source.via` には `assigned` と表示された。代入元を根拠にしたことを示す `assigned_number` が出たのは `numeric-predicates` で検証したときだけだった。

### Matrix の同じ名前に及んだ例

matrix 0.4.3 の `lib/matrix.rb` で、`size` が二つの異なる値を指していた。次は変更にかかわる部分。

```ruby
def Matrix.diagonal(*values)
  size = values.size
  return Matrix.empty if size == 0
  # ...
end

def Vector.zero(size)
  raise ArgumentError, "invalid size (#{size} for 0..)" if size < 0
  # ...
end
```

| 場所 | 読み出しの種類 | `numeric-predicates` | `file-number:matrix-0.4.3/lib/matrix.rb:size` |
| --- | --- | --- | --- |
| 145 行、ISeq 12 | 代入後（`assigned`） | `size.zero?` | `size.zero?` |
| 2,014 行、ISeq 115 | 仮引数（`formal`） | 保留 | `size.negative?` |

`--only=Style/NumericPredicate` でファイルの `size` だけを指定し、1,808 ファイルから一括コミットを作った。変更されたのはこの 1 ファイルの 2 行だった。`--verify=all` でも二つの命令区間と両方の値の出所が一致した。最終ツリーは `fe163ca6fde04987401bf23f9b8a261e99d71b37`。

[配布時のソースと RuboCop の修正案](../tool/cop_audit/number_observations.rb)を一つずつ別の Ruby プロセスで実行した。`Vector.zero` に渡す値は `<` と配列の長さへの変換には応じるが、`negative?` は定義していない。

```ruby
class Count
  include Comparable
  def initialize(n)
    @n = n
  end
  def <=>(other) = @n <=> other
  def to_int = @n
end

Vector.zero(Count.new(2)).to_a
```

| `Vector.zero` の引数 | 修正前の `to_a` または例外 | 修正後の `to_a` または例外 |
| --- | --- | --- |
| `0`、`2`、`-1` | `[]`、`[0, 0]`、`ArgumentError` | 同じ |
| `Count.new(2)` | `[0, 0]` | `NoMethodError`（`negative?`） |
| `Count.new(-1)` | `ArgumentError` | `NoMethodError`（`negative?`） |
| `nil` | `NoMethodError`（`<`） | `NoMethodError`（`negative?`） |

これは前提を外れた入力での観測。`Count` をライブラリがサポートするかどうかまでは判断していない。この提案は `Style/NumericPredicate` の `-A` によるもので、`-a` では修正されなかった。既定でも、宣言なしの Lean でも保留になった。

## 一つの名前がいくつの場所に及ぶか

**ファイルを指定しても、違う値に同じ名前を使うことがある。** どの程度あるかを調べるため、最初の 142 件について、比較する値に現れる名前を一つずつ仮に許可した。これは許可の及ぶ範囲を測る実験で、値の型を調べたわけではない。[入力により動作が変わった 25 例](number-intervals.ja.md)も含む。

- `file-number:` 一つだけで 130 件が通った。GetoptLong の 9 件には `integer-order:length` も要った。計 139 件は 30 ファイルの 75 組のパスと名前を使っていた。各組を個別に渡したときと候補を一緒に渡したときとで、判定と説明が一致した。
- 残るのは `(pivot = a[k][k]) == 0`、`(s = v.bit_length - cap) > 0`、`self < 0` の 3 件。最初の式では `[]` を指定しても保留になった。後の二つでは `-` を指定できず、`self` を読む命令からは変数名やメソッド名が得られなかった。

| 同じパスと名前に該当した場所 | 組数 / 75 | 指摘数 / 139 |
| --- | ---: | ---: |
| 2 か所以上ある | 27 | 91 |
| 別々の ISeq を含む | 13 | 60 |
| 読み出し方や値の出所が違う | 7 | 21 |
| ローカル変数とメソッドの結果など、読み出し方自体が違う | 3 | 8 |

各行には重複がある。ISeq は同じ初版の `record`、読み出し方と値の出所は `numeric_source.kind` と `via` で分類した。左右の交換を伴う 9 件はすべてメソッドの結果だった。

最後の 3 組は、Matrix の `row_count` と `column_count`、固有値分解の `p`。前の二つはローカル変数とメソッドの結果、`p` はローカル変数とブロックの外側から読む変数だった。**[例外が変わった `size`](#matrix-の同じ名前に及んだ例) は最後の行に含まれない。** どちらもローカル変数を読む命令で、代入元と仮引数を区別すると違いが分かる。

<details>
<summary>固定した 142 件で同じ名前の使用箇所を集計する</summary>

[ファイル指定の測定](../tool/cop_audit/README.md#ファイルごとに数値の前提を変える)で用意した `audit`、`tool`、`checker` を使う。最初に 142 件のパスと修正前後のハッシュを照合する。Prism は比較する値の名前を拾うためにだけ使い、個別の修正は Lean で照合する。修正したファイルや設定は保存しない。

```sh
bundle exec ruby -r"$tool/assumptions" -r"$tool/file_numbers" - "$checker" "$audit/142.jsonl" \
  > "$audit/by-term.jsonl" <<'RUBY' || exit 1
require 'prism'
checker, input = ARGV
options = Queneau::ComparisonOptions.new
parser = OptionParser.new
options.register(parser)
parser.parse!(%w[--lean --sources=iseq,flow,guards])
CopAudit::FileNumbers.new(checker, input)
$stdout.sync = true
CopAudit::SourceBenchmark.each_pair([input]) do |pair, row|
  tree = Prism.parse(pair.before)
  raise row[:id] unless tree.success?
  test = tree.value.breadth_first_search do |n|
    n.is_a?(Prism::CallNode) && %i[< > ==].include?(n.name) &&
      [n.location.start_line, n.location.start_column + 1] == row.fetch(:location)
  end
  left = test.receiver
  reversed = left.is_a?(Prism::IntegerNode) && left.value.zero?
  value = reversed ? test.arguments.arguments.first : left
  value = value.body.body.last while value.is_a?(Prism::ParenthesesNode)
  value = value.value if value.is_a?(Prism::LocalVariableWriteNode)
  name = value.respond_to?(:name) ? value.name : nil
  key = "file-number:#{pair.path}:#{name}"
  terms = Queneau::Lean::Assumptions::FILE_NUMBER.match?(key) ? [key] : []
  extra = reversed && value.is_a?(Prism::CallNode)
  terms << "integer-order:#{name}" if extra
  Queneau::VerificationPool.open(1, lean: checker, assume: terms, explain: true) do |pool|
    pool.map([pair]) do |p, worker|
      answer = worker.verifier(p.before, p.path, **options.policy).compare(p.after)
      step = pool.explainer.step(p.path, p.before, p.after, answer)
      raise row[:id] if step.dig(:proof, :kind) == 'unavailable'
      if step[:status] == 'matched'
        raise row[:id] unless step.dig(:proof, :assume) == terms &&
          step.dig(:proof, :sites).size == 1 && step.dig(:proof, :sites, 0, 'subject') == name.to_s
      end
      puts JSON.generate(id: row[:id], terms:, verdict: step)
    end
  end
end
RUBY
jq -es '
def via: [(.numeric_source.kind // "result"), .numeric_source.via];
if length!=142 or (map(.id)|unique|length)!=142 then error("different input") else . end |
map(select(.verdict.status == "matched")|.verdict.proof.sites[0]) as $s |
($s|group_by(.requires[0])) as $groups |
def counts: [length, (map(length) | add)];
{one: ($s|map(select(.requires|length==1))|length), all: ($s|length),
 names: ($groups|length), repeated: ($groups|map(select(length>1))|counts),
 frames: ($groups|map(select((map(.record)|unique|length)>1))|counts),
 origins: ($groups|map(select((map(via)|unique|length)>1))|counts),
 kinds: ($groups|map(select((map(via[0])|unique|length)>1))|counts)}
' "$audit/by-term.jsonl"
```

</details>
