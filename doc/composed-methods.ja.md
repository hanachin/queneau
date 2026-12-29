# 別々のメソッドの修正を一括で検証する

[開発計画](plan.ja.md) · [工程 19 で止まった例](number-validation.ja.md#数値比較の宣言だけで一括コミットが止まる例) · [再現手順](../tool/cop_audit/README.md#timerb-と-matrix-の一括検証)

**`time.rb` と Matrix の数値比較と `return` の修正を、`numeric-predicates` だけで一つのコミットにまとめられた。** `--verify=all` は初版と最終版のソースをコンパイルし直して、作成時と同じ証明を得た。`number:fraction_digits`、`number:size`、割り込み確認の違いを許す宣言はいずれも使っていない。

工程 19 でも、一つずつなら同じ修正を選べた。今回増えたのは**一括で検証できる組み合わせ**。候補の探し方、通常の比較の既定値、`--assume` に渡せる宣言は変えていない。

## 何をまとめられたか

2026 年 12 月 29 日に MRI 4.1.0preview2（`30054fe83a`）、Prism 2.1.0、RuboCop 1.93.0、Lean 4.24.0 で測定した。[工程 19 の終了時](https://github.com/hanachin/queneau/commit/81b41acb6e191081ecb848a54c69ea16f99cab0f)を基準とし、[末尾の命令と別の変更を照合する版](https://github.com/hanachin/queneau/commit/f0371bb80248d8cee4fe3b1db303cfb570a4d444)、[分岐も扱う版](https://github.com/hanachin/queneau/commit/af319183399eae6a67c740269988b9a7151bc8f1)、[同じメソッド内の区間を分ける版](https://github.com/hanachin/queneau/commit/1bb20b62dee70bdf176f6f0f82c4dbd6f17be203)で順に検査した。履歴の比較には `--lean --sources=iseq,flow,guards` を指定した。

最初の入力は MRI 配布時の `lib/time.rb` と Matrix 0.4.3 の `lib/matrix.rb`。`rubocop -a` は先に実行しない。対象は `Style/NumericPredicate` と `Style/RedundantReturn`。ISeq 番号はファイルごとに 0 から数える。

| ファイル | 数値比較が変わるメソッド | `return` を省くメソッド |
| --- | --- | --- |
| `time.rb` | `Time#xmlschema`（5）で `fraction_digits > 0` → `fraction_digits.positive?` | `Time.apply_offset`（10）で `return year, mon, day, hour, min, sec` → `[year, mon, day, hour, min, sec]` |
| `matrix.rb` | `Matrix.diagonal`（12）で `size == 0` → `size.zero?` | `Matrix#*`（69）で 4 か所、`Matrix#/`（72）で 3 か所、`Matrix#coerce`（99）と `Vector#coerce`（155）で各 1 か所 |

各ファイルを一つずつ別のリポジトリに置くと、工程 19 では両方とも `--commit=cop` で 2 コミット、`--verify=cop` は成功、`--verify=all` と `--commit=all` は終了コード 2 だった。同じ条件で再実行すると、どちらも一括で 1 コミットを作れ、両方の検証に通った。最終ツリーは `time.rb` が `dd43d3e5d785ac541950729dca38edafbea02dc0`、Matrix が `115dab4651bce3f5f2f0e5d5a01efad4fe2e9c95`。各ファイルの出力は以前の Cop 別の結果と同じだった。

### 2 ファイルを同じリポジトリに置いた場合

`.rubocop.yml` には `TargetRubyVersion: 4.1` と `NewCops: disable` を指定した。「全 Cop」はこの設定で有効な RuboCop 本体の Cop を指す。収束するまで実行し、同じ Cop による別の周のコミットも数えた。どの行でも両方の形式を同じ初版から作り、最終ツリーと `--verify=all` の証明がそれぞれ一致した。

| 対象 | 宣言 | Cop 別 | 一括 | 最終ツリー |
| --- | --- | ---: | ---: | --- |
| 2 Cop | `numeric-predicates` | 2 | 1 | `744617af1628f2134e9d1666f748f460a9f3bc6d` |
| 全 Cop | `numeric-predicates` | 52 | 1 | `51df109697060cbf074cea88da5a91e2cd87a763` |
| 全 Cop | [工程 19 の 59 個](number-validation.ja.md#全-cop-を使うと何が残るか) | 56 | 1 | `f200139a0eab0c64613931b4779f2feb37498d27` |

2 Cop の修正を一括でコミットし、両端を検証するコマンド。入力はこの 2 ファイルと設定だけを含むリポジトリで、`dev/lean` の gem を使った。全 Cop を対象にする場合は `--only` を省く。

```sh
queneau --lean --sources=iseq,flow,guards --assume=numeric-predicates --explain \
  --only=Style/NumericPredicate,Style/RedundantReturn --commit=all
queneau --lean --sources=iseq,flow,guards --assume=numeric-predicates --explain \
  --verify=all HEAD^..HEAD
```

2 Cop で作成順を逆にしても、`-j1` と `-j2` でも、初版から最終版までの証明は同じだった。`--explain` を省いても、生成コミットと説明以外の出力は同じだった。`numeric-predicates` を外して同じ履歴を検証すると保留に戻った。

最後の行で実際に両端の説明に残った宣言は、`time.rb` で `exception-construction`、`numeric-predicates`、`number:%`、`number:off`、`number:seconds`、`integer-order:mon`。Matrix で `numeric-predicates`、`string-concatenation`、`number:s`。どれも対応する親子の比較で使った宣言に含まれる。59 個は測定用の設定で、[成り立たない例もある](stdlib-observations.ja.md)。

`numeric-predicates` だけの場合、初版と最終版の証明では数値比較が 2 か所、復帰命令が 10 か所。59 宣言では `time.rb` で 12 か所、Matrix で 12 か所だった。どちらの設定でも、ファイルごとの ISeq 番号、変更の種類、対象、必要な宣言とその出所が、親子ごとに調べた結果と一致した。`guards` 単独で検査するときと、宣言を使って `specialized_instruction: false` でコンパイルし直すときとで、命令位置は違うことがある。

## Lean が確かめること

たとえば `return a, b` の削除は、コンパイルすると復帰命令 `leave` の後の `putnil` と `leave` が消えることがある。これを確認するのに、別メソッドで使った数値の性質は要らない。一方、`size.zero?` に変えてよいかは、値の出所と数値の振る舞いに依存する。

```mermaid
flowchart TD
    L["初版の IBF"] --> P["同じ番号の ISeq を対応付ける"]
    R["最終版の IBF"] --> P
    P --> A["ISeq 5 · to_i の結果から比較まで追う"]
    P --> B["ISeq 10 · leave と割り込み時の復帰先を照合する"]
    P --> C["残りの ISeq もすべて照合する"]
    A --> F["親子の参照、呼び出し、復帰、例外処理をつなぐ"]
    B --> F
    C --> F
    F --> V["ファイル全体の実行を比較する"]
```

[`Composed.lean`](../tool/flow_check/Composed.lean) の判定は、両端の `ISeq#to_binary` と宣言だけを受け取る。途中のソースやコミットの説明を必要としない。

1. `checked` はリテラル表、ISeq 数、親の番号とブロックの参照を照合する。ISeq はメソッド名で探さない。同名の `coerce` 二つも別々の番号で検証する。命令位置（PC）の対応は両側で単調に進み、一つの位置から二つの位置に対応しない。
2. `return_site` は両方の `leave` とそのイベントを保持する。消える区間の途中に分岐先、任意引数の入口、例外処理の境界や別の修正が入る場合は拒否する。割り込みは `leave` の次の PC を保存して処理する。たとえば Matrix の `*` の 2 か所目では元の PC 62 と変更後の 60、保存位置はそれぞれ 63 と 61 を照合した。
3. `receipt` は数値比較の候補を見つけるために補った名前について、[対応する代入](number-stores.ja.md#lean-が示すこと)または[許可されたブロック引数](number-scope.ja.md)を両端で再検査する。`time.rb` では `to_i` の PC 5、書き込み 8、読み出し 18、Matrix では `values.size` の PC 2、書き込み 5、読み出し 7 だった。同じ名前を持つ別の変数にはこの結果を使えない。
4. `disjoint` は、同じ ISeq に復帰命令と別の変更があるとき、両端の命令列で区間の順序が同じで、重なりがないことを示す。`return n == 0` → `n.zero?` では、数値比較の終点がそのまま復帰命令の始点になる。隣接を許す半開区間で照合した。
5. `binary` は通常の入口と対応する任意引数の入口について、対象の命令を実行するたびに契約が成り立てば、[実行モデル](semantics.ja.md)の結果が一致することを示す。呼び出し、例外、割り込み確認、終了しない実行も対象になる。別メソッドで証明できた変更でも、スタック上の復帰先や例外処理に矛盾があれば一括で通さない。

合成に使う判定では、両端の命令を読み直した結果に、復帰命令の修正と、実行時の条件を必要とする修正の両方が含まれることを確かめる。中間版で一度書き換えた演算を、次の修正がさらに別の演算に変える場合は、各親子の一致だけから両端の一致を結論できない。

### 数値について残る前提

実行モデルでは同じ初期状態と共通の外部操作を使い、数値の根拠にした命令を外部の呼び出し機構が横取りしないことを仮定する。これらは[個別の数値比較と同じ条件](../tool/flow_check/NumberAdmission.lean)である。数値を返すという契約自体は Lean が MRI のすべてのメソッド実装から証明したものではない。正常に戻った `to_i` や `size` が数値を返し、比較と述語が通常の数値の規則に従うことを仮定する。代入と読み出しの間にほかの処理がある `time.rb` では、対象のスロットを外から書き換えないことも必要になる。

MRI 4.1.0preview2 では `Time#xmlschema` が既に [C で定義されている](https://github.com/ruby/ruby/blob/30054fe83a46d4a413cff6267e25360513a45a3f/time.c#L6101)。[`lib/time.rb` の Ruby 実装](https://github.com/ruby/ruby/blob/30054fe83a46d4a413cff6267e25360513a45a3f/lib/time.rb#L748-L778)はそのメソッドがない場合にだけ定義される。別プロセスで `require 'time'` の前に `Time.class_eval { undef_method :xmlschema, :iso8601 }` を実行し、`source_location` で対象のファイルを確認した。

```ruby
digits = Object.new
def digits.to_i = self
def digits.>(other) = false
Time.utc(2024, 3, 1, 7, 5, 3).xmlschema(digits)
```

この `to_i` は数値を返さない。Ruby 実装の修正前は `"2024-03-01T07:05:03Z"`、修正後は `positive?` で `NoMethodError` になった。`numeric-predicates` に含まれる前提が成立しない例である。

[時刻のテスト](https://github.com/ruby/ruby/blob/30054fe83a46d4a413cff6267e25360513a45a3f/test/test_time.rb)は通常の設定と Ruby 実装を使う設定の両方で各 53 件、918 アサーション。[Matrix と Vector のテスト](https://github.com/ruby/matrix/tree/de06454b6c80e83b98890d433b64422ce9bd49a9/test/matrix)は 112 件、794 アサーション。配布時と上の表の 3 通りの最終版で実行し、すべて成功した。

## 履歴の途中から検証した場合

2 ファイルに全 Cop を適用した Cop 別の履歴で、初版を含む任意の 2 版を古い順に選び、`--verify=all 始点..終点` を実行した。たとえば 52 コミットなら 53 版から 2 版を選ぶので 1,378 区間になる。

| 宣言 | コミット数 | 全区間 | `af31918` で成功 | `1bb20b6` で成功 |
| --- | ---: | ---: | ---: | ---: |
| `numeric-predicates` だけ | 52 | 1,378 | 1,378 | **1,378** |
| 工程 19 の 59 個 | 56 | 1,596 | 1,580 | **1,596** |

すでに通っていた区間はすべて同じ結果、同じ説明になった。新たに通った 16 区間は、32 番目のコミットを始点とし、41 番目から 56 番目のいずれかを終点とする区間だった。

ファイルごとに見ると、`prism_composed` を使った区間は 1 宣言では各 651 区間、59 宣言では各 784 区間。各区間で親子の比較に使った宣言を集めると、両端の証明に残った宣言と一致した。合成した証明では、ISeq 番号、規則、対象、必要な宣言、数値の根拠に必要な前提をひとまとまりにし、それぞれの出現回数も照合した。

59 宣言の履歴では、31 番目の `Style/NumericPredicate`、32 番目の `Style/RaiseArgs` が終わった版を起点にすると、`time.rb` の比較結果が変わる ISeq は `Time.apply_offset`（10）だけになる。33 番目の `Style/RedundantReturn` が末尾の `return` を省き、41 番目の `Style/YodaCondition` が `12 < mon` を `mon > 12` に変える。`af31918` までは 2 個以上の ISeq が違う場合にだけ合成を試していた。

二つの修正を PC の範囲で比べると、整数比較が両側で `[224, 231)`、復帰命令が `[495, 498)` と `[495, 496)`。間には月や年の更新がある。両端で一つずつ検証した結果、`time.rb` に必要なのは [`integer-order:mon`](integer-order.ja.md) だけだった。

配布時の `lib/time.rb` にもこの 2 Cop と 1 宣言だけを適用した。Cop 別の 2 コミットと一括 1 コミットの最終ツリーはともに `f0aa11119d65c2d2899db784efe601d64eedae83`。32 番目のファイルを初版にして同じことを行った場合は `e0b20c920586eea04c117775ee01bf7076aca14d`。一括作成時と `--verify=all` の説明は一致し、`integer-order:mon` を外すと保留した。

### 月の繰り上がりを実行して確かめる

グレゴリオ暦の 400 年周期（2000 年 1 月 1 日から 2399 年 12 月 31 日）について、全 146,097 日で計算した。各日 5 通り、計 730,485 入力に対し、`Time.apply_offset` の年・月・日・時・分・秒を `Time.utc` から秒数を引いた結果と比べた。[再現手順](../tool/cop_audit/README.md#月の繰り上がりと繰り下がり)には時刻とオフセットの組を記載した。

配布時、最初の表の 3 種類の最終版、`rubocop -a` 後の 65 宣言での最終版、`integer-order:mon` だけを使った 2 種類の最終版とその一方の初版（32 番目）の計 8 版で、すべての結果が一致した。

`integer-order:mon` は比較時の `mon` を通常の整数と仮定する。これを外れる例として、次のオブジェクトをプライベートメソッドに直接渡した。公開 API にこの値が渡る経路は確認していない。

```ruby
mon = Object.new
def mon.-(i) = 11
def mon.+(i) = self
def mon.coerce(i) = [12, 13]
def mon.>(i) = false
Time.send(:apply_offset, 2024, mon, 31, 23, 59, 59, -1)
```

`12 < mon` は `coerce` を呼んで真になり、結果は `[2025, 1, 1, 0, 0, 0]`。`mon > 12` は偽になるため、結果は `[2024, mon, 1, 0, 0, 0]` になった。`numeric-predicates` だけを使った最初の実験では、整数比較の左右を入れ替える修正は選ばれていない。

## `rubocop -a` 後の `time.rb`

[別の実験](number-validation.ja.md#65-宣言で履歴を作り直した場合)では、`rubocop -a` を実行済みの標準ライブラリ 35 ファイルを使った。`return` はすでに省かれている。ここで組み合わせるのは、6 番目の `Style/NumericPredicate` と 9 番目の `Style/SafeNavigation`。後者は `Time.make_time`（ISeq 11）で次の変更を行う。

```diff
- if now && now.respond_to?(:getlocal)
+ if now&.respond_to?(:getlocal)
```

[測定用の 66 宣言](../tool/cop_audit/stdlib-assumptions.txt)から `number:fraction_digits` だけを外した 65 宣言で、変更の選択からやり直した。`unobserved-branch-polls` は当初から含まれる。20 コミットと一括 1 コミットのどちらも 18 ファイルの両端を検証できた。工程 19 の Cop 別の最終ツリー `ba7bb3f11beee0f323907efa843f10892817456a` を維持した。

[`ScopedPolls.lean`](../tool/flow_check/ScopedPolls.lean) は次の二つを独立に検査する。

- **分岐のあるメソッド**　観測から外す割り込み確認の位置と、そのうち割り込みが起きないという条件が要る位置を別々に記録する。代入元を探すために名前を補っても、両方のリストが元の宣言で求めたものと両版で一致する必要がある。`onlyPoll` は除く対象が割り込み確認に限られることを示す。
- **代入元を使うメソッド**　この ISeq で除く位置は両版とも空。除外のない命令列の検査にも通す。`full_step` はこのフレームの各ステップが通常の実行と一致することを示す。分岐を変えたメソッドから呼ばれても同じ。

`--explain` の `proof.sites[].branch_polls` には該当するメソッドの PC が出る。空の `quiet_before`、`quiet_after` は、割り込みが起きないという条件をその位置に課さなかったことを表す。分岐で割り込みが起きないと実証したという意味ではない。

| 初版からの比較 | `before` | `after` | `quiet_before` | `quiet_after` |
| --- | --- | --- | --- | --- |
| 9 番目まで | 337, 346 | 338, 345 | なし | 338 |
| 20 番目まで | 337, 346 | 342 | なし | なし |

`time.rb` だけを取り出すと、9 番目までの証明には 7 宣言、最後までの証明には 9 宣言が残った。それぞれその宣言だけで同じ証明を再現できた。一つずつ外すと保留になった。ほかの宣言が依存する場合は、その宣言も一緒に外した。分岐の観測を変える箇所と、代入元の証明が必要な箇所が**同じ ISeq** にある場合は、この方法では保留する。

`af31918` で、初版を含む 21 版から始点と終点を選ぶ全 210 区間を調べた。65 宣言でも 66 宣言でも `--verify=all` はすべて成功した。渡した宣言のリストを除いて、結果と説明は 210 区間すべてで一致した。

- **138 区間**では、工程 19 と同じ結果、同じ説明を得た。
- **72 区間**は 6 番目の修正の前から 9 番目以降までを比べる組み合わせ（始点 6 通り × 終点 12 通り）。工程 19 では 65 宣言で保留になり、66 宣言なら `number:fraction_digits` を使って通った。今回は 66 宣言を渡しても、その名前を前提に使わず数値の代入元を示せた。ほかのファイルの説明は変わらなかった。

## 工程 19 の履歴を再検査した結果

[配布時からの実験](number-validation.ja.md#全-cop-を使うと何が残るか)で作った各ファイルの初版と最終版を、同じ宣言のまま再比較した。分母は実際に変更したファイル数。30 個の gem は一つのリポジトリに入れた。`--verify=all` は保留が 1 ファイルでもあると終了コード 2 を返すため、[全ファイルの比較](../tool/cop_audit/declared_history.rb)で個別にも調べた。

| 宣言 | 標準ライブラリ 35 ファイル | 30 gem | 残ったファイル |
| --- | ---: | ---: | --- |
| 2 個 | 30 → **31 / 32** | 218 → **220 / 220** | `optparse.rb` |
| 59 個 | 25 → **30 / 32** | 216 → **219 / 220** | `optparse.rb`、`pp.rb`、GetoptLong の `getoptlong.rb` |
| 60 個 | 25 → **30 / 32** | 216 → **219 / 220** | 同上 |

2 個は `numeric-predicates` と [Open3 のブロック引数に限定した宣言](number-scope.ja.md)。宣言を増やすと選ばれる修正も変わる。横の矢印は入力の版と宣言をそろえた比較である。

59 宣言では、11 ファイルの保留のうち 8 ファイルで両端が通るようになった。8 ファイルとも、説明に残った宣言の集合が親子ごとの説明にあった宣言の和集合と一致した。工程 19 で[二種類の修正が同じ ISeq に及ぶか](number-validation.ja.md#二種類の修正が同じ-iseq-を変えたか)を調べた結果と照合した。

| 工程 19 での分類 | 新たに初版と最終版を検証できたファイル | 引き続き保留 |
| --- | --- | --- |
| 最後まで別の ISeq | `open-uri.rb`、`shellwords.rb`、BigDecimal の `math.rb`、CSV の `row.rb`、Matrix の `matrix.rb` | `pp.rb` |
| 後の修正で重なる | `resolv.rb` | `optparse.rb` |
| 最初の保留時点で重なる | `ipaddr.rb`、`time.rb` | `getoptlong.rb` |

8 ファイルを 1 ファイルずつ取り出し、初版と最終版だけをコミットした。`proof.assume` に残った宣言だけで `--verify=all` を実行すると、すべて同じ証明になった。親子ごとの説明から集めた順で指定した場合も、宣言とその出所の並びをそろえれば一致した。そこから宣言を一つずつ外した計 40 通りはすべて保留した。ほかの宣言が依存する場合はその宣言も外した。試した集合の中では 1 個ずつ減らせなかったという結果で、別の前提で通る可能性は残る。

たとえば工程 19 から通っていた `fileutils.rb` では、親子に `non-false:lstat!`、両端に `non-false:local:s` が残る。親子で使った宣言だけで両端を再検査すると、そちらでも検証できた。[同じ修正を支える別の根拠](named-evidence.ja.md)がある例で、今回の 8 件には含めていない。

同じ 11 ファイルで、初版を固定し、そのファイルが変わるたびにその版までを照合した。計 341 組のうち 188 組から 295 組に増えた。新たに検証できた 107 組には、後に保留になった GetoptLong の途中の 5 組も含まれる。以前検証できた組で保留に戻ったものはなかった。

### 変更の選択からやり直した結果

`f0371bb` で上の 6 通りの履歴を作り直した。Cop 別のコミット ID、各ステップで選んだ版、親子の証明は工程 19 と同じで、両端の判定は上の表と一致した。同じ初版から一括コミットも試した。2 宣言の 30 gem は成功し、保留ファイルを含む 5 通りではコミット前の状態が保たれた。検証できるファイルだけをまとめた Git 履歴と、保留したファイルを一つずつ含む履歴でも再検証した。

| 宣言 | 入力 | Cop 別のコミット数 | `--commit=cop` の `lean_checks`（工程 19 → 20） |
| --- | --- | ---: | ---: |
| 2 | 標準ライブラリ | 115 | 16,619 → 21,639 |
| 2 | 30 gem | 126 | 19,396 → 25,250 |
| 59 | 標準ライブラリ | 124 | 64,776 → 68,925 |
| 59 | 30 gem | 133 | 85,673 → 91,216 |
| 60 | 標準ライブラリ | 124 | 64,698 → 68,841 |
| 60 | 30 gem | 133 | 85,673 → 91,216 |

既存の判定で決まらない組に合成を試す分、Lean への問い合わせ回数が増える。表は問い合わせ回数で、実行時間の比率は測っていない。

`1bb20b6` で工程 19 の 6 履歴を再検査しても、`f0371bb` と同じ結果と説明になった。`time.rb` と Matrix の最終コードと証明は、2 宣言なら前述の 2 ファイルで 1 宣言を使った場合、59 宣言なら同じ 59 宣言を使った場合と一致した。

### Matrix を含む 30 gem を 1 宣言で検証する

2 宣言で測った 30 gem の入力には、Open3 の宣言が対象にする `lib/open3.rb` は入っていない。そこで `1bb20b6` で `numeric-predicates` だけに減らし、全 Cop を最初から適用した。Cop 別に作った 126 コミットと一括 1 コミットのどちらでも、変更した **220 ファイルすべて**が `--verify=all` に通った。最終ツリーは `9b2463f8334e20bc9e74de336780423d70369bca`。

宣言のリストはコミットメッセージに含まれるので、2 宣言での実行とはコミット ID が異なる。このリストと ID の違いを除くと、各コミットのツリー、作成時の採否、検証時の証明はすべて一致した。`numeric-predicates` が両端の証明に残ったのは BigDecimal、GetoptLong、Matrix、OpenStruct、PStore の 5 ファイル。Matrix は `time.rb` と組み合わせた実験と同じコード、同じ証明になった。

### 二つの変更に絞った照合

- **BigDecimal 4.1.3**　[`math.rb` の 2 Cop](number-validation.ja.md#2-件だけで再現できる配布物)を `numeric-predicates,number:%` で実行した。変更順を逆にしても、一括 1 コミットでも、同じ最終ツリー `8af3abd1c85a842ca05ef57a09d8f4c413184e75` と同じ証明になった。対象は ISeq 3 と 23。`number:%` を外すと保留した。
- **`resolv.rb`**　59 宣言の履歴からそのファイルだけを取り出し、初版から 57 番目までの変更と、58 番目の `self.priority == 0` → `self.priority.zero?` の変更を両順序で組み合わせた。`single?`（152）と `alias_mode?`（471）を `numeric-predicates,number:priority` で検証でき、`number:priority` を外すと保留した。

### 残った 3 ファイル

[工程 21](mixed-frames.ja.md) でこのうち `pp.rb` と `optparse.rb` の両端を検証できた。以下は工程 20 の結果。

- **`pp.rb`**　`verbose, $VERBOSE = $VERBOSE, nil` を二つの代入に分ける変更と、別メソッドの `$>` を `$DEFAULT_OUTPUT` に変える変更が重なると保留した。代入の変更は `putnil` とローカル変数への書き込みの順を変え、`swap` が消える。
- **`optparse.rb`**　60 番目の `Style/ParallelAssignment` で、ブロック内の `has_arg, val = eq, rest` を二つの代入に分ける。`rest` は親フレームから読むため、[親との対応](frame-moves.ja.md)も必要になる。
- **GetoptLong 0.2.1**　59 宣言では `Style/YodaCondition` に続く 117 番目の `Style/NumericPredicate` で初めて保留した。例は `0 < arguments.length` → `arguments.length > 0` → `arguments.length.positive?`。二つの修正は同じ演算に及ぶ。2 宣言では最初の書き換えが選ばれない。

多重代入を単独で扱う [`Frames.execute`](../tool/flow_check/FrameMachine.lean) は `swap` をフレーム内の操作として実行する。一方、[`Stack.advance`](../tool/flow_check/BodyStack.lean) は命令の扱いを外部から指定できる。[Lean の対照例](../tool/flow_check/ComposedTests.lean)で `swap` だけを呼び出しとして扱わせると、片方は不正な呼び出しで停止し、もう片方は正常に戻った。これは二つのモデルの適用条件の差であり、MRI が `swap` で Ruby メソッドを呼ぶという観測ではない。`return` の検査はそのまま多重代入には適用しない。

## 検査の範囲

- [数値比較の境界](../tool/cop_audit/number_boundaries.rb)の 717 組で、数値比較だけの場合、別のメソッドで `return` も省く場合、数値比較を直接返す `return` も省く場合、別のメソッドで分岐も変える場合を比べた。各組 24 入力で数値比較を含むメソッドを実行し、実行差のあった 345 組はどの設定でも保留した。採用した 189 組は、ISeq の番号を除き数値比較の証拠が同じだった。残り 183 組は試した入力では差が出ず、検証は保留した。
- [計測用 MRI での呼び出し](../tool/flow_check/mri/composed_calls.rb) は別メソッドの 64 組と比較に隣接する復帰命令の 64 組、[分岐を含む例](../tool/flow_check/mri/scoped_polls.rb) 14 組で、途中の作用、例外、`retry`、`ensure`、割り込みを確認した。割り込みが起きないことを仮定した位置で実際に起きた場合は保証の範囲外となる。
- [実ファイルの対照例](../tool/cop_audit/check_composed.sh)では、一括コミットに続いて日付要素の順序、数値述語 2 か所、列番号、同名の `coerce` の各戻り値をそれぞれ変えた。6 通りとも `--verify=all` が該当ファイルを拒否した。
- [固定入力の再検査](development-cycle.ja.md#変更箇所に応じた検査)では、RuboCop 1.93.0、rubocop-rails 2.38.0、rubocop-rspec 3.11.0 の `-a` と `-A` 計 20,225 行（同じ組の重複を含む）、`rubocop -a` 後の標準ライブラリ 347 件、配布時の 349 件・678 件・228 件を 5 通りの宣言で調べた。計 19 組の記録で工程 19 との判定差は 0 件。347 件の採用数は宣言なしで 117 件、66 宣言で 272 件のまま。配布時の 3,177 組の個別判定と、実際の振る舞いを確認した本体 62 件・拡張 16 件の記録も一致した。
- [インストールした gem](../tool/cop_audit/check_installed.sh) を使って 2 ファイルで 2 Cop、全 Cop の両方を `numeric-predicates` だけで適用した。ソースツリーの検査器を指定した場合と同じツリーを得た。`rubocop -a` 後の 65 宣言の履歴を含め、`--verify=all` の証明も一致した。
- [MRI 内部データと Lean の読み取りの照合](lean-flow.md#照合の再現)では、上記の `time.rb` 8 版、Matrix 4 版の計 1,368 個の ISeq を検査した。通常のコンパイル（38,239 命令）と `specialized_instruction: false`（37,299 命令）の両方で一致した。別に、既存の 2,466 入力でも 92,751 個の ISeq、1,846,730 命令、363,837 オブジェクトを照合した。
- [実装 `1bb20b6` の CI](https://github.com/hanachin/queneau/actions/runs/52499601924) は Ruby、Lean ともに成功した。ローカルでも通常のテスト 270 件、Lean 連携のテスト 407 件、[制御フローの全探索](../tool/flow_check/exhaustive.rb) 50,625 組を検査した。追加した定理を含む [公理の一覧](../tool/flow_check/Axioms.lean)に `sorryAx` への依存はなかった。
