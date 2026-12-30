# 多重代入と別のメソッドの修正を一括で検証する

[開発計画](plan.ja.md) · [多重代入単独の検査](frame-moves.ja.md) · [工程 20 の結果](composed-methods.ja.md) · [再現手順](../tool/cop_audit/README.md#pprb-と-optparserb-の一括検証)

**`pp.rb` と `optparse.rb` で、Cop 別なら 69 コミットになる変更を一つにまとめ、`--verify=all` で検証できた。** 2 ファイルの最終ツリーは同じで、使った前提も Cop 別の検証と同じだった。多重代入を二つの代入に分ける変更には、どちらのファイルでも前提が要らなかった。

ここで数えた前提は `--assume` で指定した宣言。既定の比較条件は変えていない。今回増えたのは、一緒に検証できる修正の組み合わせ。`--verify=all` は初版と最終版をコンパイルし直す。Cop ごとの検証結果や修正の順序を渡す必要はない。

[`cb.arity` に使う数値の前提を `optparse.rb` の `arity` に絞った版](standalone-numbers.ja.md#pprb-と-optparserb-の修正で使う場合)でも、同じ 69 コミット分をまとめて検証できた。

## それぞれの変更に必要な前提

まず 3 Cop に絞った。ファイルごとに `Style/ParallelAssignment` と、別のメソッドを直す 1 Cop が関係する。

| ファイル | 前提を使わない代入の変更 | 別のメソッドの変更 | 別のメソッドで必要な宣言 |
| --- | --- | --- | --- |
| `pp.rb` | [`verbose, $VERBOSE = $VERBOSE, nil`](https://github.com/ruby/ruby/blob/30054fe83a46d4a413cff6267e25360513a45a3f/lib/pp.rb#L487) を分ける | [`PP.singleline_pp`](https://github.com/ruby/ruby/blob/30054fe83a46d4a413cff6267e25360513a45a3f/lib/pp.rb#L108) の省略時の出力先を `$>` から `$DEFAULT_OUTPUT` に変える | `global-alias:$>:$DEFAULT_OUTPUT` |
| `optparse.rb` | [`has_arg, val = eq, rest`](https://github.com/ruby/ruby/blob/30054fe83a46d4a413cff6267e25360513a45a3f/lib/optparse.rb#L1767) を分ける | [`OptionParser#callback!`](https://github.com/ruby/ruby/blob/30054fe83a46d4a413cff6267e25360513a45a3f/lib/optparse.rb#L1828) で `(arity = cb.arity) < 0` を `(arity = cb.arity).negative?` に変える | `numeric-predicates` |

前提が実際に成り立つかは別に確かめる必要がある。たとえば、`English` 未読み込みの環境では `PP.singleline_pp(:queneau)` の出力先が `nil` になった。`cb.arity` を整数以外の値に変えた場合にも差が出た。[実行結果と再現例](stdlib-observations.ja.md#一括で検証した版と-english-の読み込み)に、どの宣言に依存するかを記録した。

## 2 ファイルの履歴を作り直す

2026 年 12 月 29 日に MRI 4.1.0preview2（`30054fe83a`）、Prism 2.1.0、RuboCop 1.93.0、Lean 4.24.0 を使用した。基準は[工程 20 の終了時](https://github.com/hanachin/queneau/commit/a2f32e8e1e0ac5aa210eaafbfcde2cc00aefaddc)、検査器は[工程 21 の実装](https://github.com/hanachin/queneau/commit/44b98f253487535bf4cc10fabf540f95b77d4660)。MRI の配布時の `lib/pp.rb` と `lib/optparse.rb` から始めた。`rubocop -a` を先に実行していない。

設定は `TargetRubyVersion: 4.1`、`NewCops: disable`。全 Cop はこの設定で有効な RuboCop 本体の Cop を指す。`--lean --sources=iseq,flow,guards` に固定した。表の「Cop 別」は収束するまでのコミット数で、同じ Cop が別の周で再び直した分を含む。

| 範囲 | 指定した宣言 | Cop 別 | 一括 | 最終ツリー |
| --- | --- | ---: | ---: | --- |
| 3 Cop | 上の 2 個 | 3 | 1 | `b19d7ec46d5dac9ae04c1a12099c48d5fdfe1f27` |
| 全 Cop | なし | 65 | 1 | `7b9b15eb31613571af11d859b6f046dd8cfcec70` |
| 全 Cop | `numeric-predicates` | 66 | 1 | `d1ad0b5fe966c72865c1f0390f75d26e99c7e18e` |
| 全 Cop | 下の表で使った 11 個 | 69 | 1 | `e504bd236b89f3e2f4e89a33cfb0a084b4743c59` |
| 全 Cop | [工程 19 の 59 個](number-validation.ja.md#全-cop-を使うと何が残るか) | 69 | 1 | `e504bd236b89f3e2f4e89a33cfb0a084b4743c59` |
| 全 Cop | 59 個から `global-alias:` の 3 個を外した 56 個 | 69 | 1 | `7ce75d43ea06961d08338e90115a920a5ed6ab7e` |
| 全 Cop | 上の 56 個のうち使った 9 個 | 69 | 1 | `7ce75d43ea06961d08338e90115a920a5ed6ab7e` |
| 全 Cop | [工程 19 で比較した 60 個](number-validation.ja.md#全-cop-を使うと何が残るか) | 69 | 1 | `985ed33e0bdc2f9570ffbfda325a65950bdf3778` |

60 個の設定は、59 個で指定した Open3 のブロック引数の宣言を `number:i` に置き換え、`number:fraction_digits` も指定したもの。この 2 ファイルに限ると、`pp.rb` の `i == 0` を `i.zero?` に変える際に `number:i` を使った。[同じ引数名に頼った場合の限界](stdlib-observations.ja.md#二つのブロックが同じ引数名を使う場合)も残る。

宣言なしでは、両ファイルとも従来の `prism_guards` で検証できた。`numeric-predicates` を指定すると `optparse.rb` で比較の変更も入り、初版と最終版の組に新しい証明を使った。`pp.rb` で別名を使うには別途、読み出す値が同じだという宣言が要る。

配布時の 2 ファイルと上記の設定だけを含むリポジトリなら、次の 2 回で作成と再検証ができる。Bash で宣言に含まれる `$` をそのまま渡すため、単一引用符で囲んだ。

```sh
q=(queneau --lean --sources=iseq,flow,guards --explain
   '--assume=numeric-predicates,global-alias:$>:$DEFAULT_OUTPUT')
"${q[@]}" --commit=all --only=Style/NumericPredicate,Style/ParallelAssignment,Style/SpecialGlobalVars
"${q[@]}" --verify=all HEAD^..HEAD
```

`--only` が制限するのは修正案の生成。再検証には同じ比較条件と宣言を指定し、二つのコミットの内容を使う。両方のファイルで `matched_by` が `prism_composed` になり、多重代入の `requires` は空だった。[初版の作り方と照合手順](../tool/cop_audit/README.md#pprb-と-optparserb-の一括検証)もある。

この 1 コミットを `--verify=all` で再検証すると、`--lean` だけの場合や、2 宣言を指定しても `--sources=iseq,flow` の場合は保留になった。この組み合わせの合成には `guards` が必要になる。`guards` を含めても、数値比較の宣言だけなら `pp.rb` を、別名の宣言だけなら `optparse.rb` を保留した。両方の宣言を使うと、`--compare=warnings,empty-comments,comment-whitespace` を追加しても両端の証明は同じだった。

表の各行で同じ初版を二つ用意し、`--commit=cop` と `--commit=all` を別々に実行した。両方の履歴で `--verify=cop` と `--verify=all` を実行した。Cop 別の各親子の証明は作成時の `step` と一致し、両端の証明はどちらの履歴でも一括作成時の `complete` と一致した。

所要時間の参考値は、全 Cop・59 宣言で `--commit=cop` が 367 秒、`--commit=all` が 401 秒、その 1 コミットの `--verify=all` が 11 秒だった。`-j1 --explain` で検査器はビルド済み。他の検査を同じ環境で並行していたため、速度の比較には使っていない。

3 Cop のうち該当する 2 Cop だけを実行するために、各ファイルを一つずつ別のリポジトリにも置いた。工程 20 ではそれぞれ親子 2 組が通り、両端の検証と一括コミットは終了コード 2 で保留になった。工程 21 ではそれぞれ 1 コミットを作れた。最終ツリーは `pp.rb` が `2e37296619b7f0e36f0886453df758375ca6a145`、`optparse.rb` が `82baa599e9259950c91bce50e5f6080a23e9facf`。

### 宣言を減らして再検査する

全 Cop・59 宣言の両端で実際に使ったのは、`pp.rb` が 1 個、`optparse.rb` が 10 個だった。多重代入や到達しない末尾の削除には `requires: []` が付く。

| ファイル | 命令区間 | 内訳 | `--explain` が示した宣言 |
| --- | ---: | --- | --- |
| `pp.rb` | 2 | 代入 1、別名の読み出し 1 | `global-alias:$>:$DEFAULT_OUTPUT` |
| `optparse.rb` | 25 | 代入 1、復帰命令の後の削除 4、前提を使う変更 20 | `numeric-predicates`、`string-concatenation`、`string:s`、`string:pretty_head`、`program-name-alias`、`endless-slice`、`global-alias:$!:$ERROR_INFO`、`utf8:sub`、`utf8:ljust`、`utf8:r` |

この 11 個だけで初版から全 Cop をかけ直した。59 個を指定したときと 69 回すべてのソースの変更と証明が一致した。`--commit=all` での Lean への問い合わせは 12,630 回から 7,199 回になった。指定した宣言はコミットメッセージに残るので、同じ最終ツリーでもコミット ID は異なる。

`English` の別名を許す 3 宣言を外すと、56 個のうち実際に使ったのは 9 個だった。9 個でやり直すと、56 個のときと 69 回すべての変更と証明が一致した。11 個の版との違いは `$>` と `$!` の読み出し計 8 か所で、[実行結果にも差が出た](stdlib-observations.ja.md#一括で検証した版と-english-の読み込み)。`--commit=all` での問い合わせは 12,377 回から 6,704 回になった。`pp.rb` は前提を使わず、9 個はすべて `optparse.rb` の変更に必要だった。

`English` に依存する別名を許さずに全 Cop を試したときのコマンドは次のとおり。初版から始め、`--only` は指定しなかった。`program-name-alias` は `$0` と `$PROGRAM_NAME` の組に使った。この 9 個の宣言は、ほかのプロジェクトでも成り立つとは限らない。

```sh
q=(queneau --lean --sources=iseq,flow,guards -j2
   --assume=numeric-predicates,string-concatenation,string:s,string:pretty_head,program-name-alias,endless-slice,utf8:sub,utf8:ljust,utf8:r)
"${q[@]}" --commit=all
"${q[@]}" --verify=all --explain HEAD^..HEAD
```

さらに、`pp.rb` だけに 1 個、`optparse.rb` だけに 10 個を指定して別々に実行した。それぞれ 43 コミット分と 52 コミット分の修正を一つにまとめられた。両ファイルを同時に扱ったときと、ファイルごとに見た中間版の列と各証明が一致した。同じ回に両ファイルを直すことがあるので、合計は 69 を超える。

ファイルごとに該当する宣言だけで `--verify=all` を実行すると同じ証明になった。そこから一つずつ外す 11 通りはすべて保留した。`string-concatenation` を外すときは、これを必要とする `string:` と `utf8:` の 5 個も外した。9 個の版でも同様に、一つずつ外す 9 通りをすべて保留した。この検査で他の証明方法の可能性までは排除していない。

3 Cop、全 Cop の 1・9・59・60 宣言の各実行で、親子の検証に使った宣言を使用順に集めてファイルごとに再検証した。10 回中 7 回はそのまま同じ説明になった。残りの 3 回は `optparse.rb` の `assume` と `contracts` の並びだけが違い、宣言と出所の組、各命令区間の説明は一致した。

親子の検証と一括の検証では、その前に適用した修正によって命令位置が動く。たとえば `optparse.rb` の多重代入は親子で 192、一括で 203 から始まった。前後の命令、同じ ISeq 内の区間の長さ、読み書きするスロット、宣言とその出所を照合した。`$0` の読み出し 4 か所では、親子が一般の `global-alias`、一括が `program-name-alias` の規則を選んだ。[どちらの検査](../tool/flow_check/SiteGlobals.lean)も `$0` と `$PROGRAM_NAME` の同じ組を `program-name-alias` で許可した。

### 適用順序と履歴の途中を変えた場合

3 Cop を一つずつ適用する順序を 6 通り試した。いずれも同じ最終ツリーと同じ両端の証明が得られた。各履歴で途中の版を始点や終点にできる全 6 区間、延べ 36 区間の `--verify=all` が成功した。同じ変更集合の組をまとめると 19 組あった。通常の順序と逆順の検査では、並列数 1 と 2、`--explain` の有無も比べた。説明を除く判定と生成物は変わらなかった。

次に全 Cop・59 宣言の 69 コミットを、初版を含む 70 版の履歴として調べた。[`verify_intervals.rb`](../tool/cop_audit/verify_intervals.rb) で始点と終点が異なる全 2,415 区間について、それぞれ `--verify=all` を実行した。工程 20 では 1,200 区間が通り、1,215 区間を保留した。工程 21 では全 2,415 区間が通った。従来通っていた 1,200 区間は、説明を含む結果が一致した。新たに通った 1,215 区間では、すべてで多重代入の修正に `requires: []` が付いた。

延べ 4,770 ファイルで、始点と終点のソースのハッシュ、それぞれの親子の証明で使った宣言の和集合を両端からの結果と照合した。宣言の増減はなかった。実測時間は工程 20 が約 86 分、工程 21 が約 151 分だった。`--explain` を付けた。保留時の記録には最初に保留したファイルだけが、検証できた区間では変更した全ファイルが含まれる。

どの変更が重なると判定が変わったかは、Cop 別の履歴からも確かめられる。

| 順番 | Cop | `pp.rb` | `optparse.rb` |
| ---: | --- | --- | --- |
| 33 | `Style/NumericPredicate` | 変更なし | 数値の述語 |
| 34 | `Style/ParallelAssignment` | 同じフレーム内の代入 | 親フレームを読む代入 |
| 43 | `Style/SlicingWithRange` | 変更なし | 範囲の終端の省略 |
| 45 | `Style/SpecialGlobalVars` | 出力先の別名 | プログラム名と例外の別名 |
| 46 | `Style/StringConcatenation` | 変更なし | 文字列の連結 |

34 番目を含むのは、始点 34 通りと終点 36 通りの 1,224 区間。33 番目の直後から始めて 34〜42 番目で終える 9 区間は、`optparse.rb` の代入と前提を使う変更が重ならない。残りの 1,215 区間は両方を含む。このうち 850 区間では、45 番目の変更も入るため `pp.rb` でも合成が必要になる。ファイルごとの件数は重複する。

## Lean が確かめること

以前の[複数メソッドの証明](composed-methods.ja.md#残った-3-ファイル)では、外から与える実行モデルが `swap` も呼び出しとして扱える。多重代入で `swap` が消える場合、このモデルのままでは同じ実行になるとは言えない。そこで、両版ともローカルな命令を直接実行する [`Frames.advance`](../tool/flow_check/FrameMachine.lean) の上で、代入と別のメソッドを一緒に扱った。

```mermaid
flowchart TD
    A["初版の IBF"] --> B["同じ番号の ISeq を対応付ける"]
    Z["最終版の IBF"] --> B
    B --> C["代入を分けた ISeq<br/>命令と親子のアドレスを照合"]
    B --> D["別のメソッド<br/>変更区間と必要な前提を照合"]
    B --> E["他のすべての ISeq<br/>命令と遷移先を照合"]
    C --> F["呼び出し、復帰、例外処理の関係をつなぐ"]
    D --> F
    E --> F
    F --> G["両端の実行、割り込み確認、残る命令の入力を比較"]
```

[`Mixed.checked`](../tool/flow_check/FrameComposition.lean) は各 ISeq に一つの検査方法を割り当てる。`Mixed.separate` により、代入を移す ISeq は別のメソッドの宣言に依存できない。1 個の ISeq の中で多重代入を分け、さらに数値比較を変える場合は、この証明の範囲外にした。両版の命令位置の順序、任意引数の入口、分岐、例外処理表、親とブロックの参照を同じ対応表で照合する。

同じ ISeq でも、代入以外で複数の変更を扱える場合がある。全 Cop の例では `optparse.rb` の [`parse_arg`](https://github.com/ruby/ruby/blob/30054fe83a46d4a413cff6267e25360513a45a3f/lib/optparse.rb#L580)（ISeq 113）で `return arg[s.length..-1], m` を `[arg[s.length..], m]` に直した。範囲の変更は `[143,153)` から `[143,152)`、復帰命令を含む末尾の変更は `[157,160)` から `[156,157)`。`Mixed.disjoint` は二つの区間が両版で重ならないことを示す。`endless-slice` は範囲の変更だけに使い、復帰命令の割り込み確認に渡る PC は 158 と 157 になる。

### 代入直後の状態

ISeq 番号と位置は 3 Cop の 2 ファイルの例。位置はソースの行番号ではなく、ISeq の先頭から数えたワード位置。区間の右端は次の命令を指す。

| 対象 | 初版 | 最終版 | 次の命令への入力 |
| --- | --- | --- | --- |
| `pp.rb` の ISeq 0 | `[105,109)` で `putnil, swap, setlocal_WC_0` | `[105,108)` で `setlocal_WC_0, putnil` | `verbose` に元の値を保存した状態で、`$VERBOSE` に `nil` を書く |
| `optparse.rb` の ISeq 156 | `[203,208)` で `getlocal_WC_1, swap, setlocal_WC_0` | `[203,207)` で `setlocal_WC_0, getlocal_WC_1` | `has_arg` に `eq` を保存した状態で、親の `val` に `rest` を書く |

[`transfer_of_load`](../tool/flow_check/FrameMove.lean) と `Mixed.at_store` は、書き込み先と独立な値を読めるときに、両版が実際にどの状態で次の命令へ進むかを示す。スタックの残り、他のローカル変数、`self`、外界の状態、割り込みの記録も同じになる。状態が不正な場合はファイル全体の定理で扱う。

`optparse.rb` では親の `parse_in_order` は ISeq 59。`rest` は親のスロット 0、`has_arg` はブロックのスロット 0 で、同じ番号でも保存場所が違う。[`Parent.valid`](../tool/flow_check/FrameParent.lean) は両版の所有関係、変数表、捕捉属性、直後の書き込み先（親のスロット 1）を照合する。`Mixed.next_write` は、両版で親への書き込みに渡る状態全体を記録することを示す。親の値が繰り返しの間に一定だとは仮定しない。

### 別のメソッドと一緒に実行する

1. [`Mixed.visible`](../tool/flow_check/FrameContracts.lean) は、宣言を使う命令区間がその外にある操作を隠さないことを示す。前提は該当する命令に到達するたびに、その時点の入力に対して必要になる。
2. [`Trace.actual`](../tool/flow_check/FrameTrace.lean) は、比較のために入力を記録する範囲を変えても、元の実行が変わらないことを示す。変更区間内の操作は各規則の条件で比較する。区間外では呼び出し、親やグローバルへの書き込みなど、ローカル操作以外の入力を記録する。割り込みの記録は区間内も保持する。
3. `Mixed.binary` と `Trace.agreement` は、通常の入口と任意引数の入口から、復帰、例外、無限実行、不正な状態での停止、割り込み確認と記録した入力の有限な接頭列を比較する。呼び出し元への復帰、`rescue`、`ensure`、`retry` を含む。前提が偽だった場合の等価性や、MRI 本体と実行モデルの一致までは証明しない。

別の例で、`n = xs.length` に続く `n == 0` を `n.zero?` に変えた。[`Mixed.Numbers.receipt`](../tool/flow_check/FrameNumbers.lean) は、提案時に補った変数名について、両版の代入元と読み出しを照合する。`number:n` は不要。`length` の結果が数値として振る舞うことは依然として `numeric-predicates` に依存する。

宣言を使う区間の中の呼び出しは、既存の規則が扱う一つの操作として実行できることが条件になる。そこで検証対象の別の ISeq に制御を移す実行は扱わない。区間外の呼び出しは、実際に別のメソッドに入る場合もある。代入を分けた箇所の `swap` やローカル変数の操作は、呼び出しとして外に渡さない。

[実行時の条件](../tool/flow_check/FrameEntry.lean)も比べた。`opt_new` がない入力では `Mixed.process` が二つの実行モデルの各ステップを対応付け、`Mixed.conditions_iff` が新しいモデルに必要な条件と、従来のモデルで同じ変更区間を訪問する際の条件が同値であることを示す。`Mixed.of_existing` により、この対応表に対して従来の合成で使った条件があれば足りる。外部の呼び出しを一つの操作として扱う入口別の報告には追加の条件がある。割り当てに二つの遷移先を持つ `opt_new` があるときは、この報告と変数名を補う探索を見送る。宣言を直接照合する証明では、変更区間外の `opt_new` は両方の遷移先を扱う。3 Cop の組では `pp.rb` は 133 ISeq の 139 入口、`optparse.rb` は 264 ISeq の 312 入口を列挙できた。

## 境界の検査

[Lean のテスト](../tool/flow_check/FrameTests.lean)では、分岐先、任意引数の入口、例外処理表、`swap` のイベント、親の番号、ブロックを作る呼び出し、捕捉属性を一つずつ変えた。[外部の処理が `swap` を横取りする例](../tool/flow_check/ComposedTests.lean)でも、フレームを扱う実行モデルはその命令を自分で処理した。同一 ISeq に代入と前提を使う変更が両方ある場合や、別のメソッドの同名変数に根拠を流用する場合は[結合テスト](../test/lean_composed_check.rb)で保留を確認した。

[数値比較の境界](../tool/cop_audit/number_boundaries.rb)では、数値比較に渡す入力を二つの多重代入に通した。一つは同じフレームに書き込み、もう一つはブロックから親の変数を読んで親の別の変数に書き込む。717 組をそれぞれ 24 入力で実行すると、戻り値、途中の記録、例外のいずれかが変わった 345 組（入力ごとに数えると 3,756 件）はすべて保留になった。残る 372 組のうち 189 組を採用した。同じ組を工程 20 の検査器で比べると、多重代入を加えた場合は全件を保留した。工程 21 では多重代入を加える前後で [717 組の判定と数値の根拠](../test/lean_numbers_check.rb)が一致した。

[Git の対照例](../tool/cop_audit/check_composed.sh)は、検証に通った一括コミットの後に修正を 1 個追加した。`pp.rb` は元の読み出し、代入する `nil`、出力先の 3 通り、`optparse.rb` は読み出す親の変数、ブロック内の書き込み先、親への書き込み先、数値の述語の 4 通り。初版から改変後までの検証では 7 通りとも該当ファイルを保留した。

別の対照例では 3 Cop の最終版に至る途中で、`pp.rb` の `verbose = $VERBOSE` を `verbose = $DEBUG` に、または `optparse.rb` の `val = rest` を `val = opt` に変え、次のコミットで戻した。どちらも `--verify=cop` は親子の違いを検出し、`--verify=all` は両端から元と同じ証明を返した。ステージした別の変更と作業ツリーだけに置いた構文エラーはどちらの検証にも影響せず、そのまま残った。

[計測用 MRI](../tool/flow_check/mri/mixed_frames.rb)では、1 ファイルに二つの代入と二つの別メソッドを置いた。[同じ入力](../tool/flow_check/mri/mixed_frame_fixture.rb)で通常実行、2 回目に親の変数を更新、再試行、例外の 4 通りを作った。割り込みの注入なしと 7 か所での注入、命令の特殊化あり・なしの組み合わせで 64 組。結果、記録した作用と割り込み確認が両版で一致した。

- 2 回目の `length` の中からコールバックを呼ぶと、`rest` が 17 から 19 に変わる。特殊化なしの実行で読み取った IBF を検証し、`setlocal_WC_1` が実際に受け取った値が 17、19 の順になったことを両版の記録で照合した。
- 64 組のほかに、2 回目だけ前提を崩す対照例も試した。`length` が `nil` を返すと、変更後だけ `zero?` が `NoMethodError` を投げた。出力先の別名を別の変数に付け直すと、2 回目の出力先が変わった。

### MRI の内部データとの照合

[計測用 MRI と Lean で読み取った結果](lean-flow.md#照合の再現)を比較した。`pp.rb` と `optparse.rb` は、配布時、3 Cop、全 Cop の宣言なし・1 個・2 個・56 個・59 個・60 個の計 8 通り。2 個は数値比較と Open3 のブロック引数に関する宣言で、1 個のときと同じコードになる。表は重複を含む入力ごとの延べ数。

| 入力 | ISeq | 通常の命令数 | `specialized_instruction: false` の命令数 |
| --- | ---: | ---: | ---: |
| 2 ファイル × 8 通り | 3,176 | 59,929 | 58,873 |
| 配布時の標準ライブラリ 35 ファイル | 2,316 | 51,626 | 49,913 |
| 同じ 35 ファイルに全 Cop・59 宣言を適用 | 2,316 | 50,916 | 49,587 |
| 既存の 2,466 入力 | 92,751 | 1,846,730 | 1,759,310 |

どちらのコンパイル設定でも、すべての入力について、Lean で読み取ったデータと同じ設定の MRI 内部のデータが一致した。

## 工程 20 と同じ入力での比較

### 標準ライブラリと 30 gem

[工程 19 で作成した履歴](number-validation.ja.md#全-cop-を使うと何が残るか)を[工程 20](composed-methods.ja.md#工程-19-の履歴を再検査した結果)と同じ設定で再検査した。ライブラリ 35 ファイルのうち 32 ファイル、別に集めた 30 gem の 220 ファイルに変更があった。ここで「途中」は、工程 19 で両端を検証できなかったファイルについて、[`declared_history.rb --recheck`](../tool/cop_audit/declared_history.rb) で初版と各変更後の版を比較した組を指す。上の全区間とは分母が違う。

| 宣言 | 標準ライブラリの両端 | 標準ライブラリの途中 | 30 gem の両端 | 30 gem の途中 |
| --- | ---: | ---: | ---: | ---: |
| 2 個 | 31 → 32 / 32 | 50 → 76 / 76 | 220 / 220 | 51 / 51 |
| 59 個 | 30 → 32 / 32 | 202 → 247 / 247 | 219 / 220 | 93 / 94 |
| 60 個 | 30 → 32 / 32 | 198 → 248 / 248 | 219 / 220 | 93 / 94 |

2 個は `numeric-predicates` と [Open3 の特定のブロック引数に対する宣言](number-scope.ja.md)。この設定では `optparse.rb` だけが新たに通った。60 個には [PP でも使われる `number:i`](stdlib-observations.ja.md#二つのブロックが同じ引数名を使う場合)を含む。どの設定でも、従来通った組の判定と証明はすべて一致した。

59 個の場合、`optparse.rb` では 60 番目の `Style/ParallelAssignment` から 29 組、`pp.rb` では 75 番目の `Style/SpecialGlobalVars` から 16 組が新たに通った。60 個の場合は `pp.rb` の数値比較も変わるので、同じ 60 番目の多重代入から 21 組が新たに通った。ファイルごとに初版との比較が通り始めた位置は、どの組み合わせで多重代入と別の変更が初めて重なったかによって異なる。

### 修正案の生成からやり直した結果

各設定で配布時のファイルに戻し、`--commit=cop` と `--commit=all` の両方を実行した。工程 20 で作った Cop 別のコミット ID、各修正案の採否、親子の証明、Lean への問い合わせ回数は 6 通りすべてで変わらなかった。

| 入力 | 宣言数 | Cop 別のコミット数 | 一括の作成と検証 | Cop 別の最終ツリー |
| --- | ---: | ---: | --- | --- |
| 標準ライブラリ | 2 | 115 | 成功 | `edc78c5cddd3af50bb00a0b9dd14a57dc9706af9` |
| 標準ライブラリ | 59 | 124 | 成功 | `b69af82d9ccfeef2701b69bdcf147f598d9c06ea` |
| 標準ライブラリ | 60 | 124 | 成功 | `4d4cd368c7c269da6678fa73dbbc543d41b0a53f` |
| 30 gem | 2 | 126 | 成功 | `9b2463f8334e20bc9e74de336780423d70369bca` |
| 30 gem | 59 | 133 | 保留 | `49cfd1af9b4ed10c3fb44527159b16b62441b83a` |
| 30 gem | 60 | 133 | 保留 | `49cfd1af9b4ed10c3fb44527159b16b62441b83a` |

成功した 4 通りでは、一括 1 コミットのツリーが上の表と一致した。標準ライブラリでは `pp.rb` と `optparse.rb` の最終コードと両端の証明も、同じ宣言で 2 ファイルだけを対象にしたときと一致した。59 宣言で 35 ファイルを対象にした場合、`--commit=all` は約 25 分、`--verify=all` は約 20 秒だった。

保留の 2 通りでは一括コミットは作られず、作業ツリーは初版のままだった。[ファイルを分けて検証](../tool/cop_audit/verify_groups.rb)すると、219 ファイルだけをまとめたコミットは両方の検証方法で通り、残りの 1 ファイルは単独でも両端を検証できなかった。

[GetoptLong 0.2.1](composed-methods.ja.md#残った-3-ファイル) では、`0 < arguments.length` を `arguments.length > 0` に変えた後、`arguments.length.positive?` に変える。同じ比較を二つの Cop が順に直す。工程 21 では両端から独立した二つの区間を取り出せずに保留した。[工程 22 では一つの区間の中で二つの証明をつないだ](ordered-predicates.ja.md)。

### その他の回帰検査

[工程 20](composed-methods.ja.md) の `time.rb` と Matrix の 52 コミット（1 宣言）、56 コミット（59 宣言）、`rubocop -a` を適用した標準ライブラリの 20 コミット（65 宣言）についても、Cop 別と一括の両方の履歴で `--verify=cop`、`--verify=all` を再実行した。12 回とも以前と同じ説明と判定になった。

[個別の修正案の比較](../tool/cop_audit/README.md#同じ入力で二つの検査器を比較する)では、工程 20 で差がなかった工程 19 の固定記録と照合した。以下の 4 組と、[配布時の標準ライブラリ 349 件、20 gem の 678 件、別の 10 gem の 228 件](number-validation.ja.md) にそれぞれ 5 通りの宣言を使った 15 組の計 19 組で、判定差は 0 件。今回増えたのは複数の修正を含む版の組で、これらの入力に対する個別の採用件数は変わらなかった。

| 入力 | `-a` の入力数 | `-A` の入力数 | 比較に使った宣言数 | 所要時間 |
| --- | ---: | ---: | ---: | ---: |
| RuboCop 1.93.0 の公式 spec | 6,885 | 10,231 | 0 と 160 | 172 秒 |
| rubocop-rails 2.38.0 の公式 spec | 652 | 1,581 | 0 と 193 | 41 秒 |
| rubocop-rspec 3.11.0 の公式 spec | 401 | 475 | 0 と 193 | 17 秒 |
| `rubocop -a` 実行後の標準ライブラリ | — | 347 | 0 と 66 | 184 秒 |

公式 spec の 20,225 行には `-a` と `-A` の間で重複がある。標準ライブラリ 347 件は、宣言なしで 117 件、66 宣言で 272 件を採用した。別に、配布時の 3,177 組の個別判定と、実行結果を比較する[本体の例](../tool/cop_audit/README.md#本体の反例を再検査する) 62 件・[拡張の例](../tool/cop_audit/README.md#rails-と-rspec-の反例と対照例を再検査する) 16 件も既存の記録と一致した。

[実装の CI](https://github.com/hanachin/queneau/actions/runs/52562910101) では Ruby と Lean のジョブが成功した。ローカルでは通常のテスト 270 件、Lean と Ruby の結合テスト 413 件、[制御フローの全探索](../tool/flow_check/exhaustive.rb) 50,625 組を検査した。[公理の確認](../tool/flow_check/Axioms.lean)と実験用テストの出力 616 件では `propext`、`Classical.choice`、`Quot.sound` だけが現れ、`sorryAx` はなかった。

[インストール後の検査](../tool/cop_audit/check_installed.sh)では、最初から `require 'English'` のある例に多重代入 2 個と別メソッドの修正 2 個を含めた。`number:n` を宣言せずに初版と最終版を比較できた。配布時の 2 ファイルにもインストールした `queneau` で冒頭の 3 Cop を適用した。ソースツリーから実行したときと一括コミットの ID が一致し、`--verify=all` でも同じ証明を得た。全 Cop では宣言が 11 個と 9 個の 2 通りで、`--explain` を外して `-j2` で一括コミットを作り、`--explain` 付きで再検証した。各 69 回の修正の採否、一括コミットの ID、再検証での証明がソースツリーでの結果と一致した。
