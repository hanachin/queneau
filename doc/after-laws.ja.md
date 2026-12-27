# 前提を指定しても保留した 125 件

[既定での測定](validation.md#rubocop--a-後に取り込めた--a-の修正) · [4 種類の前提](assumption-laws.ja.md) · [実行結果が変わった例](stdlib-observations.ja.md) · [125 件の一覧](after-laws.csv)

**125 件のうち、特殊変数の別名 4 件、Hash の別名 3 件、末尾までの切り出し 5 件が、[3 種類の前提を指定した検証](aliases-and-slices.ja.md)で通りました。** ここでは、その前提を加える前の 125 件を起点に内訳と候補を示します。文字列の名前を指定して 9 件が追加で通った実験は別に集計しました。

## 125 件と 123 件の関係

MRI 4.1.0preview2（`30054fe83a`、Prism 2.1.0）、Linux x86_64、RuboCop 1.93.0、Lean 4.24.0 で測定しました。配布物の `lib/*.rb` 35 ファイルから US-ASCII 指定の 3 ファイルを除いた 32 ファイルが集計対象です。

1. `rubocop -a` の後に Unsafe の候補が 347 件あり、既定の Queneau が 118 件を採用しました。
2. 残る 229 件を[名前も追加指定した条件](assumption-laws.ja.md#再現手順)で 1 件ずつ比較し直すと、104 件を採用し、25 Cop の **125 件**を保留しました。保留理由はコメント 11 件、ISeq 114 件です。
3. 同じ条件で全 Cop を変更がなくなるまで実行し、もう一度 RuboCop で数えると **123 件**でした。ファイル、行、列、Cop を照合すると、`time.rb:193` の `0 < off` と `bundled_gems.rb:254` の `size > 0` に対する別提案だけが消えていました。どちらも `Style/NumericPredicate` で先に直った式です。

### Cop 別の内訳

| Cop | 個別保留 | 収束後 | 主な違い |
| --- | ---: | ---: | --- |
| `Style/SpecialGlobalVars` | 22 | 22 | `$0` の別名 4、`English` の別名だけ 12、読み込みも追加 6 |
| `Style/StringConcatenation` | 16 | 16 | 動的な式から始まる連結 15、匿名クラスの名前 1 |
| `Style/SafeNavigation` | 14 | 14 | ローカル変数 4、インスタンス変数 4、呼び出しの回数が減るもの 6 |
| `Style/MutableConstant` | 11 | 11 | 更新時の例外 5、凍結状態 5、オブジェクトの同一性 1 |
| `Style/AccessModifierDeclarations` | 10 | 10 | コメント 7、末尾の定義 2、定義順の変更 1 |
| `Style/YodaCondition` | 8 | 7 | 左右の交換 6、`Timeout` の比較 1、別提案 1 |
| `Style/SymbolProc` | 6 | 6 | ブロックの引数の渡し方とメソッド呼び出し |
| `Style/SlicingWithRange` | 5 | 5 | `i..-1` と `i..` |
| `Lint/Loop` | 3 | 3 | 後置条件のループをブロックに変更 |
| `Style/GlobalStdStream` | 3 | 3 | 標準入出力の差し替え |
| `Style/HashEachMethods` | 3 | 3 | Hash を想定できるもの 2、実際には配列 1 |
| `Style/PreferredHashMethods` | 3 | 3 | `has_key?` と `key?` |
| `Style/RedundantInterpolation` | 3 | 3 | 直後に加工 2、呼び出し元に渡す文字列 1 |
| `Style/ClassAndModuleChildren` | 2 | 2 | 定数探索とクラス・モジュールの再オープン |
| `Style/CommentedKeyword` | 2 | 2 | コメントの削除 |
| `Style/FrozenStringLiteralComment` | 2 | 2 | マジックコメントの追加 |
| `Style/IdenticalConditionalBranches` | 2 | 2 | 合わせて 1 つの式を移動 |
| `Style/InfiniteLoop` | 2 | 2 | `while true` と `Kernel#loop` |
| `Style/NumericPredicate` | 2 | 2 | `casecmp`、`Timeout` の引数 |
| `Lint/InheritException` | 1 | 1 | `rescue` の捕捉範囲 |
| `Lint/RedundantSafeNavigation` | 1 | 1 | `nil.respond_to?` の呼び出しが増える |
| `Style/CaseLikeIf` | 1 | 1 | `match?` と正規表現による `case` |
| `Style/ClassEqualityComparison` | 1 | 1 | `class ==` と `instance_of?` |
| `Style/InverseMethods` | 1 | 1 | 時刻の比較の否定 |
| `Style/ZeroLengthPredicate` | 1 | 0 | `size > 0` に対する別提案 |
| **合計** | **125** | **123** | |

## 現行の検査器で指定を追加した結果

222 件を採用した版のコピーに、次の指定で `Style/StringConcatenation` だけをかけました。

```sh
queneau --only Style/StringConcatenation \
  --assume=string-concatenation,utf8:first,utf8:fullpath,utf8:last_match,utf8:join,utf8:sub,utf8:ljust,utf8:r,utf8:f \
  --diff
```

**6 ファイルの 9 件が通り、累計は 231 / 347 件（66.6%）です。** 実験用リポジトリで `--commit` と同じ指定での `--verify` が成功し、Unsafe の残数は 114 件でした。対象は `bundled_gems.rb` の 1 件、`fileutils.rb` の 1 件、`ipaddr.rb` の 2 件、`open-uri.rb` の 1 件、`optparse.rb` の 3 件、`rubygems.rb` の 1 件です。

この指定は測定用です。たとえば `utf8:first` は該当する `first` の結果をすべて UTF-8 と仮定します。`Array#first` の一般的な性質としては成り立ちません。適用範囲をコード上の個々の利用箇所に狭めることに価値があります。

| 独立した追加実験 | 増える件数 | 実際に確認した制約 |
| --- | ---: | --- |
| 上の 9 件に `utf8:sw` を追加 | 1 | バイナリのオプション名を渡すと `OptionParser#candidate` の結果が ASCII-8BIT から UTF-8 に変わった |
| さらに `utf8:[]` を追加 | 2 | この MRI の `RbConfig::CONFIG` のパスは ASCII-8BIT |
| `utf8:_reverse` を追加 | 3 | `IPAddr` の 3 箇所で US-ASCII から UTF-8 に変わった |
| `numeric-predicates,number:sec,number:casecmp` | 2 | `Complex` で例外のメソッド名が変わる。`casecmp` は `nil` を返せる |

[実行例と入力の範囲](stdlib-observations.ja.md)を別に記録しています。上の表の 8 件は 231 件に含めていません。

## 前提の候補と検証結果

最初の 12 件は Lean 4 で検証しました。以降の表と箇条書きは、前提が成立し、それを使える検査を実装した場合の候補数です。

### 命令列の差を狭い範囲に限定できた 12 件

| 件数 | 前提 | 検査器で照合するもの |
| ---: | --- | --- |
| 4 | `$0` と `$PROGRAM_NAME` は同じ保存先を指し、実行まで別名の変更がない | `getglobal` の参照名だけが変わること |
| 3 | 対象の Hash の `has_key?` と `key?` は同じ実装を呼び、呼び出し名を観測しない | `send` のメソッド名だけが変わり、レシーバー、キー、呼び出し形式が同じこと |
| 5 | 普通の配列か文字列に整数の開始位置を使い、範囲の生成に副作用がない | `putobject -1` が `putnil` に変わり、直後が両側とも `newrange 0` と 1 引数の `[]` であること |

全 12 件で、前後のファイル全体を Prism の `specialized_instruction: false` でコンパイルしました。[命令の差を調べるスクリプト](../tool/cop_audit/operand_changes.rb)では、`ISeq#to_a` の位置由来の項目などを除き、ラベルを出現順に対応させると、表の差だけが残りました。例外処理表にも現れる同じブロックは同じ変更として扱いました。この Ruby での調査をもとに、[Lean 4 での命令の照合と条件付きの証明](aliases-and-slices.ja.md#lean-で確認すること)を追加しました。型や呼び出し先、割り込み、例外を含む実行の一致は未証明です。[独自の `to_int` で範囲生成の例外が変わる例](guard-laws.ja.md#ほかの修正を保留した理由)があります。

### 値の型、戻り値、評価回数についての条件

| 件数 | 必要な前提と検査 |
| ---: | --- |
| 6 | 左右を入れ替える 6 件。文字列 1、整数 3、クラス間の継承関係 2。逆向きの演算が同じ値を返し、片側の定数読み出しを移動しても定数探索、例外、評価効果に差がない。継承関係がないときの `nil` も保持する |
| 1 | `File.mtime` が返す時刻は全順序で、`!(a > b)` と `a <= b` の値と効果が一致する。NaN を含む比較全般には広げない |
| 1 | `class`、`==`、`instance_of?` が通常のクラス同一性を調べ、`URI::HTTPS` の解決を含む評価の差がない |
| 6 | 配列の `map`、`collect`、`each` が毎回 1 引数を渡す。公開メソッドを同じ引数で呼び、`Symbol#to_proc`、refinement、ブロック自体の観測による差がない |
| 2 | Hash が同じ順序で列挙され、未使用のキーか値を省ける。`OpenURI` のオプションと `Resolv` の `@name2addr` が対象。可変長引数でできた配列 1 件は除く |
| 4 | ローカル変数 `not_style`、`single_options`、`s`、`now` が読み出し時に `false` にならない。後続が真偽だけを見る場合はさらに弱い条件で足りる可能性がある |
| 4 | `@short`、`@long` が `false` にならず、連続する読み出しで値が変わらない。`false` を渡した実行例では両方のメソッドで差が出た |
| 1 | `nil.respond_to?(:timeout_after)` が副作用なく偽になり、分岐だけが結果を使う。`nil` と `false` を値として交換する一般則にはできない |
| 2 | `lstat` と `lstat!` が真のとき、2 回目は同じキャッシュを読み、例外と観測できる効果がない |
| 2 | オプションの Hash を同じキーで読み直しても値が変わらず、`false` をとらない。デフォルト Proc や独自の `[]` による作用がない |
| 2 | `Etc.getpwnam` と `Etc.getgrnam` を読み直しても必要な UID、GID が同じで、外部の更新、例外、副作用がない。OS の利用者・グループ情報への前提が必要 |
| 2 | `banner` の補間の結果を直後の `sub` または `split` でだけ利用する。通常の文字列の内容とエンコーディングが同じで、参照の違いを観測しない。外部へ `yield` する 1 件は除く |

### 定義の順番と制御フロー

- **末尾の `private def` 2 件**。`tempfile.rb` と `timeout.rb` で、同じ定義先と最終的な可視性を保ち、定義時の `method_added` などから途中の可視性を観測しないことが必要です。ほかの定義をまたぐ移動は除きました。
- **共通の末尾を移動する 2 件**。`pp.rb` で 2 件を一緒に適用すると、どちらの分岐でも `q.pp self[i]` を 1 回実行します。片方だけなら回数が変わります。ここでは[分岐の合流と割り込みの検査](control-flow.md#反例と実行確認)が課題です。2 件で 1 組と数えます。

### 読み込み順や実行環境に依存する 21 件

- **`English` の別名 12 件**。[読み出し先を宣言する検査](global-aliases.ja.md)を追加しました。`$~`、`$!`、`$>` と対応する別名が使用時に同じ保存先を指すことが条件です。12 件とも `getglobal` の名前以外は上の診断で一致しました。事前読み込みを外すと[同梱テストの結果が変わりました](stdlib-observations.ja.md#ruby-同梱のテストでの確認)。
- **`require 'English'` も追加する 6 件**。上の条件に加え、ロードの失敗、フック、別名の再設定、`$LOADED_FEATURES` の変化が観測結果に影響しないことが必要です。一括で読み込みと利用箇所を検証する方が、別名だけの修正を先にコミットするより扱いやすくなります。
- **標準入出力 3 件**。読み出し時に `STDOUT` と `$stdout`、`STDIN` と `$stdin` がそれぞれ同じオブジェクトで、定数探索や読み出しにも差がないことが条件です。テストなどで差し替えるコードには使えません。

## 組み合わせた場合の試算

[測定用スクリプト](../tool/cop_audit/after_laws.rb)で 123 件のあるコピーから修正案を作り直し、前の変更を反映した状態で適用しました。Prism でコンパイルして段階ごとに全 Cop を再集計しています。各段階の新しい指摘は追加で修正していません。

| 追加した条件 | 対象の元の指摘 | 累計適用 | 残った Unsafe |
| --- | ---: | ---: | ---: |
| 名前の追加指定まで | — | 0 | 123 |
| 測定用に `utf8:sw` も含めた文字列の宣言 | 10 | 10 | 113 |
| `$0`、Hash の別名、末尾までの切り出し | 12 | 22 | 101 |
| 左右の交換、時刻の順序、クラス同一性 | 8 | 30 | 93 |
| 1 引数のブロック、Hash の列挙 | 8 | 38 | 86 |
| ローカル変数、フィールド、`nil.respond_to?` | 9 | 47 | 78 |
| キャッシュ、オプション、利用者とグループの再取得 | 6 | 53 | 72 |
| 文字列の使い方、末尾の可視性 | 4 | 57 | 69 |
| 分岐の末尾を一括で移動 | 2 | 59 | 67 |
| `English` の別名がすでに有効 | 12 | 71 | 55 |
| `English` の読み込みを含む変更 | 6 | 77 | 49 |
| 標準入出力の同一性 | 3 | 80 | 46 |

**80 件は条件を置いて適用した実験の規模です。** 文字列 10 件と別名・切り出し 12 件には検査があり、ほかの 58 件には追加の検査が必要です。条件が成立しない入力も含みます。元の候補が 80 件減る間に、`resolv.rb` の `each_value(&:reverse!)`、`time.rb` の `now&.respond_to?` に対する修正、`tempfile.rb` の別の `private def` の計 3 件が新たに出ました。123 − 80 + 3 = 46 件です。Safe の指摘も 17 件発生しました。

今回の試算に含めなかった元の 45 件は、重複する別提案 2 件、コメント 11 件、定数の凍結 11 件、エンコーディングか匿名クラスの名前に差が出た連結 6 件、ループ 5 件、`Timeout` の比較 2 件と `casecmp` 1 件、定数探索 2 件、定義の移動 1 件、例外の継承・正規表現・配列の `each_key`・呼び出し元に渡す文字列が各 1 件です。

## 再現手順

[4 種類の前提の測定](assumption-laws.ja.md#再現手順)の `root`、`sample`、`out`、`named.jsonl` と、名前を追加した条件で全 Cop が収束したコピー `named_sample` を使います。`sample` は `rubocop -a` と既定の Queneau が収束したコピーです。`after-laws.csv` の ID は `real.jsonl` の 1 始まりの行です。

```sh
export BUNDLE_GEMFILE="$root/Gemfile"
named_sample=$(cat "$out/named.path")
tool="$root/tool/cop_audit"
awk -F, 'NR > 1 { print $1 }' "$root/doc/after-laws.csv" > "$out/ids"
awk 'NR == FNR { keep[$1] = 1; next } FNR in keep' "$out/ids" "$out/real.jsonl" > "$out/125.jsonl"
names='string-concatenation,utf8:first,utf8:fullpath,utf8:last_match,utf8:join,utf8:sub,utf8:ljust,utf8:r,utf8:f'
bundle exec ruby "$tool/assumptions.rb" --assume="$names,utf8:sw" "$out/125.jsonl" > "$out/ten.jsonl"
jq -r .after "$out/ten.jsonl" | sort | uniq -c
(
  cd "$named_sample" || exit 1
  bundle exec ruby "$tool/after_laws.rb" "$out/named.jsonl" > "$out/trial.jsonl" 2> "$out/counts.jsonl"
)
jq -c '[.applied, .unsafe, .safe]' "$out/counts.jsonl"
bundle exec ruby "$tool/operand_changes.rb" "$out/trial.jsonl" > "$out/operands.jsonl"
jq -r '[.group, .projected] | @tsv' "$out/operands.jsonl" | sort | uniq -c
```

`trial.jsonl` は 79 行です。`pp.rb` の 2 件が 1 行になり、`count` が 2 になります。測定用の分類表とスクリプトは Queneau の採用判定から参照しません。
