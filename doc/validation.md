# MRI 4.1 での実測

[調査結果と検証の設計](design.ja.md)に、本体と拡張の結果、既知の反例に対する比較条件の効果、判定から導けることをまとめています。

**既定の比較は `--sources=ast,iseq --parsers=prism` です。** まず Prism の AST を比較し、不一致なら Prism の ISeq を比較します。[Prism で実行したときだけ結果が変わる修正](iseq-parsers.ja.md)があるため、既定の比較には MRI 4.1 が標準で使う Prism だけを選びました。

両パーサーでの測定には `--parsers=prism,parse.y` を指定します。過去の測定結果は測定時の条件で記載しています。

[RuboCop 本体で実行結果に差が出た 62 例](safe-autocorrection.ja.md)と、[RSpec と Rails での `-a`・`-A` の比較](extensions.ja.md)を別に記録しています。

## `rubocop -a` 後に取り込めた `-A` の修正

標準ライブラリの対象 32 ファイルで、`rubocop -a` 後に残った Unsafe の修正候補 **347 件中 118 件（34.0%）** を Queneau が既定の設定で採用しました。候補があった 28 Cop のうち 3 Cop で修正が入り、15 ファイルが変わりました。

| Cop | `-a` 直後の候補 | Queneau が採用 | 保留 |
| --- | ---: | ---: | ---: |
| `Style/AndOr` | 79 | 79 | 0 |
| `Lint/AssignmentInCondition` | 31 | 31 | 0 |
| `Style/CommentedKeyword` | 10 | 8 | 2 |
| その他 25 Cop | 227 | 0 | 227 |
| 合計 | 347 | 118 | 229 |

保留した 229 件を 1 件ずつ比較すると、218 件は Prism の AST と ISeq のどちらも一致せず、11 件はコメントの比較で差が出ました。`Style/CommentedKeyword` の保留 2 件はどちらもコメントの違いです。

[制御フローを比較した追加実験](control-flow.md)では、この 229 件を 1 件ずつ試した場合と、同じファイルの同じ Cop がまとめて修正した場合を比べました。[CLI での再検証](control-flow.md#cli-での再検証)では、ジャンプ命令を保つ `flow` を加えても、`-a` 後の Unsafe の採用数は 118 件でした。

[`--assume=string-conversion` の追加実験](assumptions.ja.md#標準ライブラリに全-cop-を実行した結果)では、配布時のコードと `rubocop -a` 後のコードのどちらから始めても、既定と同じファイル内容に収束しました。

[保留 229 件に必要な前提](held-assumptions.ja.md)では、例外生成の 64 件、Lean で条件付きの一致を確認した 7 件などを分類し、修正を組み合わせたときの指摘数の変化を調べました。

[4 種類の前提を指定した追加実験](assumption-laws.ja.md)では、既定の 118 件に 48 件を加えた 166 件（47.8%）、独自例外や変数などの名前も宣言した場合は 222 件（64.0%）を採用しました。宣言が実行時に成立するかは検査していません。

[変数とメソッドの別名、切り出しの 3 種類](aliases-and-slices.ja.md)を指定すると、既定の条件に加えた場合は 130 件（37.5%）、上の名前を宣言した条件に加えた場合は **234 件（67.4%）** を採用しました。`rubocop -a` 直後から [234 件を 1 コミットにまとめて再検証](aliases-and-slices.ja.md#234-件を-1-コミットで検証)しても、同じファイル内容になりました。追加の 12 件のうち 3 件では、[前提を変えると実行結果が変わること](stdlib-observations.ja.md#別名と切り出しの前提が崩れる例)も確認しています。

同じ前提で修正時から `--lean` を加えた[再測定](semantic-coverage.ja.md)では 233 件（67.1%）を採用しました。差の 1 件は `__LINE__` の値が変わるコメント移動です。変更された 18 ファイルのうち 12 ファイルで前提付きの規則を使いました。

[4 種類と名前を指定した時点の 125 件の内訳](after-laws.ja.md)には、個別検査と収束後の 123 件との差を記録しました。[標準ライブラリで結果が変わった例](stdlib-observations.ja.md)では、RuboCop の指摘を 1 件ずつ適用した場合と、一括で適用した場合を区別しています。

US-ASCII 指定の `erb.rb`、`mkmf.rb`、`securerandom.rb` は Queneau の対象外でした。この 3 ファイルに残った 134 件はすべて `mkmf.rb` にありました。**35 ファイル全体では 481 件中 118 件（24.5%）** です。

### 計測方法

2026 年 12 月 24 日に Queneau 0.1.0（`bae5cfb`）、MRI 4.1.0preview2、RuboCop 1.93.0 で測定しました。対象は [Ruby 配布物の `lib/*.rb` 直下 35 ファイル](#入力と手順)です。`-a` で直る分を先に取り除き、追加で何件直るかを調べました。

1. `rubocop -a` が 35 ファイルで 6,208 件を修正しました。もう一度 `-a` を実行しても修正は 0 件でした。
2. この版を複製し、片方に既定の `queneau` を実行しました。1 周目に上の 3 Cop、2 周目にコメントの移動に伴う Safe の `Layout/CommentIndentation` を採用し、3 周目で変更がなくなりました。
3. 両方の版を自動修正なしで調べ、RuboCop の JSON で `correction.safe` が `false` の指摘を数えました。複数箇所を編集する指摘も 1 件です。Queneau の判定ログに沿って採用した修正を再現し、ファイル・Cop ごとの採用数が候補の減少数と一致し、最終ファイルの内容も一致することを確認しました。

### `rubocop -A` が実際に行う修正の延べ件数

両方の版をさらに複製して `rubocop -A` を実行し、同じ 32 ファイルで `corrected` が `true` かつ `correction.safe` が `false` の指摘を数えました。**Unsafe の延べ修正数は 423 件から 251 件に減りました（40.7% 減）。**

`-A` は書き換えながら検査を繰り返します。たとえば `optparse.rb` の `Style/AndOr` は最初に 43 件あり、`-A` のログでは 2 周にわたり計 86 件が修正済みと記録されました。また、Queneau が 1 件も採用しなかった `Style/SafeNavigation` も、`-A` の延べ修正数は 34 件から 23 件に減りました。このため、Queneau の採用数には最初の候補のうち実際に取り込んだ 118 件を使っています。

<details>
<summary>Cop 別の記録（対象外の 3 ファイルを含む）</summary>

「対象外」は 3 ファイルに残った `-a` 直後の候補数です。それ以外の列はすべて 32 ファイルで集計しました。右端の 2 列は Queneau の実行前と実行後にそれぞれ `-A` をかけた延べ件数です。

| Cop | `-a` 直後 | 採用 | 保留 | 対象外 | 実行前の `-A` | 実行後の `-A` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `Style/AndOr` | 79 | 79 | 0 | 42 | 122 | 0 |
| `Lint/AssignmentInCondition` | 31 | 31 | 0 | 19 | 31 | 0 |
| `Style/CommentedKeyword` | 10 | 8 | 2 | 1 | 10 | 2 |
| `Style/RaiseArgs` | 64 | 0 | 64 | 0 | 64 | 64 |
| `Style/StringConcatenation` | 30 | 0 | 30 | 24 | 37 | 37 |
| `Style/SpecialGlobalVars` | 22 | 0 | 22 | 6 | 22 | 22 |
| `Style/SafeNavigation` | 21 | 0 | 21 | 3 | 34 | 23 |
| `Style/NumericPredicate` | 21 | 0 | 21 | 2 | 21 | 21 |
| `Style/MutableConstant` | 11 | 0 | 11 | 9 | 11 | 11 |
| `Style/AccessModifierDeclarations` | 10 | 0 | 10 | 0 | 18 | 18 |
| `Style/YodaCondition` | 8 | 0 | 8 | 0 | 8 | 8 |
| `Style/SymbolProc` | 6 | 0 | 6 | 3 | 9 | 9 |
| `Style/SlicingWithRange` | 5 | 0 | 5 | 4 | 5 | 5 |
| `Style/RedundantInterpolation` | 3 | 0 | 3 | 10 | 3 | 3 |
| `Style/PreferredHashMethods` | 3 | 0 | 3 | 2 | 3 | 3 |
| `Lint/Loop` | 3 | 0 | 3 | 0 | 3 | 3 |
| `Style/GlobalStdStream` | 3 | 0 | 3 | 0 | 3 | 3 |
| `Style/HashEachMethods` | 3 | 0 | 3 | 0 | 3 | 3 |
| `Style/ClassAndModuleChildren` | 2 | 0 | 2 | 0 | 3 | 3 |
| `Style/FrozenStringLiteralComment` | 2 | 0 | 2 | 0 | 2 | 2 |
| `Style/IdenticalConditionalBranches` | 2 | 0 | 2 | 0 | 2 | 2 |
| `Style/InfiniteLoop` | 2 | 0 | 2 | 0 | 2 | 2 |
| `Lint/InheritException` | 1 | 0 | 1 | 0 | 1 | 1 |
| `Lint/RedundantSafeNavigation` | 1 | 0 | 1 | 0 | 2 | 2 |
| `Style/CaseLikeIf` | 1 | 0 | 1 | 0 | 1 | 1 |
| `Style/ClassEqualityComparison` | 1 | 0 | 1 | 0 | 1 | 1 |
| `Style/InverseMethods` | 1 | 0 | 1 | 0 | 1 | 1 |
| `Style/ZeroLengthPredicate` | 1 | 0 | 1 | 0 | 1 | 1 |
| `Style/For` | 0 | 0 | 0 | 7 | 0 | 0 |
| `Style/CombinableLoops` | 0 | 0 | 0 | 1 | 0 | 0 |
| `Style/DoubleNegation` | 0 | 0 | 0 | 1 | 0 | 0 |
| 合計 | 347 | 118 | 229 | 134 | 423 | 251 |

</details>

<details>
<summary>候補数と延べ修正数を再現するコマンド</summary>

`lib/` に配布時の 35 ファイルだけを置き、`lib/` と同じ階層に[計測用の `.rubocop.yml`](#入力と手順) を置いた状態での実行例です。`rubocop`、`queneau`、`jq` を使い、一時ディレクトリ内のコピーを修正します。RuboCop は指摘が残ると終了コード 1 を返します。

```sh
set -e
work=$(mktemp -d)
mkdir "$work/before"
cp -R lib .rubocop.yml "$work/before/"
cd "$work"
echo "$work"

report() (
  cd "$1"
  shift
  rubocop --cache false --no-parallel --format json "$@" || test "$?" -eq 1
)

report before -a > safe.json
cp -R before after
(cd after && queneau) > decisions.jsonl
for dir in before after; do
  report "$dir" > "$dir.json"
  cp -R "$dir" "$dir-all"
  report "$dir-all" -A > "$dir-all.json"
done

jq -r --slurpfile log decisions.jsonl '
  [$log[] | select(.event == "skipped").path] as $skip
  | [.files[] | select(.path as $p | $skip | index($p) == null)
     | .offenses[] | select(.correction.safe == false)]
  | [input_filename, length, (map(select(.corrected)) | length)] | @tsv
' before.json after.json before-all.json after-all.json
```

出力はファイル名、Unsafe の指摘数、うち修正済みの件数の順です。`before` は `-a` 直後、`after` は Queneau 実行後です。`-all` の付いた行では `-A` の延べ修正数を最後の列で確認できます。

```text
before.json      347    0
after.json       229    0
before-all.json  423  423
after-all.json   251  251
```

</details>

## 既定の判定で再検査した結果

RuboCop 1.93.0 の公式 spec から抽出した 12,657 組を既定設定で比較し、4,496 組（Safe 4,325、Unsafe 171）を採用しました。最初に一致した方法は Prism の AST が 2,659 組、Prism の ISeq が 1,837 組でした。`--parsers=prism,parse.y` で追加される 74 組はすべて Safe です。

標準ライブラリの保存済みの 917 組では、過去に採用した 120 組を採用し、保留した 797 件はすべて保留しました。両データセットとも、parse.y の AST と ISeq の API を呼ぶと例外になるようにした検査用プロセスで、各組の判定が Prism のみを明示したときと一致することを確認しました。全 Cop の収束時間は後述の両パーサーで測定したものです。

## 入力と手順

[公式の 4.1.0-preview2 配布物](https://www.ruby-lang.org/en/news/2026/12/08/ruby-4-1-0-preview2-released/) の `lib/*.rb` 直下 35 ファイルを、独立した Git リポジトリの初期コミットにしました。tar.xz の SHA256 は `bb628540825971ec4fa3773553e548e7ddf1280061bcd654fc556c6e73ee464a` です。

Linux x86_64、MRI 4.1.0preview2（30054fe83a）、組み込み Ruby::Prism 2.1.0、prism gem 2.1.0、RuboCop 1.93.0、rubocop-ast 1.54.0 を使用しました。対象に追加した設定は次のとおりです。

```yaml
AllCops:
  TargetRubyVersion: 4.1
  NewCops: disable
```

### 両パーサーでコミットを作成・検証する手順

gem をインストールした場合は、実験用リポジトリで以下の手順を再現できます。各コミットは通常の Git のユーザー設定を使います。

```sh
queneau -j4 --parsers=prism,parse.y --ignore=vcall --commit --branch all-cops > decisions.jsonl
git log --reverse --oneline HEAD..all-cops
git diff --shortstat HEAD all-cops
queneau -j4 --parsers=prism,parse.y --ignore=vcall --verify=cop HEAD..all-cops
queneau -j4 --parsers=prism,parse.y --ignore=vcall --commit=all --branch combined > combined.jsonl
git diff --exit-code all-cops combined
```

## 両パーサーで残った修正と公式 spec の比較

この節の基準は `--sources=ast,iseq --parsers=prism,parse.y` です。比較条件の表では、指定した項目だけをこの基準から変更しています。

### 標準ライブラリで残った 797 件

両パーサーで収束した標準ライブラリ 35 ファイルのうち、文字コードの条件を満たす 32 ファイルを再検査しました。23 ファイル、61 Cop に修正案が残りました。Safe 568 件、Unsafe 229 件、部門別では Style 783 件、Lint 14 件です。Layout の残件はありません。

| Cop | 件数 | 何が違うか |
| --- | ---: | --- |
| Style/PerlBackrefs | 107 | `$1` などの読み出しが `::Regexp.last_match(1)` などの呼び出しになる |
| Style/CaseEquality | 78 | `===` と `is_a?` など、呼ぶメソッドが変わる |
| Style/RaiseArgs | 64 | 例外の生成と `raise` への引数の渡し方が変わる |
| Style/RedundantSelf | 56 | 引数なし呼び出しの VCALL フラグが変わる |
| Style/AccessorGrouping | 47 | `attr_reader` などの呼び出し回数や引数が変わる |
| Style/RedundantReturn | 34 | 分岐や戻り値の命令列が異なる。`return *list` も含む |
| Style/StringConcatenation | 30 | `+` と文字列補間の処理が異なる |
| Style/MethodCallWithoutArgsParentheses | 28 | VCALL フラグが変わる |
| Style/ConditionalAssignment | 25 | 代入する位置や分岐が変わる |
| Style/RescueStandardError | 25 | 暗黙の例外クラスと、定数 `StandardError` の検索が異なる |
| その他 51 Cop | 303 | 下表に含めて集計 |

1 件ずつ RuboCop の corrector を適用し、ファイル全体の修正前後を比較しました。個別判定でコメントが変わったのは 14 件です。同じファイル・Cop の一括修正の理由を全指摘に当てはめると 16 件になり、2 件の差が出ます。14 件のうちコメント条件だけを外して通るのは `Style/CommentAnnotation` と `Style/CommentedKeyword` の各 2 件です。

### RuboCop 公式 spec から抽出した 12,657 例

[RuboCop v1.93.0](https://github.com/rubocop/rubocop/tree/v1.93.0/spec/rubocop/cop) で自動修正対応の 471 Cop 中、ソースを書き換える 470 Cop から取得しました。残りの `Lint/ScriptPermission` は実行権限だけを変更します。修正前後が一致する方法を調べた数字で、実プロジェクトにおける修正率の推定には使えません。たとえば `Style/ConditionalAssignment` だけで保留 786 例あります。

| RuboCop の分類 | 採用 | 保留 | 対象外 | 合計 |
| --- | ---: | ---: | ---: | ---: |
| Safe | 4,399 | 4,492 | 70 | 8,961 |
| Unsafe | 171 | 3,504 | 21 | 3,696 |
| 合計 | 4,570 | 7,996 | 91 | 12,657 |

- 218 Cop に採用例があり、290 Cop に保留例があります。両方の例がある 39 Cop では、Cop 名だけでは区別できません。Unsafe で通る例は `Style/AndOr` 97 件、`Lint/AssignmentInCondition` 31 件、`Lint/AmbiguousRange` 18 件などです。
- Layout は 2,273 例中 2,158 例を採用、101 例を保留、14 例は対象外です。保留はクラス内の定義の並べ替え 47 件、`%x` 内の空白の変更 28 件、ヒアドキュメントの字下げ 16 件、行末の空白 7 件、その他 3 件です。空白でもコマンド文字列やリテラルの値に含まれる場合があります。
- 対象外 91 例は構文エラー 59、ソースの文字コード指定 20、UTF-8・改行・BOM・NUL の制約 7、`__END__` 5 です。RuboCop の対象 Ruby バージョンが古い例も MRI 4.1 で判定しています。
- 中間版があった 151 例中、50 例は各段階でも両端でも一致しました。99 例は一部の段階が不一致で両端も不一致、2 例は対象外です。指摘を分ける順序をすべて探索した測定ではありません。

### 個別の保留理由

複数の差が同時に出るため、コメント、VCALL、最適化をすべて切った場合の一致を先に数え、その後は下表の順に最初の差で 1 件に分類しました。診断には Prism 版の `ISeq#to_a` とバイナリを使います。呼び出し名の列には回数や順序の違いも含みます。判定自体には通常の Queneau を使い、診断で選んだ差だけを消しても通るとは限りません。

| 優先して検出した差 | 標準ライブラリ | 公式 spec |
| --- | ---: | ---: |
| コメント | 14 | 223 |
| VCALL だけを外すと一致 | 84 | 22 |
| 最適化を切ると一致 | 0 | 9 |
| 特殊変数・グローバル変数へのアクセス | 134 | 228 |
| 呼び出すメソッド名の列 | 373 | 5,278 |
| 引数の数・キーワード | 12 | 220 |
| その他の呼び出しフラグ | 3 | 75 |
| 定義名やスコープの種類 | 2 | 121 |
| 仮引数の構成 | 1 | 37 |
| ローカル変数の数 | 1 | 107 |
| 変数を読み書きする命令の列 | 33 | 201 |
| 例外処理などのハンドラ | 0 | 3 |
| 定数の参照・定義 | 43 | 220 |
| その他の命令の列 | 87 | 841 |
| リテラルなどのオペランド | 10 | 334 |
| 匿名の可変長引数・キーワード引数のフラグ | 0 | 76 |
| ローカル変数の再代入状態 | 0 | 1 |
| 合計 | 797 | 7,996 |

### 比較条件の効果

4,570 例のうち、両方の ISeq が一致したのは 4,493 例、parse.y だけが 74 例、Prism だけが 3 例でした。AST は両方が一致したものが 2,651 例、parse.y だけが 879 例、Prism だけが 8 例でした。AST が一致した 3,538 例はすべて少なくとも一方の ISeq も一致しました。

| 指定した条件 | 新たに保留 | 採用が残る数 |
| --- | ---: | ---: |
| `--sources=iseq --parsers=prism,parse.y` | 0 | 4,570 |
| `--sources=iseq --parsers=prism` | 74 | 4,496 |
| `--sources=iseq --parsers=parse.y` | 3 | 4,567 |
| `--sources=ast --parsers=prism,parse.y` | 1,032 | 3,538 |
| `--sources=ast --parsers=prism` | 1,911 | 2,659 |
| `--sources=ast --parsers=parse.y` | 1,040 | 3,530 |
| `--compare=node-ids` | 1,027 | 3,543 |
| `--compare=trace-events` | 386 | 4,184 |
| `--compare=warnings` | 258 | 4,312 |
| `--compare=local-variable-names` | 111 | 4,459 |
| `--compare=comment-whitespace` | 14 | 4,556 |
| `--compare=empty-comments` | 9 | 4,561 |
| `--compare=line-numbers` | 0 | 4,570 |

同じ例が複数の条件に該当するので単純には足せません。今回の `line-numbers` の差は 0 ですが、`puts __LINE__` の行が動くと表示は変わります。測定時の Prism AST 比較は `+0.0` と `-0.0` の違いを見落としていました。[現在の比較](control-flow.md#cli-での再検証)では浮動小数点のビット列も検査します。

`--ignore=vcall` を使うと、公式 spec では Safe 22 例を追加で採用できます。標準ライブラリでは `Style/RedundantSelf` 56 件と `Style/MethodCallWithoutArgsParentheses` 28 件を採用し、全 Cop を再実行して残ったのは Safe 484 件、Unsafe 229 件の計 713 件です。未定義の `unknown` と `unknown()` はそれぞれ `NameError` と `NoMethodError` になり、`rescue NoMethodError` の結果も変わります。

## 構文検査と比較の順序

ファイルを直接書き換える場合の流れです。Prism の AST を再利用するのは手順 3 と 4 です。

1. **各パスで対象を探す。** `Runner#discover` は各ファイルを `Verifier.parse` で検査してから、RuboCop に有効な Cop をまとめて調査させます。ここで得た Prism の AST は保存しません。RuboCop はプロジェクトの設定に従って別途 `ProcessedSource` を作ります。
2. **1 ファイル・1 Cop の修正案を作る。** `Selector#select` が `Inspector#propose` を呼びます。先に別の Cop が書き換えた可能性があるため、現在の版を調べ直します。修正案がなければ比較はしません。
3. **基準と修正案を解析する。** `Verifier.new` は基準の版を、`Verifier#compare` は候補を、それぞれ `Ruby::Prism.parse` に渡します。構文・文字コード・コメントなどの共通条件を確認します。この処理は `--parsers=parse.y` のときも行います。
4. **選んだ順序で比較する。** 既定では直前の解析結果の `value` 同士を `===` で比較し、浮動小数点リテラルのビット列も照合します。一致しなければ Prism の ISeq を比較します。`--parsers=prism,parse.y` の場合は Prism の AST、parse.y の AST、Prism の ISeq、parse.y の ISeq の順に試します。最初の一致で打ち切ります。
5. **候補を選び直す。** 一括修正が通らず指摘が複数なら、同じ基準で指摘ごとに手順 3 の候補の解析から試します。基準の Prism の解析結果と、必要になった基準の parse.y の AST や ISeq は再利用します。1 件でも採用すると、その版を新しい基準として手順 2 に戻ります。
6. **採用した各段階を再検証する。** `WorkingFiles#stage` は `Verifier.verify_steps!` で隣り合う版を再度比較します。全 Cop を処理して採用があれば手順 1 に戻り、採用がないパスが終わるとファイルを書き出します。

対象ファイルに対する呼び出しを `-j1 --preview` で記録しました。起動時に固定のサンプルをコンパイルする自己検査と RuboCop 内部の解析は表の回数に含みません。

| 入力と指定した Cop | `--parsers` | 探索時の Prism 解析 | 候補選択時の Prism 解析 | 再検証時の Prism 解析 | ISeq コンパイル |
| --- | --- | ---: | ---: | ---: | ---: |
| [ヒアドキュメント](iseq-parsers.ja.md)・`Layout/HeredocIndentation` | `prism`（既定） | 1 | 2 | 0 | 2 |
| 同上 | `prism,parse.y` | 2 | 4 | 4 | 0 |
| `def price; self.net + self.tax; end`・`Style/RedundantSelf` | `prism`（既定） | 1 | 4 | 0 | 4 |
| 同上 | `prism,parse.y` | 1 | 4 | 0 | 8 |

ヒアドキュメントの修正は既定では 1 段階目で保留し、両パーサーを使うと 2 段階で採用しました。`Style/RedundantSelf` の例では一括と指摘別 2 件の計 3 候補を保留しました。候補選択時の Prism 解析は基準 1 回と候補 3 回です。ISeq は各パーサーで基準 1 回と候補 3 回をコンパイルしました。

### 情報源とパーサーの順序

4 通りをすべて使う設定では、順序を変えても両データセットの採否は全件同じでした。公式 spec の比較時間は AST を先にして parse.y を優先すると 4.134 秒、Prism を優先すると 4.251 秒でした。標準ライブラリではそれぞれ 2.347 秒と 0.921 秒でした。構文検査に使った Prism の AST が一致すれば、parse.y による再解析も ISeq のコンパイルも省けます。

[計測ツール](../tool/cop_audit/benchmark_sources.rb) で 16 通りを各 3 回測りました。条件を試す順序は毎回シャッフルし、時間は中央値を示します。入力を読み込んでから、各組に `Verifier.new` と `compare` を 1 回ずつ実行しています。構文解析と比較を含み、RuboCop の修正案の生成、入出力、CLI の起動と Git の処理は含みません。各組で最初に一致した方法が、4 通りの単独の判定から予想した結果と一致することも確認しました。

- 公式 spec は 12,657 組です。Safe と Unsafe は採用した修正のうち、RuboCop がそれぞれに分類した数です。
- 標準ライブラリは過去の 32 コミット（Layout 19、Style 13）で採用した 120 組です。すべて Prism の AST で一致するため、この場合の短絡の効果が大きく出ます。

| `--sources` | `--parsers` | spec 採用 | うち Safe | うち Unsafe | spec 秒 | 標準ライブラリ採用 | 標準ライブラリ秒 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `ast` | `prism` | 2,659 | 2,610 | 49 | 0.383 | 120 | 0.910 |
| `ast` | `parse.y` | 3,530 | 3,443 | 87 | 0.632 | 116 | 2.180 |
| `ast` | `prism,parse.y` | 3,538 | 3,451 | 87 | 0.662 | 120 | 0.939 |
| `ast` | `parse.y,prism` | 3,538 | 3,451 | 87 | 0.715 | 120 | 2.322 |
| `iseq` | `prism` | 4,496 | 4,325 | 171 | 2.689 | 120 | 3.288 |
| `iseq` | `parse.y` | 4,567 | 4,396 | 171 | 2.942 | 120 | 3.749 |
| `iseq` | `prism,parse.y` | 4,570 | 4,399 | 171 | 4.526 | 120 | 3.405 |
| `iseq` | `parse.y,prism` | 4,570 | 4,399 | 171 | 4.575 | 120 | 3.899 |
| `ast,iseq` | `prism` | 4,496 | 4,325 | 171 | 2.360 | 120 | 0.923 |
| `ast,iseq` | `parse.y` | 4,567 | 4,396 | 171 | 2.549 | 120 | 2.424 |
| `ast,iseq` | `prism,parse.y` | 4,570 | 4,399 | 171 | 4.251 | 120 | 0.921 |
| `ast,iseq` | `parse.y,prism` | 4,570 | 4,399 | 171 | 4.134 | 120 | 2.347 |
| `iseq,ast` | `prism` | 4,496 | 4,325 | 171 | 2.817 | 120 | 3.391 |
| `iseq,ast` | `parse.y` | 4,567 | 4,396 | 171 | 3.256 | 120 | 3.840 |
| `iseq,ast` | `prism,parse.y` | 4,570 | 4,399 | 171 | 4.677 | 120 | 3.324 |
| `iseq,ast` | `parse.y,prism` | 4,570 | 4,399 | 171 | 4.791 | 120 | 3.752 |

公式 spec で `--parsers=prism,parse.y` を指定した場合の内訳は最初に一致した順に、Prism の AST が 2,659 組、parse.y の AST が 879 組、Prism の ISeq が 982 組、parse.y の ISeq が 50 組です。**単独の採用数**はその方法だけで全入力を比較した数です。たとえば parse.y の ISeq は単独で 4,567 組が一致し、この順序では先の 3 通りで一致しなかった 50 組を追加で採用しました。

パーサーを parse.y に絞ると、公式 spec では ISeq 単独でも AST を先に試しても同じ 4,567 組が一致しました。比較時間は 2.942 秒と 2.549 秒です。Prism の ISeq だけで一致した 3 組は、いずれの指定でも保留です。

[ISeq が片方だけで一致した 77 組](iseq-parsers.ja.md)はすべて Safe です。

- parse.y だけで一致した 74 組には `Style/TernaryParentheses` 15 組、`Style/RedundantReturn` 14 組、`Layout/LineLength` 10 組などが含まれます。このうち 24 組は先にいずれかの AST でも一致します。
- Prism だけで一致した 3 組は `Style/SymbolArray` 2 組と `Lint/LiteralInInterpolation` 1 組でした。いずれも補間を含む `%I` の修正です。

parse.y のノードの種類と子要素だけを比較した試作では、`frozen_string_literal` がコードの後ろから先頭に移る 2 組も一致しました。修正前はこのコメントが無効で、修正後には有効になっています。文字列の凍結・可変性も確認するようにした後は、この 2 組を保留しました。parse.y の AST を加える前と比べて、公式 spec で両パーサーを使った採否が変わった例はありませんでした。

### 保留 797 件を含めた比較と、全 Cop が収束するまでの時間

**2026 年 12 月 24 日の測定です。** 上の 120 組は採用済みの変更だけで、すべて Prism の AST で一致します。そこで、保留も含めて同じ修正案を比較する実験と、配布時のファイルから毎回修正案を生成する実験を行いました。

#### 35 ファイルを実際に書き換えた結果

[収束までの計測ツール](../tool/cop_audit/benchmark_convergence.rb)と同じ手順で、実行ごとに MRI 4.1.0preview2 の `lib/*.rb` 直下の 35 ファイルを新しいディレクトリにコピーしました。`bundle exec exe/queneau -j1` に下表の `--sources` と `--parsers` を指定しています。`--only` は指定せず、Safe と Unsafe の両方を試しました。

- **471 Cop** は RuboCop 1.93.0 で `support_autocorrect?` が真の全 Cop です。`DisabledByDefault: true` の上で全 471 Cop を個別に有効にし、`safe_autocorrect?` が真のものが 341、偽のものが 130 あることを確認しました。`Style/Copyright` は `AutocorrectNotice` が空だと修正案を作れずに停止するため、計測用に `Copyright 2026 Benchmark fixture` を指定しました。この Cop の修正案は最終周でも 28 件保留されました。
- **309 Cop** は従来の `TargetRubyVersion: 4.1`、`NewCops: disable` の設定で有効な自動修正対応 Cop です。Safe が 251、Unsafe が 58 でした。この設定の最終周に保留した 797 件を個別比較にも使いました。

CLI の起動から書き込み完了・終了までを各 1 回、単調増加時計で測定しました。RuboCop の調査、修正案の再生成、採用前の再検証、変更のない最終周も含みます。原本のコピー、ログの集計、Git の処理は含みません。Linux x86_64 の 4 CPU 相当の環境で、各プロセスを別の論理 CPU に固定し、最大 4 条件を並行して実行しました。各実行の Queneau は逐次処理です。計測中にテストや集計も一部並行して行ったため、負荷や GC の影響も含む実測値です。

| 有効な Cop | `--sources` | `--parsers` | 実時間 | 周回 | 候補比較 | 最終保留 |
| ---: | --- | --- | ---: | ---: | ---: | ---: |
| 471 | `ast,iseq` | `prism,parse.y` | 1,225.66 秒 | 8 | 14,115 | 1,322 |
| 471 | `ast,iseq` | `parse.y,prism` | 1,203.94 秒 | 8 | 14,115 | 1,322 |
| 471 | `iseq,ast` | `prism,parse.y` | 1,264.12 秒 | 8 | 14,115 | 1,322 |
| 471 | `iseq,ast` | `parse.y,prism` | 1,228.43 秒 | 8 | 14,115 | 1,322 |
| 309 | `ast,iseq` | `prism,parse.y` | 772.55 秒 | 6 | 7,319 | 797 |
| 309 | `iseq,ast` | `prism,parse.y` | 789.62 秒 | 6 | 7,319 | 797 |

471 Cop で最短だったのは AST を先にして parse.y を優先した順序で、同じ AST 先行で Prism を優先した順序との差は 21.71 秒（約 1.8%）でした。各 1 回の測定です。

比較順だけを変えた実行どうしでは、全 35 ファイルの最終内容がバイト単位で一致しました。各 `decision` も、最初に一致した方法を示す `matched_by` を除いて一致しました。どの実行でも文字コード指定のために 3 ファイルが対象外となり、32 ファイルが変わりました。471 Cop の設定と 309 Cop の設定の間では、25 ファイルの最終内容が異なりました。

「候補比較」は `Selector` が試した候補の数です。指摘件数やコンパイル回数とは単位が異なります。471 Cop の設定では 14,115 回のうち 11,788 回が、ファイルと Cop のその周の判定が `held` になった調査での比較でした。たとえば 1 周目の `lib/resolv.rb` の `Style/RedundantReturn` は、一括修正と指摘ごとの修正を試し、部分的に採用しながら計 975 回比較しました。

| 周 | 候補比較 | 採用のあったファイルと Cop の組数 | 変更を適用した Cop 数 | 保留指摘 |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 3,376 | 482 | 104 | 1,317 |
| 2 | 1,685 | 191 | 49 | 1,322 |
| 3 | 1,583 | 91 | 26 | 1,322 |
| 4 | 1,516 | 30 | 12 | 1,322 |
| 5 | 1,493 | 7 | 6 | 1,322 |
| 6 | 1,489 | 3 | 3 | 1,322 |
| 7 | 1,487 | 1 | 1 | 1,322 |
| 8 | 1,486 | 0 | 0 | 1,322 |

471 Cop では 2 周目から保留件数が 1,322 件でしたが、7 周目まで変更がありました。8 周目に採用がなくなって終了しました。

#### 保存した 917 組の比較

前の実験の 120 組に、309 Cop で収束したファイルから抽出した保留 797 件を加えました。120 組は過去の 32 コミットのファイル単位の変更で、797 件は各指摘の修正を単独で適用した前後です。収束するまでに試した候補の構成比とは異なります。

各組に `Verifier.new` と `compare` を 1 回ずつ呼びました。比較前の構文解析は含み、RuboCop の起動・調査や書き込みは含みません。4 種類すべてを使う順序は各 3 回の中央値、ほかは各 1 回の実測値です。同じ入力に対する採否と、単独の結果から求めた最初の一致を全件照合しました。

| `--sources` | `--parsers` | 採用済み 120 組から | 保留 797 件から | 時間 | 回数 |
| --- | --- | ---: | ---: | ---: | ---: |
| `ast` | `prism` | 120 | 0 | 8.63 秒 | 1 |
| `ast` | `parse.y` | 116 | 0 | 17.31 秒 | 1 |
| `ast` | `prism,parse.y` | 120 | 0 | 18.56 秒 | 1 |
| `ast` | `parse.y,prism` | 120 | 0 | 20.82 秒 | 1 |
| `iseq` | `prism` | 120 | 0 | 42.98 秒 | 1 |
| `iseq` | `parse.y` | 120 | 0 | 46.73 秒 | 1 |
| `iseq` | `prism,parse.y` | 120 | 0 | 72.50 秒 | 1 |
| `iseq` | `parse.y,prism` | 120 | 0 | 71.98 秒 | 1 |
| `ast,iseq` | `prism` | 120 | 0 | 44.75 秒 | 1 |
| `ast,iseq` | `parse.y` | 120 | 0 | 57.68 秒 | 1 |
| `ast,iseq` | `prism,parse.y` | 120 | 0 | 92.65 秒 | 3 |
| `ast,iseq` | `parse.y,prism` | 120 | 0 | 93.18 秒 | 3 |
| `iseq,ast` | `prism` | 120 | 0 | 44.98 秒 | 1 |
| `iseq,ast` | `parse.y` | 120 | 0 | 55.60 秒 | 1 |
| `iseq,ast` | `prism,parse.y` | 120 | 0 | 93.45 秒 | 3 |
| `iseq,ast` | `parse.y,prism` | 120 | 0 | 89.78 秒 | 3 |

4 種類をすべて使う条件の中央値は 89.78～93.45 秒でした。最短は ISeq を先にして parse.y を優先した順序です。`--sources=ast,iseq --parsers=prism,parse.y` の 3 回の実測値は 90.09～102.38 秒で、中央値の差よりも大きくばらつきました。

どの条件でも、以前保留した 797 件のうち新たに採用したものは 0 件です。parse.y の AST だけの設定を除き、過去に採用した 120 組はすべて通りました。この標本で Prism の AST 単独が同じ 120 組を採用しても、公式 spec の 12,657 組では、4 種類のいずれかで一致する 4,570 組のうち 1,911 組を保留します。

### parse.y の `:STR` と実行時の凍結状態

MRI 4.1.0preview2（`30054fe83a`）では、`RubyVM::AbstractSyntaxTree` の `:STR` にある文字列は、マジックコメントにかかわらず凍結されていました。次の例では固定の文字列リテラルだけを実行し、AST に格納された文字列と、実行して得た文字列を別々に調べました。

```ruby
["# frozen_string_literal: true\n", "# frozen_string_literal: false\n", ""].each do |header|
  source = header + '"hello"'
  node = RubyVM::AbstractSyntaxTree.parse(source).children.last
  iseq = RubyVM::InstructionSequence.compile_parsey(source)
  p [node.type, node.children.first.frozen?, iseq.eval.frozen?]
end
```

| マジックコメント | `:STR` の子の `frozen?` | parse.y の命令 | 実行時の `frozen?` |
| --- | --- | --- | --- |
| 先頭に `true` | `true` | `putobject` | `true` |
| 先頭に `false` | `true` | `dupstring` | `false` |
| 指定なし | `true` | `dupchilledstring` | `false` |
| `nil` の行の後に `true` | `true` | `dupchilledstring` | `false` |

ASCII、日本語、空文字列、`%q`、バイトのエスケープ、2,048 文字の文字列の 6 種類で同じ結果でした。指定なしと明示的な `false` は、実行時の `frozen?` が同じでも生成される命令が異なります。

MRI の [`Node#children`](https://github.com/ruby/ruby/blob/v4_1_0_preview2/ast.c#L684-L686) は [`rb_node_str_string_val`](https://github.com/ruby/ruby/blob/v4_1_0_preview2/ruby_parser.c#L1027-L1031) を呼びます。ここで返るのは [パーサーが保持する値から作った文字列](https://github.com/ruby/ruby/blob/v4_1_0_preview2/ruby_parser.c#L877-L882) で、MRI はこれを [凍結した文字列として共有](https://github.com/ruby/ruby/blob/v4_1_0_preview2/string.c#L17031-L17049) します。[コンパイラが命令を選ぶ処理](https://github.com/ruby/ruby/blob/v4_1_0_preview2/compile.c#L11633-L11657) で初めて上表の違いが現れます。

このため Queneau は、parse.y の AST が一致しマジックコメントがある場合、構文検査で取得済みの Prism の `frozen?` と `mutable?` も照合します。対象ファイルのコードを実行する処理はありません。

### 過去の測定で Prism の AST を先に比較した場合

既定の判定で AST の比較を最初に移したときの実測です。修正前後の文字列を読み込んだ後、1 組ずつ `Verifier.new` と `compare` を実行しました。各条件 3 回の中央値です。構文解析と比較は含みます。RuboCop による修正案の生成、CLI の起動、Git の処理は含みません。

| 対象 | ISeq を先に比較 | AST を先に比較 | ISeq のコンパイル回数の変化 |
| --- | ---: | ---: | ---: |
| RuboCop 公式 spec の 12,657 組 | 4.752 秒 | 4.330 秒 | 40,380 回 → 35,062 回 |
| 標準ライブラリで採用済みの 120 組 | 3.501 秒 | 1.081 秒 | 240 回 → 0 回 |

どちらの順序でも 12,657 組の採用・保留・対象外の判定は一致しました。2,659 組で `matched_by` が `prism_iseq` から `prism_ast` に変わりました。標準ライブラリは以前の 32 コミット（Layout 19、Style 13）の各ファイルを親コミットと比較したものです。120 組すべてで AST が一致したため、コンパイルをすべて省けた場合の参考値です。

### MRI にある比較方法を追加した場合

- 最適化 6 項目を無効にした ISeq で追加の一致があったのは `Style/RedundantBegin` 8 例と `Style/MultilineMemoization` 1 例です。`peephole_optimization: false` だけでも同じ 9 例が通ります。`var ||= begin ... end` の前後で、片側にだけ `putobject true` と `branchunless` が残る例です。
- `operands_unification: false` だけを指定すると別の 1 例、`Lint/LiteralAsCondition` の `if x && !(1 && a) && y && z` から `1 &&` を取り除く例が一致しました。両コンパイラで確認した計 10 例はすべて Safe です。既定の設定で実際に生成される命令列は違うので、通常の `--sources=iseq` の意味を保つため採用条件は変えていません。
- 標準ライブラリでは最適化 6 項目の無効化、既定で有効な最適化の個別無効化とも追加の一致は 0 件です。両データで、コメント条件を満たして ISeq と AST が不一致だった組を Prism の `DesugarCompiler` で変換しても、追加の一致はありませんでした。
- 公式 spec でコメント条件を丸ごと外すと 206 例が通ります。`frozen_string_literal` の指定や RuboCop の制御コメントも含みます。そのファイルのコンパイル結果だけで、RDoc や他のツールへの影響を検証することはできません。

### 名前の違いと実行結果の違い

次は Safe の `Style/ArgumentsForwarding` が提案する修正です。`collect` には配列の要素が渡ります。

```ruby
def collect(*values) = values

def f(items, *args)
  items << 2
  collect(*args)
end

items = [1]
p f(items, *items)
```

MRI 4.1 では上の結果は `[1]`、`*args` の 2 箇所を `*` にすると `[1, 2]` でした。匿名引数のときには MRI が呼び出し元の配列を再利用できます。同様に `**kwargs` を `**` に変更するとハッシュの変更が転送先から見える例も確認しました。公式 spec でこのフラグの差を検出した 76 例すべてで結果が変わるという意味ではありません。

`foo = foo = work` から代入を一つ削ると、命令が同じでも再代入状態が変わる場合があります。共有可能な `self` を持つメソッドで `x = x = 1` の後に `Ractor.make_shareable(proc { x })` を試すと `Ractor::IsolationError` になり、`x = 1` なら成功しました。この二つの例は `ISeq#to_a` で見えないバイナリ中の情報を維持する理由です。

### 調査条件と本体の点検

RuboCop 1.93.0 の登録済み 613 Cop の名前とクラス名を、`lib` と `exe/queneau` の 20 ファイルで Prism のリテラル・定数参照と照合し、修正案の生成から Git 検証までの分岐を確認しました。個別の Cop の採用ルールはありません。テスト用部門の除外は RuboCop の `Registry.all` に任せています。ファイルパスを維持したまま入力を `stdin` として渡し、プレビューでも権限が変わらないことを確認しています。

抽出には v1.93.0 の [ソース](https://github.com/rubocop/rubocop/tree/v1.93.0) と RSpec 3.13.2、seed 12345 を使用しました。MRI 4.1 で `parser_prism` は 31,616 examples、`parser_whitequark` は 32,191 examples、各 0 failures、183 pending でした。うちプロジェクト索引が必要な 180 例は Rubydex 0.4.4 の配布バイナリが使える MRI 3.4.9 で両設定とも追加実行し、各 0 failures でした。上流の pending 3 例は含めていません。抽出した 13,635 組と 13,830 組、追加の各 7 組を Cop、Safe 判定、修正前後のバイト列で重複排除し、全件を MRI 4.1 で比較しました。抽出元の Ruby バージョンや設定は実プロジェクトと異なります。


## ローカル変数名

空コメントと `__LINE__` の移動を許容し、保留が 853 件になった時点のファイルを入力にしました。`--ignore=vcall` は指定していません。35 ファイル中、文字コードの条件を満たす 32 ファイルが対象です。

| 比較条件 | Safe 残件 | Unsafe 残件 | 合計 |
| --- | ---: | ---: | ---: |
| `--compare=local-variable-names` | 624 | 229 | 853 |
| 未使用引数の改名だけを許容した時点 | 575 | 229 | 804 |
| 未使用引数と例外変数の改名を許容した時点 | 574 | 229 | 803 |
| 既定の設定（すべての Cop でローカル変数表の名前を無視） | 568 | 229 | 797 |

`Lint/UnusedMethodArgument` の 29 件、`Lint/UnusedBlockArgument` の 20 件、`Naming/RescuedExceptionsVariableName` の 1 件、`Naming/BinaryOperatorParameterName` の 6 件を採用しました。`--compare=local-variable-names` では 56 件すべてを保留しました。4 Cop を `-j4 --commit` で適用してから全 Cop で `--preview` を実行し、追加の変更がないことを確認しました。4 コミットとも `--verify=cop` を通り、`--verify=all` でも 10 ファイルすべてが Prism の ISeq で一致しました。

`Naming/BinaryOperatorParameterName` は `delegate.rb` の `==`、`!=`、`eql?` の引数 `obj` と、`ipaddr.rb` の `>>` の引数 `num`、`+` と `-` の引数 `offset` をそれぞれ `other` に改名しました。いずれも引数の読み出し先は同じです。[テスト](../test/local_table_test.rb)では、同じ Cop の改名でメソッド呼び出しが変数の読み出しになる場合、ハッシュのキーが変わる場合、同名のブロック引数を参照してしまう場合に保留することも確認しています。

`fileutils.rb` の `platform_support` では `rescue => err` と `raise err` がそれぞれ `rescue => e` と `raise e` に変わりました。Prism と parse.y のどちらでも `setlocal_WC_1` と `getlocal_WC_1` のオペランドは前後とも 3 です。一方、`Style/SpecialGlobalVars` の 22 件は `getglobal` のオペランドが変わるため保留しました。6 ファイルで `require 'English'` の追加も提案されました。

変更後の Ruby 同梱テストは `test_singleton.rb` を含めて 1,445 テスト、11,024 アサーション、失敗 0、エラー 0、スキップ 1 でした。`bundler.rb` の変更箇所は別途、`clean_system` と `clean_exec` の例外の種類とメッセージ、`eval_yaml_gemspec` で読み込んだ gem 名とバージョンが修正前後で一致することを確認しました。

## 空コメントと `__LINE__` の扱い

Queneau の `c363b88` で既定の設定のまま収束した 32 ファイルを入力にしました。空コメントと `__LINE__` の移動を許す設定で、該当する 4 ファイルに `-j4 --commit` を実行し、残りのファイルも含めて再度 `--preview` で変更がないことを確認しました。以下はこの入力からの追加修正です。

| 比較条件 | Safe 残件 | Unsafe 残件 | 合計 |
| --- | ---: | ---: | ---: |
| 変更前の収束結果 | 644 | 229 | 873 |
| 空コメントと `__LINE__` の移動を許容 | 624 | 229 | 853 |

`pathname.rb` で空コメントが 1 件減りました。`delegate.rb`、`fileutils.rb`、`forwardable.rb` では `Style/IfUnlessModifier` が 10 件、`Style/MultilineIfModifier` が 6 件、ほかの 4 Cop が各 1 件減り、`Style/RescueStandardError` が 1 件増えました。16 コミットすべてが `--verify=cop` を通り、`--verify=all` でも 4 ファイルすべてが既定の Prism ISeq 比較で一致しました。Ruby 配布物の関連テストは 1,432 テスト、10,981 アサーション、失敗 0、エラー 0、スキップ 1 でした。

同じ Cop の中でも、修正を採用するたびに比較の基準を更新します。たとえば、`p __LINE__` の前で空行を詰めてからメソッド末尾の `return 42` を `42` にした場合、[回帰テスト](../test/fixed_point_test.rb)では途中の版も最終結果も検証に通ります。`--compare=line-numbers` では空行を詰める修正を保留します。`--compare=empty-comments` は空コメントの件数と順序を比較します。

## 過去の測定結果

以下は各実験当時の比較条件での結果です。空コメントは比較対象で、ISeq に含まれる `__LINE__` の値も比較していました。

### 直前に採用した版と比較する場合

`--ignore=vcall` を指定し、配布時の 35 ファイルに設定で有効な全 Cop を適用しました。US-ASCII 指定の 3 ファイルを除く 32 ファイルが対象です。

| 比較の基準 | Safe 残件 | Unsafe 残件 | 合計 |
| --- | ---: | ---: | ---: |
| 実行開始時の版との一致も要求 | 607 | 242 | 849 |
| 直前に採用した版 | 560 | 229 | 789 |

どちらも 6 周、112 段階で収束しました。差が出たのは `delegate.rb` と `fileutils.rb` です。先に採用した空行などの修正で `__LINE__` の値が変わり、配布時の版とは AST だけが一致していました。直前の版と比較すると、空括弧を外す 26 件、`self.` を外す 9 件など、さらに Safe 47 件と Unsafe 13 件が通りました。

残った Safe 560 件は 21 ファイル、44 Cop に分布し、`rubocop -a` と各 Cop 単独の `rubocop -a --only` の両方で全件が修正されました。ファイル、Cop、行、列を照合しました。全 Cop の `rubocop -a` が報告した修正は、後続の修正を含めて 947 件でした。

最終ツリーは `54ad50bb3909b404bfb30fd333f06642f214c00e` です。配布時の版と直接比較した場合、22 ファイルは Prism の ISeq、8 ファイルは parse.y の ISeq が一致し、上の 2 ファイルは 3 通りとも一致しません。Ruby 配布物のテストは修正前後とも 1,432 テスト、10,981 アサーション、失敗 0、エラー 0、スキップ 1 でした。

`delegate.rb` と `fileutils.rb` の 2 ファイルだけを配布時から処理する実験も行いました。`--ignore=vcall` を指定し、`-j2 --commit=cop` と `-j1 --commit=all` で判定と最終ツリーが一致しました。4 周、37 段階で収束し、同じ 37 コミットを `--ignore=vcall --verify=cop HEAD~37` で調べると全件が検証に通り、`--ignore=vcall --verify=all HEAD~37` では `delegate.rb` の不一致で停止しました。

## 実行開始時の版を基準にした過去の測定

以下では各実験当時の比較条件と実測値を記録しています。

### 反復とコメントの空白

同じ初期コミットから、コメント前後の空白だけを比較条件から外して実行しました。数値は変更がなくなった最後の周での修正候補の件数です。US-ASCII の 3 ファイルは対象外です。

| 比較条件 | Safe | Unsafe | 合計 |
| --- | ---: | ---: | ---: |
| `--compare=comment-whitespace` | 695 | 242 | 937 |
| 既定 | 662 | 242 | 904 |

**Safe の残件が 33 件減りました。** `Layout/LeadingCommentSpace` による 4 ファイルの修正です。マジックコメントのキーや値、先頭の `#!` 行、本文中の空白、コメントの件数と順序は引き続き比較します。

修正には `#:nodoc:` から `# :nodoc:` への変更や、`timeout.rb` の `:yield:` を含むコメントをメソッド定義の上に移す変更がありました。4 ファイルから RDoc 8.1.0 で生成した ri の掲載項目、メソッドの引数情報、160 項目分の説明文を HTML にした結果は両設定で一致しました。

既定で残った Safe の 662 件（21 ファイル、50 Cop）は、全件が `rubocop -a` と該当 Cop だけの `rubocop -a --only` の両方で修正されました。ファイル、Cop、行、列で照合しました。`-a` が報告した修正は 1,092 件で、後続の修正も含みます。

### 同じ Cop と全 Cop の反復

1 ファイルに同じ Cop を適用し、採用できる修正がなくなってから次の Cop に進みます。全 Cop を 1 周して変更がなくなるまで繰り返します。[回帰テスト](../test/fixed_point_test.rb) では、三重の括弧を同じ Cop の 3 回の修正で外し、後の周でインデントと空行を直しています。

実行開始時のファイルを基準にした場合は 6 周、112 段階で変更が止まりました。Cop ごとの 112 コミットはいずれも親との比較に通りました。開始時と最終結果を直接比較しても、変更した 32 ファイルのうち 22 ファイルが Prism の ISeq、8 ファイルが parse.y の ISeq、2 ファイルが Prism の AST で一致しました。最終ツリーは `d3b4504a9ffb5eb5d7e721620738d1b14dbe237a` です。Ruby 配布物のテストは 1,432 テスト、10,981 アサーション、失敗 0、エラー 0、スキップ 1 でした。

収束後に再実行して比較の基準を更新した別の実験では、合計 11 周で残件が Safe 644 件、Unsafe 229 件になりました。ただし、追加で変更した `delegate.rb` と `fileutils.rb` は最初の入力と直接比較すると 3 通りとも一致しませんでした。

### 引数なし呼び出しの `VCALL`

残った `Style/RedundantSelf` の 62 件と `Style/MethodCallWithoutArgsParentheses` の 28 件を 1 件ずつ適用し、Prism と parse.y の ISeq を調べました。`self.` を外す 6 件はこの時点のファイルとの比較では両方の ISeq が一致し、実行開始時との比較で保留されていました。残る 56 件と空括弧を外す 28 件の合計 84 件は、実験用に呼び出し情報の `VM_CALL_VCALL` ビットだけを追加で除くと、両方の ISeq が一致しました。変更したバイナリは実行していません。

`self.catalog_price` と `catalog_price()` は `FCALL|ARGS_SIMPLE`、`catalog_price` は `FCALL|VCALL|ARGS_SIMPLE` です。命令は既定で `opt_send_without_block`、最適化を切ると `send` で、いずれもフラグの違いが残ります。

```ruby
def price
  self.catalog_price
rescue NoMethodError
  :fallback
end
```

`catalog_price` が定義されていれば、この例では 3 通りとも同じ値を返します。未定義で通常の `method_missing` を使う場合、`self.catalog_price` と `catalog_price()` は `NoMethodError` が捕捉されて `:fallback` を返します。`catalog_price` にすると `NameError` が外へ伝わります。MRI は [呼び出しフラグから未定義の理由を選び](https://github.com/ruby/ruby/blob/v4_1_0_preview2/vm_insnhelper.c#L4458)、[例外クラスを切り替えます](https://github.com/ruby/ruby/blob/v4_1_0_preview2/vm_eval.c#L1029)。そのため、既定では ISeq の比較に `VCALL` を含めます。

修正済みのツリー `d3b4504a9ffb5eb5d7e721620738d1b14dbe237a` から、`--only Style/RedundantSelf,Style/MethodCallWithoutArgsParentheses` で 2 Cop だけを再実行しました。開始時の 90 件のうち、既定では 6 件を修正して 84 件が残りました。`--ignore=vcall` では 90 件すべてを修正し、9 ファイルが変わりました。この一括コミットは `--ignore=vcall --verify` で 9 ファイルとも Prism の ISeq が一致し、既定の `--verify` では不一致になりました。

別案として `self.catalog_price` を `catalog_price()` のように括弧付きにすると、`VCALL` が変わる `Style/RedundantSelf` の 56 件すべてで両方の ISeq が一致しました。ただし、この設定では `Style/MethodCallWithoutArgsParentheses` が同じ 56 件を新たに指摘しました。修正候補の総数は減らないため、Queneau はこの別案を生成しません。

## `rescue StandardError` と最適化

`Style/RescueStandardError` の 24 件を 1 件ずつ適用し、`RubyVM::InstructionSequence.compile_prism` と `compile_parsey` の第 5 引数に `nil`（既定）と [`false`（最適化なし）](https://github.com/ruby/ruby/blob/v4_1_0_preview2/iseq.c#L1109) を渡しました。**4 通りとも一致は 0 件**でした。以下は例外処理用の子 ISeq からクラスを得る命令を抜き出したものです。

| コード | 既定 | 最適化なし |
| --- | --- | --- |
| `rescue` | `putobject StandardError` | `putobject StandardError` |
| `rescue StandardError` | `opt_getconstant_path` | `getconstant :StandardError` |

```ruby
class Order
  StandardError = ArgumentError

  def price
    raise RuntimeError
  rescue
    :fallback
  end
end
```

クラス名を省くと [Prism](https://github.com/ruby/ruby/blob/v4_1_0_preview2/prism_compile.c#L8603) も [parse.y](https://github.com/ruby/ruby/blob/v4_1_0_preview2/compile.c#L9185) も組み込みの `rb_eStandardError` を直接使い、`Order.new.price` は `:fallback` を返します。`rescue StandardError` はこの例では `Order::StandardError` を参照するため、`RuntimeError` を捕捉しません。`rescue ::StandardError` ならこの例では捕捉しますが、トップレベルの定数を検索する命令は残ります。[回帰テスト](../test/verifier_test.rb) で通常時と最適化なしの比較、例外処理の違いを確認できます。

## 行番号とトレースイベントの違い

MRI 4.1.0-preview2 で次のコードを 1 行にまとめ、`active?` が真のときに `TracePoint.new(:line)` が記録する行番号を調べました。

```ruby
if active?
  run
end
```

| コード | 記録した行番号 | 元のコードと命令・引数が一致 | Prism の AST が一致 | 既定 | `--compare=trace-events` |
| --- | --- | --- | --- | --- | --- |
| 元の 3 行 | `[1, 2]` | はい | はい | — | — |
| `if active?; run; end` | `[1]` | はい | はい | ISeq で採用 | 保留 |
| `run if active?` | `[1]` | はい | いいえ | ISeq で採用 | 保留 |

Prism と parse.y の両方で、`run` を呼ぶ直前の `0005 putself` から `[Li]` が消えました。これは `ISeq#to_a` の `:RUBY_EVENT_LINE` に対応する命令のフラグです。既定と `--sources=iseq` では、行番号と行イベントのフラグを無視します。`--compare=trace-events` は ISeq の一致を必須にし、どの命令に行イベントが付いているかも比較します。AST だけが一致する候補は採用しません。行番号そのものは比較しません。

メソッドやブロックの呼び出しと戻りなど、行以外のイベントはどちらの設定でも ISeq の比較対象です。トレースイベント自体は AST に含まれません。後置 `if` も Prism では `IfNode` ですが、終端の `end` がなく、`end_keyword_loc` が `nil` になるため、`===` では一致しません。[回帰テスト](../test/verifier_test.rb)で命令・イベント数・判定結果を確認できます。

### `Style/IfUnlessModifier` だけで比較

同じ初期コミットから `Style/IfUnlessModifier` だけを実行しました。どちらも ISeq の一致を必須にして、行イベントを比較するかどうかだけを変えています。

| オプション | 修正した件数 | 残った件数 | 変更したファイル |
| --- | ---: | ---: | ---: |
| `--compare=trace-events` | 0 | 97 | 0 |
| `--sources=iseq` | 85 | 12 | 16 |

修正した 16 ファイルはすべて `--sources=iseq --verify` で Prism の ISeq が一致しました。残った 12 件は `delegate.rb` の 1 件と `fileutils.rb` の 11 件です。各候補を個別に適用すると、いずれも `__LINE__` の値が 2 増減します。短くなった側の先頭に空行を 2 行補う実験では、12 件とも ISeq が一致しました。行イベントを無視しても、命令の引数になった行番号は比較されます。

### 全 Cop での比較

`queneau -j4 --commit=all` を使い、行イベントの比較の有無を変えました。どちらもコメント前後の空白を比較し、AST だけの一致で採用でき、警告とノード ID の変化を許します。無視する側は `--compare=comment-whitespace` で再現できます。`--compare=trace-events` を指定した場合は ISeq の一致が必須になるため、上の単独 Cop の実験とは比較条件が異なります。

| ISeq 比較での行イベントの扱い | 残った修正候補 | うち Unsafe | 収束までの周回数 |
| --- | ---: | ---: | ---: |
| 比較する | 1,115 | 247 | 4 |
| 無視する | 937 | 242 | 6 |

**残った候補は 178 件（16.0%）減りました。** 修正前の 3,177 件からの純減は 2,240 件（70.5%）です。Cop ごとに見ると、`Style/IfUnlessModifier` が 94 件から 10 件に、`Style/Semicolon` が 42 件から 0 件になるなど合計 188 件減り、`Style/RescueStandardError` が 10 件増えました。

行イベントを無視して作成した一括コミットを `--verify` で再検証すると、変更した 32 ファイルのうち 22 ファイルは Prism の ISeq、8 ファイルは parse.y の ISeq、2 ファイルは Prism の AST で一致しました。最後の 2 ファイルは `delegate.rb` と `fileutils.rb` で、行イベントを比較した結果と同じ内容でした。US-ASCII の 3 ファイルは対象外です。最終ツリーは `fd1e7082dc8b49f20b2bb7fe1c8ffc2925339a0d` です。

修正前後に同じ Ruby 配布物のテストをシード 12345 で実行しました。どちらも **1,432 テスト、10,981 アサーション、失敗 0、エラー 0、スキップ 1** でした。対象は下記のノード番号の実験と同じです。

## 過去の測定条件

以下は、ISeq の比較に行イベントを含めていたときの測定記録です。以降の「既定」は当時の設定を指します。ISeq の一致が必須の実験では、比較項目に `trace-events` を加えると同じ条件になります。当時の既定では AST だけの一致でも採用できたため、現在の `--compare=trace-events` とは条件が異なります。

## 警告の変化を許すとどうなるか

既定では、Prism の警告の増減や内容の変化を許します。`--compare=warnings` を指定すると、修正前後の警告の種類・レベル・メッセージ・件数・順序を比較し、位置だけの変化を許します。構文解析に失敗したコードはどちらでも採用しません。

同じ初期コミットから `-j4 --commit=all` で実行しました。どちらも 35 ファイルのうち 32 ファイルを変更し、US-ASCII の 3 ファイルは対象外でした。

| 比較条件 | 残った修正候補 | うち Unsafe | 修正をまとめた回数 |
| --- | ---: | ---: | ---: |
| `--compare=warnings` | 1,128 | 247 | 88 |
| 既定 | 1,115 | 247 | 90 |

**既定では残件が 13 件減りました。** `Layout/ElseAlignment` と `Layout/EndAlignment` が各 4 件、`Style/RedundantBegin` が 2 件、`Style/IfInsideElse`、`Style/NegatedIf`、`Style/SoleNestedConditional` が各 1 件です。最終ツリーの差は 6 ファイルでした。

修正の途中で警告が変化しても、別の Cop が後から解消することがあります。この実験では、変更した 32 ファイルの Prism の警告は実行開始時も終了時も 0 件で、既定で作った一括コミットも `--compare=warnings --verify` に通りました。既定の最終ツリーは `1a9242035789918e1b4bbe25cb13a46bc2d4d41e` です。修正前と修正後の Ruby 配布物のテストはどちらも 1,432 テスト、10,981 アサーション、失敗 0、エラー 0、スキップ 1 でした。

警告の変化を許しても、コードの比較条件は残ります。たとえば `Lint/Void` が使われていない整数リテラルを削除する例では ISeq が一致します。一方、`Lint/UselessAssignment` が `result = compute` を `compute` に変える例では変数への代入が消え、両方の ISeq と構文木が変わるため保留します。

## 警告の一致を必須にした場合の比較

以下の各実験では警告の一致を必須にしています。表や本文で他の比較条件に着目する場合は `--compare=warnings` の表記を省略しています。Prism の構文解析、コメントと警告の検査は共通です。比較方法が異なる複数の修正を重ねる場合も、実行開始時と修正後で少なくとも 1 つの一致を保ちます。

| 比較条件 | 残った修正候補 | うち `Style/RedundantReturn` | 変更したファイル | コミット |
| --- | ---: | ---: | ---: | ---: |
| `--sources=iseq --parsers=prism --compare=warnings` | 1,291 | 161 | 32 | 85 |
| `--compare=warnings` | 1,128 | 39 | 32 | 88 |

`--compare=warnings` では修正前の 3,177 件から 2,049 件（64.5%）減りました。`--sources=iseq --parsers=prism` と比べると残件は 163 件少なく、うち 122 件は `Style/RedundantReturn` です。US-ASCII の 3 ファイルはどちらも対象外です。

`--compare=warnings -j4 --commit` では 70、13、5、0 コミットの 4 周で収束しました。判定 1,481 件の内訳は採用 324 件、一部採用 19 件、保留 1,138 件です。`--compare=warnings -j4 --commit=all` では 1 コミットになり、最終ツリーはどちらも `4715647079998572556600e72af97bc20f2e6068` でした。

全 88 コミットを親と再比較し、延べ 343 ファイルで一致を確認しました。開始時点と最終ツリーを直接比較した場合は、Prism の ISeq で 22 ファイル、parse.y の ISeq で 8 ファイル、Prism の AST で 2 ファイル（`delegate.rb`、`fileutils.rb`）が一致しました。順に試して最初に一致した方法を数えています。

修正前と `--compare=warnings` での修正後で、下記の Ruby 配布物のテストをシード 12345 で実行しました。どちらも **1,432 テスト、10,981 アサーション、失敗 0、エラー 0、スキップ 1** でした。

### 一致する方法によって判定が変わる例

- メソッド末尾の `return 42` を `42` に変えると、Prism では末尾の `putnil` と `leave` が消えます。parse.y では両方とも `putobject 42` と `leave` だけです。既定と `--sources=iseq` では保留し、`--parsers=parse.y` と `--parsers=prism,parse.y` では採用します。
- `Layout/EmptyLines` が `p __LINE__` の前の空行を 1 行詰めると、出力も 1 小さくなります。どちらの ISeq も変わりますが、Prism の AST は `===` で一致します。既定と `--sources=ast` だけなら採用し、`--sources=iseq` では保留します。`+0.0` と `-0.0` も AST では一致します。
- `Style/MultilineTernaryOperator` で三項演算子を `if` にする修正が Prism の ISeq だけで一致し、続く `Style/RedundantReturn` の修正が parse.y の ISeq だけで一致する例があります。両方を適用すると最初のファイルとはどの方法でも一致しません。`--parsers=prism,parse.y --compare=trace-events` を指定した[回帰テスト](../test/comparison_test.rb)では、`--commit=all` と `--commit=cop` のどちらでも両方を採用し、同じ最終ツリーになります。

## Prism の命令列を必須にした実験

`--sources=iseq --parsers=prism` で 4 並列（`-j4`）を使うと、35 ファイルのうち 32 ファイルが変更され、4 周で 85 コミットになりました。判定は 1,518 件（採用 303 件、一部採用 22 件、保留 1,193 件）です。全 85 コミット、延べ 325 ファイルを同じ条件で再検証しました。

## 逐次実行と Ractor での並列実行

同じ 35 ファイルを使い、`--sources=iseq --parsers=prism --compare=node-ids` を指定した状態で `--jobs 1` と `--jobs 4` を試しました。Git の作者・コミッターと日時を揃え、同じ初期コミットから別々のブランチを作成しました。両方とも 3 ファイルを対象外とし、4 周で終了しました。

- 判定ログ 1,583 件が順序も含めて一致しました。内訳は採用 246 件、一部採用 15 件、保留 1,322 件です。1 件は 1 周の中で 1 ファイルに 1 Cop を適用したときの判定です。
- 65 コミットすべての SHA と、最終ツリー `2be980eaad087b47568bb16bb98444304766a047` が一致しました。
- 全 65 コミットをそれぞれ `--sources=iseq --parsers=prism --compare=warnings,node-ids --jobs 1 --verify` と `--sources=iseq --parsers=prism --compare=warnings,node-ids --jobs 4 --verify` で再検証しました。40 コミットは複数ファイルにまたがり、延べ 261 ファイルの結果が一致しました。

次のように同じ作業ディレクトリから比較できます。コミット日時を固定しなくても、各段階のツリー ID と件名を比較できます。

```sh
queneau --sources=iseq --parsers=prism --compare=warnings,node-ids,trace-events --jobs 1 --commit --branch serial > serial.jsonl
queneau --sources=iseq --parsers=prism --compare=warnings,node-ids,trace-events --jobs 4 --commit --branch parallel > parallel.jsonl
git log --reverse --format='%T %s' HEAD..serial > serial.trees
git log --reverse --format='%T %s' HEAD..parallel > parallel.trees
diff -u serial.trees parallel.trees
git diff --exit-code serial parallel
```

## 修正案の並列生成とコミットのまとめ方

同じ 35 ファイルに対して、修正案の生成も 4 プロセスに分けました。`--sources=iseq --parsers=prism --compare=warnings,node-ids --jobs 4 --commit --branch parallel` の判定ログと 65 コミットの SHA は上記の結果と一致しました。`--sources=iseq --parsers=prism --compare=warnings,node-ids --jobs 4 --commit=all --branch parallel` を別のチェックアウトで実行すると、同じ 65 段階の修正が 1 コミットになりました。最終ツリーはどちらも `2be980eaad087b47568bb16bb98444304766a047` です。一括コミットは `--sources=iseq --parsers=prism --compare=warnings,node-ids --jobs 4 --verify=all HEAD..parallel` で全 32 ファイルを再検証しました。

```sh
queneau --sources=iseq --parsers=prism --compare=warnings,node-ids,trace-events -j4 --commit=cop --branch per-cop
queneau --sources=iseq --parsers=prism --compare=warnings,node-ids,trace-events -j4 --commit=all --branch together
git diff --exit-code per-cop together
git rev-list --count HEAD..together
queneau --sources=iseq --parsers=prism --compare=warnings,node-ids,trace-events -j4 --verify=all HEAD..together
```

作業ファイルの `--diff` でも、同じ 35 ファイルに対して次の 5 Cop を 4 並列、逐次、逐次、4 並列の順で実行しました。起動から終了までの平均は逐次 18.79 秒、4 並列 16.81 秒で、約 11% 短くなりました。差分と判定ログは 4 回ともバイト単位で一致しました。CPU 上限が 4 コア相当の Linux で各 2 回測った結果です。ファイルごとの処理量の偏りや Cop によって速度は変わります。

```sh
queneau --sources=iseq --parsers=prism --compare=warnings,node-ids,trace-events --jobs 4 --only Style/AndOr,Style/HashSyntax,Style/StringLiterals,Layout/SpaceAroundOperators,Style/RedundantSelf --diff
```

## ノード番号の比較を外すとどうなるか

この実験では Prism の ISeq の一致を必須にし、ノード ID の比較だけを切り替えました。`--sources=iseq --parsers=prism` は ISeq ごとの `node_id` と命令ごとの `node_ids` を無視し、`--sources=iseq --parsers=prism --compare=node-ids` は両方を比較します。

**ノード ID を無視すると残件が 149 件少なくなりました。** ノード ID を比較した場合に残った 1,440 件の 10.3% に当たります。修正前の 3,177 件に対する純減率は 54.7% から 59.4% に上がりました。35 ファイルのうち US-ASCII の 3 ファイルはどの方式でも対象外です。

| 比較から外した番号 | 残件 | うち Unsafe | 採用した Cop | 修正をまとめた回数 |
|---|---:|---:|---:|---:|
| なし（`--sources=iseq --parsers=prism --compare=node-ids`） | 1,440 | 303 | 60 | 65 |
| `node_id` のみ | 1,440 | 303 | 60 | 65 |
| `node_ids` のみ | 1,437 | 300 | 60 | 65 |
| 両方（`--sources=iseq --parsers=prism`） | 1,291 | 237 | 75 | 85 |

片方だけを外した 2 行は、比較処理を個別に切り替えた実験用のプレビューです。番号が両方とも変わる修正は、片方だけを外しても保留されます。たとえば `if x = a and b` を `if (x = a) && b` に変えると、括弧の追加に伴って両方の番号が変わります。

### どの修正が増えたか

| Cop | `--sources=iseq --parsers=prism --compare=node-ids` の残件 | `--sources=iseq --parsers=prism` の残件 | 純減 |
|---|---:|---:|---:|
| `Style/RedundantSelf` | 116 | 56 | 60 |
| `Style/AndOr`（Unsafe） | 39 | 1 | 38 |
| `Lint/AssignmentInCondition`（Unsafe） | 34 | 6 | 28 |
| `Style/RedundantBegin` | 13 | 3 | 10 |
| `Style/GuardClause` | 21 | 16 | 5 |

全 Cop を通して減った分が 161 件、増えた分が 12 件でした。増えた分のうち 10 件は `Layout/EmptyLinesAroundBlockBody` です。両方の番号を外したときは各周 69、11、5、0 コミットで収束しました。最終ツリーは `816c9cfc5a8ee9d8403193c819051883e9d33be3` です。`--sources=iseq --parsers=prism --compare=node-ids` を指定した結果との差は 19 ファイル、追加 257 行、削除 261 行です。

### 観測できた違い

- **RDoc のページが消えました。** `Lint/LiteralAsCondition` は `lib/English.rb` から `module English end if false` を削除しました。このモジュールは実行時に定義されませんが、RDoc は説明文の関連付けに使っています。このコミットの前後で `rdoc -q --no-search-index lib/English.rb` を実行すると、RDoc 8.1.0 が `doc/English.html` を生成するのは修正前だけでした。
- **エラーの下線が変わりました。** メソッド内の `self.missing(1)` を `Style/RedundantSelf` で `missing(1)` にすると、同じ `NoMethodError` でも、先頭フレームの `RubyVM::AbstractSyntaxTree.node_id_for_backtrace_location` が 3 から 1 に変わりました。例外の詳細表示で下線が付く範囲も `.missing` から `missing` に変わりました。
- **分岐カバレッジの記録が変わりました。** `Style/UnlessElse` で `unless flag` を `if flag` にして両側を入れ替えると、同じ入力で同じ値を返しても、`Coverage.start(branches: true)` で記録される通過箇所は `unless` の `else` 側から `if` の `then` 側に移りました。

### 実行したテスト

修正前、`--sources=iseq --parsers=prism --compare=node-ids`、`--sources=iseq --parsers=prism` の 3 通りで Ruby 配布物のテストを同じシード 12345 で実行しました。いずれも **1,432 テスト、10,981 アサーション、失敗 0、エラー 0、スキップ 1** でした。下の AST 比較実験の対象に forwardable、ipaddr、prettyprint、timeout、tmpdir、optparse、pathname を追加しました。残る変更ファイルについても English の別名、CGI のエスケープ、Bundler の設定パス、RubyGems、`un.rb` の引数変換を個別に確認しました。

19 ファイルの修正前後を、下の AST 比較実験と同じ 8 通りのコンパイル設定で比べました。標準設定では 19 ファイルすべてで番号を除いた ISeq が一致しました。`peephole_optimization: false` の場合に限り、English、bundler、open-uri、optparse、prettyprint、timeout の 6 ファイルで ISeq に差がありました。別のコンパイル設定での動作までは保証できません。

## AST の一致を条件から外すとどうなるか

この実験ではノード ID の比較を有効にしたまま、旧設定（Prism の ISeq・AST・ノード ID がすべて一致） と `--sources=iseq --parsers=prism --compare=node-ids` を比較しました。両方とも ISeq・コメント・警告の位置を無視します。構文解析は両方で行い、AST の `===` による比較だけを切り替えました。

**残った候補が 1,503 件から 1,440 件に減りました。** AST 比較時の残件の 4.2% に当たる 63 件です。修正前の 3,177 件に対する純減率は 2.0 ポイント上がりました。

| 観測項目 | 旧設定（Prism の ISeq・AST・ノード ID がすべて一致） | `--sources=iseq --parsers=prism --compare=node-ids` |
|---|---:|---:|
| 修正前からの純減 | 1,674 件 | 1,737 件 |
| 純減率 | 52.7% | 54.7% |
| 残った候補のうち Unsafe | 303 件 | 303 件 |
| 変更したファイル | 32 | 32 |
| 採用した Cop | 52 種類 | 60 種類 |
| 各周のコミット数 | 47 → 8 → 2 → 0 | 55 → 8 → 2 → 0 |
| 同じ設定で再検証したコミット | 57 / 57 | 65 / 65 |
| 修正後にもう一度実行 | 0 コミット | 0 コミット |

### 追加で通った修正

2 つの最終ツリーの差は 12 ファイル、追加 51 行、削除 51 行でした。同じ行に複数の違反があるため、行数と候補数は異なります。8 種類とも今回追加された候補は Safe でした。

| Cop | 旧設定（Prism の ISeq・AST・ノード ID がすべて一致） の残件 | `--sources=iseq --parsers=prism --compare=node-ids` の残件 | 純減 |
|---|---:|---:|---:|
| `Style/CharacterLiteral` | 30 | 0 | 30 |
| `Style/HashSyntax` | 19 | 0 | 19 |
| `Lint/AmbiguousBlockAssociation` | 3 | 0 | 3 |
| `Style/MultilineIfThen` | 3 | 0 | 3 |
| `Style/SymbolArray` | 3 | 0 | 3 |
| `Style/WordArray` | 3 | 0 | 3 |
| `Style/MethodCallWithoutArgsParentheses` | 29 | 28 | 1 |
| `Style/MethodDefParentheses` | 1 | 0 | 1 |

たとえば `fileutils.rb` の `dir.chomp(?/)` が `dir.chomp('/')` に変わりました。対して `Style/RedundantReturn` の 161 件はすべて残りました。メソッドの最後の `return 42` を `42` にする例では、MRI 4.1.0-preview2 の命令列から末尾の `putnil` と `leave` が消えます。

旧設定（Prism の ISeq・AST・ノード ID がすべて一致）では AST の差を見つけた時点で比較が終わります。両方の最終周回で Cop とファイルの組を照合したところ、`AST` が理由だった 291 組のうち、候補が消えたのは 17 組でした。残る 274 組は `ISeq` の差で保留されました。

### 壊れる例

次のコードをファイルに保存して実行すると `2` が出ます。`Style/HashSyntax` が `{ :limit => 10 }` を `{ limit: 10 }` にすると、最後の行で `NoMethodError` になります。`defaults` の戻り値は同じです。この例では **位置情報も含めた `ISeq#to_binary` が `source_hash` の 8 バイトを除いて一致** しました。

```ruby
def defaults
  { :limit => 10 }
end
entry = Ruby::Prism.find(method(:defaults)).body.body.first.elements.first
puts entry.operator.length
```

`Ruby::Prism.find` はメソッドの構文木を返します。`entry.operator` は修正前は `"=>"`、修正後は `nil` です。これは実際の RuboCop の修正で再現した例で、構文木を調べる処理が違いを観測しています。

コンパイル時の前提にも注意が必要です。たとえば `__LINE__` だけのファイルを `1` に置き換えると、開始行を 1 とする検証では ISeq が一致します。ところが `eval(source, binding, "example.rb", 42)` では結果が 42 から 1 に変わります。これは比較の限界を調べるための手作りの例です。`--sources=iseq --parsers=prism` では空行によって `__LINE__` の値自体が変わる修正を ISeq の差で保留します。既定では AST の一致によって採用される場合があります。

### 動作を確かめた範囲

- 修正前・旧設定（Prism の ISeq・AST・ノード ID がすべて一致）・`--sources=iseq --parsers=prism --compare=node-ids` の 3 通りで、Ruby 配布物のテストを同じシード 12345 で実行しました。いずれも 743 テスト、5,477 アサーション、失敗 0、エラー 0、スキップ 1 でした。対象は delegate、find、open3、pp、tempfile、time、fileutils、open-uri と resolv の一部です。ローカル通信を使うテストには net-ftp 0.3.8 を追加しました。
- 上記で読み込まれなかった差分のある 3 ファイルは、RubyGems のファイル検索と依存解決、`Gem::BUNDLED_GEMS` の定数、`un.rb` の HTTP サーバー用引数の変換を別途確認しました。HTTP サーバーはテスト用の代替実装を使いました。
- 差が出た 12 ファイルは既定のコンパイル設定に加え、文字列凍結の有効・無効、4 つの最適化の個別無効化、末尾呼び出し最適化の有効化の計 8 通りで比較しました。全 96 組で Queneau が比較対象にする ISeq の内容が一致しました。
- `--sources=iseq --parsers=prism --compare=node-ids` の最終ツリーは `2be980eaad087b47568bb16bb98444304766a047` です。今回の標準ライブラリのテストでは新たな失敗は見つかりませんでした。ライブラリ全体や別の実行環境での等価性まで保証するものではありません。

## 位置情報の比較による違い（Prism の ISeq、AST とノード ID を比較）

**コメントと警告の位置を比較から外すと、残った自動修正候補は 1,783 件から 1,503 件に減りました。** 同じ入力 3,177 件に対する純減率は 43.9% から 52.7% に上がりました。前回より 280 件多く減り、前回の残件の 15.7% に当たります。

| 観測項目 | 位置も比較 | ISeq の位置だけ無視 | ISeq・コメント・警告の位置を無視 |
|---|---:|---:|---:|
| 修正前の自動修正候補 | 3,177 件 | 3,177 件 | 3,177 件 |
| 修正後の自動修正候補 | 2,187 件 | 1,783 件 | 1,503 件 |
| 修正前からの純減 | 990 件 | 1,394 件 | 1,674 件 |
| 純減率 | 31.2% | 43.9% | 52.7% |
| 修正後の候補のうち Unsafe | 312 件 | 312 件 | 303 件 |
| 候補が残った Cop とファイルの組 | 477 | 437 | 352 |
| 変更したファイル | 28 | 30 | 32 |
| 追加行 / 削除行 | 843 / 843 | 1,219 / 1,216 | 1,472 / 1,382 |
| 採用した Cop | 31 種類 | 38 種類 | 52 種類 |
| 各周のコミット数 | 30 → 2 → 0 | 37 → 2 → 0 | 47 → 8 → 2 → 0 |
| 親と比較して再検証したコミット | 32 / 32 | 39 / 39 | 57 / 57 |
| 修正後にもう一度実行 | 0 コミット | 0 コミット | 0 コミット |

各回とも 35 ファイルのうち 32 ファイルを検査しました。US-ASCII を明示した `erb.rb`、`mkmf.rb`、`securerandom.rb` は対象外です。命令のオペランドに入る `__LINE__` の値はどの方式でも比較します。

### 件数の読み方

修正前と各方式の最終ツリーをそれぞれ調べ直し、Queneau が `-A` 相当で取得した自動修正可能な違反を 1 件ずつ数えました。各ファイルで `Inspector#discover` が返した各 Cop について、`Inspector#propose` の `fixes` の件数を足しました。すべての最終ツリーで、最後の周の `decision` の `pending` と Cop・ファイルごとに一致しました。

修正に伴い別の違反が生まれたり消えたりします。たとえば今回、`Layout/EmptyComment` の候補が新たに 1 件生まれました。したがって「純減」は修正前後の件数の差です。採用した編集操作の回数や、RuboCop が報告する全違反に対する割合は表していません。

### コメントと警告のどちらが効いたか

ISeq の位置を無視したまま、同じ入力を使って片方ずつ比較条件を変えました。

| コメントの位置 | 警告の位置 | 残った候補 | 採用した Cop |
|---|---|---:|---:|
| 比較 | 比較 | 1,783 件 | 38 種類 |
| 比較 | 無視 | 1,783 件 | 38 種類 |
| 無視 | 比較 | 1,503 件 | 52 種類 |
| 無視 | 無視 | 1,503 件 | 52 種類 |

この入力では、警告の位置だけを変えても判定ログの全 `decision` と最終ツリーは一致しました。別の例では、未使用変数の代入 `x = 1` と `y = 2` の間に空行が 2 行あると、`Layout/EmptyLines` が空行を 1 行に詰めます。`y` の警告が 4 行目から 3 行目に移っても、内容が同じなので採用できます。

### 残件が減った例

| Cop | ISeq の位置だけ無視 | 今回 | 減った件数 |
|---|---:|---:|---:|
| `Layout/EmptyLineAfterGuardClause` | 153 | 43 | 110 |
| `Layout/ExtraSpacing` | 56 | 0 | 56 |
| `Layout/EmptyLinesAroundClassBody` | 41 | 0 | 41 |
| `Style/CommentedKeyword`（Unsafe） | 9 | 3 | 6 |
| `Style/AndOr`（Unsafe） | 42 | 39 | 3 |

最初の 3 種類で 207 件減りました。Unsafe の候補は入力時に 349 件あり、前回からさらに減った 9 件は表の 2 種類です。たとえば `lib/timeout.rb` では、行末のコメントが 1 文字左に移る次の修正が通りました。

```diff
-until @queue.empty? and !requests.empty? # wait to have at least one request
+until @queue.empty? && !requests.empty? # wait to have at least one request
```

最終周回で保留した 352 組について、最初に見つかった差は構文木 291 組、警告 25 組、ISeq 19 組、コメント 17 組でした。保留した修正が誤りであるとは限りません。

### 検証できたことと限界

57 コミットを 1 件ずつ再検証し、変更した 32 ファイルは最初と最後を直接比較しても検証を通りました。最終 Git ツリーは `f57710a17f82f396590e73256d216019008bf463` で、再実行時も一致しました。

**コメントが移ると、生成されるドキュメントが変わることがあります。** `Style/CommentedKeyword` のコミットとその親から `lib/pathname.rb` を取り出し、それぞれに `rdoc -q --no-search-index lib/pathname.rb` を実行しました。RDoc 8.1.0 では、次の変更で `FileUtils *` が `Pathname` のクラス説明に加わりました。同様に `tmpdir *` も加わりました。

```diff
-class Pathname # * FileUtils *
+# * FileUtils *
+class Pathname
```

このような変更を避けたい場合は、該当 Cop のコミットを取り込まないか、`.rubocop.yml` でその Cop に `AutoCorrect: false` を指定できます。

## 回帰テストで扱うケース

- 実際の `rubocop -a` と `rubocop -A` の差、同一の Unsafe Cop の採用例と保留例
- `--sources=iseq` の有無と各パーサーの指定、AST 単独指定と `--compare=node-ids` の競合、Git の再検証、構文木を読むコードが壊れる例、コンパイル開始行を変える例
- 複数の Cop が異なる方法で一致し、変更全体が一致しなくなるケース
- 複数バイトのノード番号、壊れた長さや不正な可変長整数、ノード番号を無視したときのローカル変数・例外処理・キーワード引数の違い
- 行や列だけが変わる修正、`__LINE__` の値が変わる修正、トレースイベントの変化
- コメントや警告の移動、本文・順序・重複の変化、`--compare=warnings` の有無による判定の違い、シバンやマジックコメントが有効でなくなる移動
- 可変長整数のサイズが変わる行移動、キーワード引数、ネストしたメソッドやブロック、例外処理
- マジックコメント、文字列の凍結、符号付きゼロ、数値の型、Hash の挿入順
- ISeq ヘッダー・ソースハッシュ不一致、未知の命令、構文エラー、エンコーディング、`__END__`
- 1 ファイル内の部分採用、採用後の再解析、単独 Cop の循環、複数 Cop の循環、試行上限と周回上限
- 複数ファイルの 1 コミットへの集約、実行権限、シンボリックリンク、特殊文字を含むパス
- 未追跡ファイルと作業差分の保護、ステージへの混入、フックがコミット内容を変えた場合の中断
