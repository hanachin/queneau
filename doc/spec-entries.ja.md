# 修正ごとに使った前提を検査する

[意味論の設計](semantics.ja.md) · [160 宣言での再集計](#型に関係する宣言を使った組) · [標準ライブラリの測定](semantic-coverage.ja.md) · [実行手順](../tool/cop_audit/README.md#採用した組ごとに前提を取り出す)

RuboCop の spec から採取した入力に、該当する Cop だけをかけ直しました。RuboCop 本体の `-A` で変更のあった 10,232 組のうち、`--lean` が前提なしで採用したのは 3,500 組です。[測定用の前提](../tool/cop_audit/spec-assumptions.txt)を加えると **647 組増えて 4,147 組** になりました。個々のアプリケーションで同じ前提が成り立つかは測定していません。

## 比較する単位

同じ Cop と元のソースの組を 1 回だけ使います。同じ入力に `-a` と `-A` を別々に適用し、元のソースとそれぞれの結果を比較しました。1 組には同時に複数箇所の修正が入ることがあります。標準ライブラリで `-a` を先に実行して残った Unsafe の指摘 347 件とは、分母も数え方も異なります。

| 修正を生成したもの | 変更のあった組 | 前提なし | 前提あり | 追加 |
| --- | ---: | ---: | ---: | ---: |
| RuboCop `-a` | 6,885 | 3,404 | 3,675 | 271 |
| RuboCop `-A` | 10,232 | 3,500 | 4,147 | 647 |
| Rails `-a` | 652 | 0 | 202 | 202 |
| Rails `-A` | 1,581 | 0 | 203 | 203 |
| RSpec `-a` | 401 | 79 | 79 | 0 |
| RSpec `-A` | 475 | 79 | 79 | 0 |

RuboCop 本体の追加 647 組には、`-a` でも同じ修正が出た 271 組が含まれます。残る 376 組では `-A` だけに変更がありました。

| Cop | 両モード共通 | `-A` だけ |
| --- | ---: | ---: |
| `Lint/RedundantTypeConversion` | 255 | 0 |
| `Style/SafeNavigation` | 0 | 306 |
| `Style/DoubleNegation` | 0 | 18 |
| `Lint/RedundantSafeNavigation` | 0 | 16 |
| `Lint/SafeNavigationConsistency` | 0 | 14 |
| `Style/YodaCondition` | 0 | 9 |
| `Style/NonNilCheck` | 7 | 0 |
| `Style/NilComparison` | 6 | 0 |
| `Style/RaiseArgs` | 0 | 5 |
| `Style/SpecialGlobalVars` | 0 | 4 |
| `Style/SlicingWithRange` | 0 | 3 |
| `Lint/Void` | 2 | 0 |
| `Lint/SymbolConversion` | 1 | 0 |
| `Style/PreferredHashMethods` | 0 | 1 |

`Style/SafeNavigation` は `a8015b6` で 228 組でした。[条件の判定を含む変更](repeated-reads.ja.md#条件にメソッド呼び出しがある場合)で 54 組、[途中の値を何度も読み直す変更](repeated-reads.ja.md#途中の値を何度も読み直す場合)で 24 組増えました。連鎖の途中に `&&` があったのは 6 組、`&.` があったのは 18 組です。ほかの Cop の採否は同じでした。

Rails の追加分は [Active Support の別名](method-aliases.ja.md) 202 組と、`-A` に限り `Rails/SafeNavigationWithBlank` の 1 組です。後者は `do_something unless foo&.blank?` を `do_something unless foo.blank?` に直す例です。`non-nil:foo` で採用できました。`foo` が `nil` なら、Active Support の通常の `nil.blank?` は `true` を返し、変更前だけ `do_something` が呼ばれます。

## 抽出した宣言だけで足りるか

1. 追加で採用した修正の前後から IBF を作り、[Lean の検査](../tool/flow_check/experiments/SiteInventory.lean)で各変更区間の宣言と入口の条件を列挙します。
2. その修正で参照した宣言だけを残し、同じソースの組をもう一度 Queneau に渡します。
3. 指定を減らしても採用できるか調べます。同じ名前で内容を変えた場合も別に記録します。

本体の 647 組には 719 区間ありました。全組で[全入口の条件](entry-conditions.ja.md)を抽出でき、このうち 629 組は [`Uniform.binary`](../tool/flow_check/BodyProtocols.lean) の対象になりました。この定理は、対象の操作が宣言どおりに振る舞う限り、個別の入口の値に条件を置かずに実行の一致を示します。

このうち [読み取りと判定の実装を与える定理](repeated-reads.ja.md#条件にメソッド呼び出しがある場合)を適用できたのは 363 組です。`Style/SafeNavigation` 306 組すべてと、ほかの 6 Cop の 57 組が含まれます。これらも前提ありの件数に含まれています。

1 組で使った宣言は 1 個が 127 組、2 個が 382 組、3 個が 55 組、4 個が 75 組、5 個が 8 組でした。重複を除くと 87 通りです。本体 647 組と Rails 203 組はどれも、抽出した宣言だけで再び採用できました。この試行では、その真部分集合で通る組はありませんでした。

たとえば `2 == foo(1 == bar)` を `foo(bar == 1) == 2` に直す修正には、`integer-order:foo` と `integer-order:bar` の両方が必要でした。[入れ子の証明と条件が崩れる例](integer-order.ja.md#入れ子になった比較)を参照できます。

## Queneau の候補選択でも再現できるか

上の表は RuboCop の `--only` で指定した Cop の最終結果を比較したものです。同じ元コードに、各組で抽出した前提だけを使い、Queneau の通常の候補選択をかけました。最終結果のバイト列まで一致した組を数えました。

| RuboCop 本体の設定 | `-a` でも同じ変更が出た 271 組 | `-A` の追加 647 組 |
| --- | ---: | ---: |
| `NewCops: disable` | 15 | 391 |
| `NewCops: enable` | 271 | 647 |

Queneau は無効な Cop を実行しません。`disable` では `Lint/RedundantTypeConversion` の 255 組と `Lint/SymbolConversion` の 1 組で候補が出ませんでした。`enable` では 640 組が 1 回の採用で一致し、`Style/SafeNavigation` の 7 組は 2 回採用して一致しました。

`enable` の再測定では `Style/HashLookupMethod` が `ENV.fetch(key)` の変更を提案しなくなり、`-A` の分母は 10,231 組でした。追加の 647 組とその証明に必要な前提は両設定で同じでした。

## 引数やブロックの条件を加えた測定

同じ 63 個に以下の 5 個を加えました。`Style/SafeNavigation` で `baz` の再評価を省く例、ブロックを渡した `one` の後に `&.` が付く例、`[1]` を読み直す例が各 6 組ずつ追加で通りました。`-a` は 3,675 組のままで、`-A` は **10,232 組中 4,165 組** になりました。

```sh
laws="$(paste -sd, "$tool/spec-assumptions.txt"),pure:baz,non-false:baz,non-nil:one/0/block,pure:[]/1,truthy:[]/1"
```

前提なしから増えた 665 組には 743 区間あり、すべてで全入口の条件を抽出できました。どの組も抽出した宣言だけで再検査に通り、その真部分集合では通りませんでした。別の宣言に置き換えて通るものが 227 組ありました。`Uniform.binary` の範囲は 647 組、`Getters.binary` の範囲は 381 組で、後者には [`Style/SafeNavigation` の採用 324 組](repeated-reads.ja.md#保留した分岐に割り込みを入れる)がすべて含まれます。

`NewCops: disable` では最終結果を候補選択から再現できたものが 409 組、`enable` では 665 組でした。後者では 658 組が 1 回の採用、7 組が 2 回の採用で一致しました。[`pure:[]/1` などの前提が崩れる具体例](stdlib-observations.ja.md#引数と添字の読み直しで実行回数が変わる)も調べました。

## 戻り値の条件を呼び出しごとに絞った測定

`NewCops: enable` の同じ入力で、[前方ジャンプを含めた 72 個の宣言](forward-jumps.ja.md)に[呼び出しを絞った 23 個の宣言](../tool/cop_audit/result-assumptions.txt)を加えました。

| モード | 修正があった組 | 前提なし | 72 個 | 95 個 |
| --- | ---: | ---: | ---: | ---: |
| `-a` | 6,885 | 3,404 | 3,750 | 3,838 |
| `-A` | 10,231 | 3,500 | 4,273 | 4,361 |

増えた 88 組は両モードで同じ [`Lint/RedundantTypeConversion` の修正](identity.ja.md#呼び出しを絞った場合の追加記録)です。72 個のときの採用はすべて残りました。95 個の条件で前提なしから増えた 861 組すべてで、全入口の条件を抽出でき、抽出した宣言だけで完成案を再現できました。候補の比較は 854 組が 1 回、7 組が 2 回でした。

同じ採用でも最初に使う証明が変わります。`Lint/RedundantTypeConversion` の 343 組のうち 31 組は、型の宣言だけの測定では `Typed.binary` の範囲に入り、今回は `string-conversion` だけで通りました。宣言が実際のコードに合うかは別の問題です。[同名の定数が別のクラスを指す例](safe-autocorrection.ja.md#定数の参照先と戻り値の型)では、誤った宣言で結果の変わる修正を通せます。

## 連続する `&.` の測定

さらに[戻り値に関する 14 個の宣言](../tool/cop_audit/navigation-assumptions.txt)を加えた場合は、`-a` が 6,885 組中 3,838 組、`-A` が 10,231 組中 **4,427 組**になりました。95 個で採用した組は残り、[`Lint/SafeNavigationChain` の 66 組](repeated-reads.ja.md#先にある分岐の飛び先が変わる場合)が加わりました。前提なしから増えた 927 組のすべてで全入口の条件が取れ、抽出した宣言だけで再検査と候補選択を再現できました。

## 短絡評価で通らない経路を除く測定

109 個に[分岐に関する 15 個の宣言](../tool/cop_audit/branch-assumptions.txt)を加えると、`-a` は 6,885 組中 3,838 組、`-A` は 10,231 組中 **4,502 組**になりました。前回の採用はすべて残り、[`Lint/UselessOr` の 70 組](branch-polls.ja.md)と、`&.` の除去も含む `Lint/RedundantSafeNavigation` の 5 組が増えました。

前提なしから増えた 1,002 組で全入口の条件を確認し、それぞれで抽出した宣言だけを使って再検査と候補選択を再現できました。974 組は 1 回、28 組は 2 回の比較で同じ完成案になりました。回数を観測すると[割り込みが届く前に実行される処理が変わる例](branch-polls.ja.md#割り込みの位置が変わる例)があります。

## 条件式で値を読み直す場合の測定

[2 通りの経路を比較する実験](branch-polls.ja.md#真偽の両方があり得る場合)で、前節の 124 個と、読み取りに関する 8 個の宣言を使いました。前節で採用できた組は残り、両モードで `Style/RedundantCondition` の同じ 28 組が増えました。

| モード | 対象 | 前提なし | 132 個 | 増分のうち全入口の条件と選択を再現できた組 |
| --- | ---: | ---: | ---: | ---: |
| `-a` | 6,885 | 3,404 | 3,866 | 462 / 462 |
| `-A` | 10,231 | 3,500 | 4,530 | 1,030 / 1,030 |

## 条件式が真偽値を返す場合の測定

132 個に [14 個の `boolean` 宣言](../tool/cop_audit/boolean-assumptions.txt)を追加し、[分岐の前後でどの値が残るか](branch-polls.ja.md#条件式から真偽値を取り出す場合)を調べました。2026 年 12 月 27 日の測定です。

| モード | 対象 | 前提なし | 146 個 | 増分のうち全入口の条件と選択を再現できた組 |
| --- | ---: | ---: | ---: | ---: |
| `-a` | 6,885 | 3,404 | 3,885 | 481 / 481 |
| `-A` | 10,231 | 3,500 | 4,601 | 1,101 / 1,101 |

前回の採用はすべて残りました。両モードで `Style/RedundantCondition` が 11 組、`Style/RedundantConditional` が 8 組増えました。後者の 4 組には `boolean:==/1`、残りの 4 組には `boolean-negation` を使いました。どちらも[前提の成り立たない Ruby の例](safe-autocorrection.ja.md#演算子の戻り値)があります。`-A` ではさらに `Style/IfWithBooleanLiteralBranches` の 52 組を採用しました。この集計には条件分岐内の `&&` や `||` を新たにたどる検査は含めていません。

## 複数の条件と合流先を対応付けた測定

同じ 146 個の宣言で、[短絡評価と合流先の検査](branch-polls.ja.md#複数の条件を短絡評価する場合)まで使った結果です。前節の採用はすべて残りました。

| モード | 対象 | 前提なし | 146 個 | 増分のうち全入口の条件と選択を再現できた組 |
| --- | ---: | ---: | ---: | ---: |
| `-a` | 6,885 | 3,404 | 3,963 | 559 / 559 |
| `-A` | 10,231 | 3,500 | 4,693 | 1,193 / 1,193 |

両モードで前節より 78 組増えました。内訳は `Style/SoleNestedConditional` が 25 組、`Style/GuardClause` が 13 組、`Style/NestedModifier` が 10 組、`Style/EmptyCaseCondition` が 9 組、`Style/Next` が 8 組、`Style/RedundantCondition` が 7 組、`Style/ConditionalAssignment` が 6 組です。`-A` ではさらに `Style/IfWithBooleanLiteralBranches` の 10 組と `Style/IdenticalConditionalBranches` の 4 組が増えました。

`-A` の増分 1,193 組のうち、1,164 組は 1 回、29 組は 2 回の比較で完成案を再現しました。2 回比較した中には、1 回だけ採用したものが 14 組、両方を採用したものが 15 組あります。[実験のコマンド](branch-polls.ja.md#rubocop-1930-の-spec-での測定)には宣言の順番も記載しています。

## ローカル変数の再代入情報と捕捉を照合した測定

146 個に [`closed-captures`](forward-jumps.ja.md#ローカル変数に代入する場合)を加えました。`Style/ConditionalAssignment` が 19 組、`Style/RedundantCondition` が 2 組増えました。`-A` ではさらに `Style/IdenticalConditionalBranches` が 1 組増えました。どちらの分岐でも最後に行う `x = do_something` を `end` の後にまとめる変更です。

| モード | 対象 | 前提なし | 147 個 | 増分のうち全入口の条件と選択を再現できた組 |
| --- | ---: | ---: | ---: | ---: |
| `-a` | 6,885 | 3,404 | 3,984 | 580 / 580 |
| `-A` | 10,231 | 3,500 | 4,715 | 1,215 / 1,215 |

前節の採用はすべて残りました。`-A` の増分では 1,183 組が 1 回、32 組が 2 回の比較で完成案を再現しました。新たな 22 組すべてで、捕捉の前提が検査に使われています。捕捉を後から加えられる実行環境では[共有可否が変わります](forward-jumps.ja.md#ファイルの外から変数を捕捉する例)。

## `nil` と `false` の経路を別々に照合した測定

前節と同じ 147 個を使いました。最初に、分岐の前後で同じ値を読み直す経路を扱えるようにしました。次に、[`nil?` などの判定の後で `false` に対してもメソッドを呼ぶ経路](repeated-reads.ja.md#false-も呼び出しの対象になる場合)を加えました。

| モード | 対象 | 前提なし | 読み直しの経路を追加 | `nil` 判定を追加 | 前提なしからの増分のうち全入口の条件と選択を再現できた組 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `-a` | 6,885 | 3,404 | 3,996 | 3,996 | 592 / 592 |
| `-A` | 10,231 | 3,500 | 4,739 | 4,853 | 1,353 / 1,353 |

前節の採用はすべて残りました。`-A` の 138 組の増分は `Style/SafeNavigation` 126 組、`Style/SoleNestedConditional` 6 組、`Style/OneLineConditional` 3 組、`Lint/SafeNavigationWithEmpty` 2 組、`Style/NestedModifier` 1 組です。うち 114 組は 2 段階目に増えた `Style/SafeNavigation` です。前提なしから増えた 1,353 組では、1,321 組が 1 回、32 組が 2 回の比較で完成案に達しました。抽出した宣言だけですべて再現でき、349 組は別の宣言でも通りました。

拡張では最初と同じ 96 宣言で Rails が `-a` 652 組中 202 組、`-A` 1,581 組中 204 組、RSpec が `-a` 401 組中 79 組、`-A` 475 組中 79 組でした。増えた 1 組は Rails の `-A` の `Rails/SafeNavigationWithBlank` です。

```ruby
do_something unless foo&.bar&.blank?
do_something unless foo&.bar.blank?
```

この例だけで試すと `non-nil:foo,non-nil:bar` の両方が必要です。`foo` が `nil` でも `bar` の戻り値が `nil` でも、変更後だけ `nil.blank?` を評価します。Active Support 8.1.4.1 でこの二つの入力を試すと、どちらも変更前だけ `do_something` を呼びました。`bar` が `false` を返すとどちらも呼ばず、`0` を返すとどちらも呼びました。

## 別の前提で通る場合

| 一つだけ変更した指定 | RuboCop 本体の採用が維持された組 |
| --- | ---: |
| `truthy` → `non-false` | 106 |
| `truthy` → `non-nil` | 96 |
| `pure` → `unobserved-repeat` | 52 |

重複を除くと 215 組です。`foo && foo.run` では `foo` が `nil` でもよく、`false` は許せません。`foo&.run` から `&.` を外す場合は `false` でも両方で同じ呼び出しをし、`nil` は許せません。繰り返す呼び出しについても、[最初の呼び出しに作用を許す条件](repeated-reads.ja.md)を別に試しました。

追加が 569 組だった時点で、宣言を 116 個から実際に参照した 63 個に元の順序で絞っても、本体の全入力で採否と最初に成功した判定は同じでした。63 個を辞書順にすると採否は同じで、`to_s` の 33 組、グローバル変数の 3 組で最初に成功する判定が変わりました。見つけた宣言は一つの証明に使った条件で、ほかの証明が存在しないことまでは言えません。

## 型に関係する宣言を使った組

[開発計画](plan.ja.md)の出発点として、147 宣言に[条件をまたぐ読み取り](stable-reads.ja.md)の 13 宣言を加えた測定を再集計しました。RuboCop 1.93.0 の本体で `NewCops: enable`、Queneau は `--lean --sources=iseq,flow,guards` です。「前提なし」はこの指定で `--assume` を使わなかった結果です。

| モード | 修正のあった組 | 前提なし | 160 宣言あり | 増分 |
| --- | ---: | ---: | ---: | ---: |
| `-a` | 6,885 | 3,404 | 4,229 | 825 |
| `-A` | 10,231 | 3,500 | 5,086 | 1,586 |

各モードの増分を、採用時に使った宣言の名前で分類しました。`returns`、`boolean`、`truthy`、`non-nil`、`non-false` を型や値に関する宣言としています。複数の性質をまとめた `string-conversion` などは「その他」に含めました。

| 使用した宣言 | `-a` の増分 | `-A` の増分 |
| --- | ---: | ---: |
| 型や値に関するものだけ | 0 | 94 |
| 型や値に関するものとその他の両方 | 292 | 803 |
| その他だけ | 533 | 689 |

`-A` の 94 組はすべて `&.` に関する修正です。803 組のうち 276 組は、返り値の厳密なクラスと、メソッドが作用を起こさず自身を返すことの両方を使いました。**RBS を適用して通った件数はこの表からは分かりません。** 署名の有無や適用先は未調査で、通常のクラス型はサブクラスを許します。実行時の前提が成立するかも別の問題です。

### 160 宣言の再現手順

[公式 spec の抽出](../tool/cop_audit/README.md#公式-spec-の抽出)と [project_index の抽出](../tool/cop_audit/README.md#string-conversion)で 4 ファイルを用意します。`out` はそのディレクトリの絶対パスです。Queneau のルートから次を実行します。

```sh
root=$PWD
tool="$root/tool/cop_audit"
(
  set -eu
  : "${out:?}"
  (cd tool/flow_check && lake build flow-check)
  run=$(mktemp -d "$out/entries.XXXXXXXX")
  cd "$run"
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n' > .rubocop.yml
  laws="$(paste -sd, "$tool/spec-assumptions.txt"),pure:baz,non-false:baz,non-nil:one/0/block"
  laws="$laws,pure:[]/1,truthy:[]/1,array-index,pure:arr,literal-interpolation,unobserved-forward-jumps"
  for group in result navigation branch; do
    laws="$laws,$(paste -sd, "$tool/$group-assumptions.txt")"
  done
  laws="$laws,pure:b,pure:a,pure:x,pure:@b,pure:updated_during,pure:test,pure:do_something,pure:b/1"
  laws="$laws,$(paste -sd, "$tool/boolean-assumptions.txt"),closed-captures"
  for name in a bar local:bar '$gvar' const:CONST @@cvar @ivar @errors foo const:FOO::BAR const:::BAR array default; do
    laws="$laws,stable-read:$name"
  done
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tool/entry_report.rb" "$laws" example.rb \
    "$out/parser_prism.jsonl" "$out/parser_whitequark.jsonl" \
    "$out/index-parser_prism.jsonl" "$out/index-parser_whitequark.jsonl" > report.json
  echo "$run/report.json"
  jq '.summary' report.json
)
```

表示されたパスを `report` に指定します。同じ修正が両モードにある場合はそれぞれ 1 組と数えます。

```sh
jq '
  def category:
    (.dependencies | map(split(":")[0]) | unique) as $used |
    ($used - ["returns","boolean","truthy","non-nil","non-false"]) as $rest |
    if $rest == [] then "type_only"
    elif $rest == $used then "other_only"
    else "both" end;
  ["safe_mode","all_mode"][] as $mode |
  {mode: $mode, counts: ([.changes[] | select(.modes | index($mode)) | category] |
    reduce .[] as $k ({type_only: 0, both: 0, other_only: 0}; .[$k] += 1))}
' "$report"
```

## 測定条件

MRI 4.1.0preview2（`30054fe83a`）、Prism 2.1.0、Lean 4.24.0、RuboCop 1.93.0、rubocop-rails 2.38.0、rubocop-rspec 3.11.0 を使用しました。`--lean --sources=iseq,flow,guards` で比較しました。本体は 2 種類のパーサーと `project_index` の記録を合わせた 12,228 入力です。拡張では本体の 63 宣言に [Active Support 8.1.4.1 で照合した別名の 33 宣言](../tool/cop_audit/README.md#公開メソッドの定義を照合する)を加えました。

`foo` の返り値の型やメソッドの作用などは、ルールをどこまで使えるかを調べるための仮定です。検査器が Ruby の実行環境から確認した事実ではありません。実行時の型や副作用について [標準ライブラリで仮定が成り立たなかった例](stdlib-observations.ja.md) もあります。
