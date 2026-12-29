# 配布時の Unsafe 349 件で、どの前提を使ったか

[工程 15 の検証](delivery-results.ja.md) · [前提を外した結果と両版の値の出所](named-evidence.ja.md) · [前提が成立しない入力](stdlib-observations.ja.md) · [宣言を減らして検証した結果](number-validation.ja.md)

**追加の前提なしで 119 件が通った。保留した 230 件のうち、計測用の宣言を増やすと 153 件が条件付きで通った。** このうち 85 件は、変数や呼び出しなどの名前を指定した段階で通った。例えば `number:i` は、異なる二つのブロックの引数に同じ条件を課す。[片方で条件が崩れる入力](stdlib-observations.ja.md#二つのブロックが同じ引数名を使う場合)がある。

## 同じ指摘で指定する宣言を変える

2026 年 12 月 29 日、[`c64c466`](https://github.com/hanachin/queneau/commit/c64c4668ae90827325c2bbed52cfbc3b0a4487b1)、MRI 4.1.0preview2（`30054fe83a`、Prism 2.1.0）、RuboCop 1.93.0、Lean 4.24.0。配布時の `lib/*.rb` 35 ファイルのうち、対象の 32 ファイルで得た 3,177 指摘から `correction_safe: false` の 349 件を選んだ。各指摘だけを適用し、ファイル全体を `--lean --sources=iseq,flow,guards` で比較した。型情報は使っていない。

| `--assume` に渡した宣言 | 採用 | 直前の設定から増えた指摘 | 保留 |
| --- | ---: | ---: | ---: |
| なし | 119 | — | 230 |
| 名前を指定せず、割り込み確認などを省かない 7 個 | 172 | 53 | 177 |
| 名前を指定する宣言も加えた 60 個 | 257 | 85 | 92 |
| [計測用の全 66 個](../tool/cop_audit/stdlib-assumptions.txt) | 272 | 15 | 77 |

全行で同じ 349 組を比較した。3 回の測定で宣言なしの判定と説明が工程 15 に一致した。宣言を増やして失った採用は 0 件。各段階で採用した組の証明は、66 個を指定したときのものと一致した。これはこの順に宣言を与えた結果で、必要な宣言の最小数は求めていない。

- **53 件**のうち 36 件は例外生成、5 件は範囲の切り出し、4 件はプログラム名、各 3 件はハッシュのメソッドと文字列連結、2 件は数値比較。7 個の指定にも [`raise` の振る舞いなどの仮定](assumption-laws.ja.md)がある。
- **85 件**では、`proof.assume` に残った名前付きの宣言が 1 個のものが **83 件**。残り 2 件は `optparse.rb` で `utf8:ljust` と `utf8:r` を併用した。下表に対象を示す。
- **15 件**はすべて分岐時の割り込み確認の違いを観測しない `unobserved-branch-polls` を使った。うち 2 件は呼び出しの繰り返しに関する前提も使った。[割り込み時の違い](branch-polls.ja.md)があるため、この設定の採用数は観測を保ったまま証明できる件数とは区別する。
- **77 件**は 66 個を使っても保留。多い順に `Style/MutableConstant` 12、`Style/AccessModifierDeclarations` 10、`Style/StringConcatenation` 9。個別の案だけでは[呼び出し回数が変わる 2 件](stdlib-observations.ja.md#分岐の末尾を共有する)も含む。

### 名前を使う段階で通った 85 件

| 修正 | 件数 | 説明に現れた宣言の例 |
| --- | ---: | --- |
| 例外の生成 | 28 | `exception:DecodeError` |
| 文字列の連結 | 18 | `string:arg`、`utf8:r` |
| 数値の判定 | 17 | `number:i`、`number:prefixlen` |
| 特殊変数の別名 | 12 | `global-alias:$!:$ERROR_INFO` |
| `&.` への置き換え | 7 | `non-false:lstat!` |
| 比較の左右の入れ替え | 3 | `integer-order:length` |

`open3.rb` 1365 行の `i` は `cmds.each_with_index` がブロックに渡す第 2 引数、`pp.rb` 648 行の `i` は `q.seplist` がブロックに渡す第 1 引数。両方で `i == 0` が `i.zero?` になる。`numeric-predicates` だけでは両方が保留になり、`number:i` を加えると両方が通った。片方の引数について知っていることをもう一方に適用してよいとは限らない。

## `rubocop -a` 後と比べるとき

[`-a` 後の 347 件](delivery-results.ja.md#以前の測定と同じ入力での再検査)では宣言なしで 117 件、66 個で 272 件が個別に通った。配布時も合計は 272 件だが、内訳は異なる。条件付きで増えたのは配布時の 153 件に対して `-a` 後は 155 件。どちらも指摘を一つずつ試した数で、`-a` 後に収束させた 274 件とは集計方法が異なる。

`ipaddr.rb` では `$1` と `$3` を使う連結が、`-a` 後には `::Regexp.last_match(1)` と `::Regexp.last_match(3)` を使う。後の版だけで `utf8:last_match` と `string-concatenation` による補間への修正が 2 件通った。[UTF-8 以外の入力で途中の文字列に差が出た](stdlib-observations.ja.md#ipaddr-が-ipv6-アドレスを解析するときの文字コード)。前処理で呼び出し方が変わると、同じ指定でも前提が適用される場所が変わる。

## 再現手順

リポジトリのルートで `mri` に MRI 4.1.0preview2 ソースの絶対パスを設定する。[配布時の入力を固定する手順](../tool/cop_audit/README.md#配布時の初期候補と収束を分けて測る)と同じハッシュを `extract` が照合する。

```sh
set -euo pipefail
bundle check
(cd tool/flow_check && lake build flow-check)
tool="$PWD/tool/cop_audit"
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
out=$(mktemp -d)
bundle exec ruby "$tool/pristine_pairs.rb" extract "$mri" "$checker" "$out/pairs.jsonl.gz"
gzip -dc "$out/pairs.jsonl.gz" | jq -c 'select(.safe == false)' > "$out/unsafe.jsonl"
cp "$tool/stdlib-assumptions.txt" "$out/unsafe"
grep -vE ':|^unobserved-' "$out/unsafe" > "$out/seven"
grep -vE '^unobserved-|^nil-result:' "$out/unsafe" > "$out/named"
for group in seven named unsafe
do
  bundle exec ruby "$tool/snapshot.rb" record mri-4.1.0-preview2@30054fe83a \
    "$checker" "$out/$group" "$out/unsafe.jsonl" > "$out/$group.record"
done
```

`unsafe.jsonl` の SHA-256 は `7da45332d50f07ad57806f5aa19e9c1dbfb7a2d0e0086e87725863e493a6115a`。各 `record` には宣言なしの `plain` と指定した宣言での `declared` がある。順に 128.4 秒、135.5 秒、151.9 秒。一部の実行時間が重なっている。

```sh
jq -s '
  map(select(.id)) | group_by(.id) |
  if length == 349 and all(.[];
    length == 3 and (unique_by(.path,.before,.after,.plain) | length) == 1)
  then map([.[0].plain.status, .[].declared.status])
    | group_by(.) | map([.[0],length])
  else error("different inputs or baseline") end' \
  "$out/seven.record" "$out/named.record" "$out/unsafe.record"
```

各行は宣言なし、7 個、60 個、66 個の順の判定と、その組み合わせに該当する件数。`matched` は指定した条件での採用、`held` は保留を示す。
