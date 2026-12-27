# 短絡評価で通らない経路を除く

`item.to_s || fallback` が `item.to_s` に変わる場合、`to_s` が文字列を返せば `fallback` は呼ばれません。一方、MRI は `fallback` を飛ばすときに割り込みを確認します。修正するとその機会が一つ減ります。

```sh
queneau --diff --assume=truthy:to_s,unobserved-branch-polls
```

- `truthy:to_s` は、この形で呼んだ `to_s` が正常に戻ったとき、値が `nil` でも `false` でもないという前提です。`non-nil:to_s` だけでは `false` が残ります。`string-conversion` でもこの条件を満たせます。
- `unobserved-branch-polls` は、検査で特定した分岐の割り込み確認が例外を起こさず、状態も変えず、回数自体も観測されないという前提です。

片方だけでは保留します。どちらも既定では使いません。指定した名前のメソッドを上書きしている場合は、戻り値が前提から外れることがあります。`false` を返す例では修正前だけが `fallback` を呼びました。

## どの分岐を比較から外すのか

```ruby
head? || item.to_s || fallback
head? || item.to_s
```

`head?` の値による分岐は両方に残ります。`item.to_s` まで来たとき、呼び出しと副作用は両方とも一度分です。呼び出しが例外で終われば同じハンドラに進みます。正常に戻った場合は、値を残す式なら `dup` の後の `branchif`、値を捨てる文なら直接の `branchif` で飛びます。このジャンプでの確認だけを比較から外します。

[分岐の検査](../tool/flow_check/BranchPlans.lean)は、前後で対応する命令、到達先、例外処理表、引数を省略したときの入口を確認します。別の経路やハンドラの再開先が、飛ばした区間の内側に入ると保留します。`fallback` に含まれる任意の命令を書き換えてよいという規則はありません。[変更区間内の証明](../tool/flow_check/BranchReturn.lean)で、そこを実行せず対応する次の命令に移ることが必要です。

[`Elision.Matched.onlyPoll`](../tool/flow_check/BranchSimulation.lean) は、指定した位置で記録から外れ得るものが割り込み確認だけであることを示します。実際に届いた割り込みや、別の位置の確認は残ります。[`Elision.file`](../tool/flow_check/BranchEntry.lean) は、前後それぞれの入口から到達する位置にこの条件を置き、モデル内で観測する実行が一致することを示します。同じファイルに[前方ジャンプ](forward-jumps.ja.md)もある場合は、追加のジャンプについて別の前提が必要です。宣言した戻り値や割り込みの条件が実行環境で成り立つかは証明に含まれません。

## 割り込みの位置が変わる例

[計測用のコード](../tool/flow_check/mri/branch_polls.rb)から、例外処理の一部を抜き出しました。

```ruby
def probe(item = self)
  before? || fallback
  value = item.to_s || fallback
  after? || fallback
  value
rescue Interrupt
  :interrupt
ensure
  record(:ensure)
end
```

`before?` と `after?` は呼び出しを記録して `true` を返します。`to_s` は呼ばれた回数を記録し、ここでは文字列を返します。前後とも **2 回目** の分岐で `Interrupt` を発生させました。

| 版 | 割り込みが届いた場所 | 記録した順序 | 戻り値 |
| --- | --- | --- | --- |
| 修正前 | `item.to_s` の直後 | `before, 1, ensure` | `:interrupt` |
| 修正後 | `after?` の直後 | `before, 1, after, ensure` | `:interrupt` |

修正後にだけ `after?` が実行されました。両方に残る `after?` の直後で割り込ませると、修正前は 3 回目、修正後は 2 回目になり、記録も一致しました。

MRI 4.1.0preview2 で **2,160 回**（5 種類の式、修正前後、引数の省略と明示、9 入力、注入なしと 1〜5 回目、命令の特殊化の有無）実行しました。`to_s` が例外や割り込みを起こす例、`retry`、一つのメソッドに 2 区間ある例も含みます。前提が成立する入力について、残る確認地点を順に対応させ、戻り値、副作用、例外処理を照合しました。5 ファイルを実際に `--commit=all` で直して `--verify=all` に通し、どちらの前提を外しても検証が失敗することも確認しました。

## RuboCop 1.93.0 の spec での測定

[本体の修正案](spec-entries.ja.md)のうち `Lint/UselessOr` には `-A` で 70 組、`-a` で 0 組ありました。14 種類のメソッドが各 5 組です。

| 追加した前提 | `-A` で採用 |
| --- | ---: |
| 14 種類の `truthy` のみ | 0 / 70 |
| `string-conversion` と `unobserved-branch-polls` | 5 / 70 |
| [14 種類の `truthy` と `unobserved-branch-polls`](../tool/cop_audit/branch-assumptions.txt) | 70 / 70 |

これらは候補の種類を調べるために仮定を置いた測定です。標準ライブラリの 347 件とは母集団が異なります。

[spec の抽出](spec-entries.ja.md)で作ったディレクトリを `out`、[計測用にビルドした MRI](forward-jumps.ja.md) のディレクトリを `MRI` とした再現用のコマンドです。

```bash
ruby tool/flow_check/mri/branch_polls.rb "$MRI/miniruby"
root=$PWD
out=$(cd "$out" && pwd)
tools="$root/tool/cop_audit"
(cd tool/flow_check && lake build flow-check)
mkdir -p "$out/branch"
(
  cd "$out/branch" || exit 1
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n' > .rubocop.yml
  rows=("$out"/{parser,index-parser}_{prism,whitequark}.jsonl)
  jq -c 'select(.cop == "Lint/UselessOr")' "${rows[@]}" > or.jsonl
  branch=$(paste -sd, "$tools/branch-assumptions.txt")
  for flags in "${branch%,*}" string-conversion,unobserved-branch-polls "$branch"; do
    BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
      "$flags" example.rb or.jsonl | jq .summary
  done
  base="$(paste -sd, "$tools/spec-assumptions.txt"),pure:baz,non-false:baz,non-nil:one/0/block"
  base="$base,pure:[]/1,truthy:[]/1,array-index,pure:arr,literal-interpolation,unobserved-forward-jumps"
  base="$base,$(paste -sd, "$tools/result-assumptions.txt"),$(paste -sd, "$tools/navigation-assumptions.txt")"
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
    "$base,$branch" example.rb "${rows[@]}" | jq .summary
)
```
