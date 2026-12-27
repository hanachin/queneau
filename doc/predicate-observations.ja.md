# 真偽を調べた結果はどこで使われるか

`!!x` と `!x.nil?` は、`x` が `false` のときに違う値を返します。

| `x` | `!!x` | `!x.nil?` |
| --- | --- | --- |
| `nil` | `false` | `false` |
| `false` | `false` | `true` |
| `0` など、真として扱われる値 | `true` | `true` |

戻り値や引数ならこの違いが伝わります。次の二つのメソッドでは、最初の式の結果をどちらも捨てます。

```ruby
def before
  !!work
  done
end

def after
  !work.nil?
  done
end
```

`work` が副作用を起こしても、その呼び出しは同じ場所に 1 回ずつ残っています。例外を送出すると、どちらも後続の判定や `done` には進みません。`work` が正常に戻った場合、`!` と `nil?` 自体に観測できる作用がなく通常の真偽値を返せば、`done` に入るときの状態が一致します。

## 指定する前提

```sh
queneau --assume=nil-comparison,boolean-negation --diff
```

- `nil-comparison` は `nil?`、`== nil`、`=== nil` がレシーバーが `nil` のときだけ `true` を返し、`!= nil` がその逆を返すと仮定します。
- `boolean-negation` は `!` が `nil` と `false` に対して `true`、それ以外に対して `false` を返すと仮定します。

どちらも置き換える判定が正常に戻り、副作用を起こさないという前提を含みます。二項演算の右辺は `nil` に限定しています。`x == nil` → `x.nil?` には前者だけ、`x != nil` → `!x.nil?` には両方が必要です。Ruby でメソッドを再定義した場合に前提が崩れる[実行例](safe-autocorrection.ja.md#真偽と-nil-を調べるメソッドを再定義した場合)があります。メソッドの呼び出し回数を数える `TracePoint` なども、この仮定の範囲外です。

## 同じ呼び出しの結果を使う場合

```sh
queneau --assume=nil-comparison,boolean-negation,non-false:work --diff
```

次の表では `nil-comparison` と `boolean-negation` を指定しています。

| 書き換え | 戻り値の前提なし | `non-false:work` | `non-nil:work` | `truthy:work` |
| --- | --- | --- | --- | --- |
| `!!work` → `!work.nil?` を返す | 保留 | 採用 | 保留 | 採用 |
| `if !!work` → `if work` | 保留 | 保留 | 採用 | 採用 |
| `!!work` → `work` を返す | 保留 | 保留 | 保留 | 保留 |

1 行目では `false` が、2 行目では割り込み確認時の `nil` が問題になります。2 行目の分岐は条件が偽のときに割り込みを確認する命令列での結果です。3 行目は `work` が `0` を返すと `true` と `0` の違いが外に出ます。

判定に入る直前の、ブロックも引数もない同じ呼び出しを両側で確認します。正常に戻ったときにだけ前提を使います。呼び出しを通らずに判定に到達できる `!!(x || work)` や `work(n)` は対象外です。メソッド名で指定した前提にはレシーバーの制限がありません。

リテラルを積む命令ならその値を使います。`!!42` → `!42.nil?` は戻り値の前提を加えずに採用でき、`!!false` → `!false.nil?` は保留します。

## 分岐先が同じでも保留する例

MRI は条件分岐の片方の経路で割り込みを確認します。確認時には条件の値がまだスタックに残っています。[計測用の MRI](../tool/flow_check/mri/live.inc) で `RUBY_VM_CHECK_INTS` の位置の値を記録しました。

| 変更前 → 変更後 | 入力 | 変更前の確認 | 変更後の確認 | 判定 |
| --- | --- | --- | --- | --- |
| `if x != nil` → `if !x.nil?` | `nil` | `false` | `false` | 採用 |
| `if !!x` → `if x` | `nil` | `false` | `nil` | 保留 |
| `if !x` → `unless x` | `false` | なし | `false` | 保留 |

2 行目は確認時の値だけが違います。この実験の範囲で Ruby の戻り値は同じです。3 行目で確認時に割り込みを発生させると、変更前は条件が真のときの処理に進み、変更後は `rescue Interrupt` に入ります。`ensure` は両方で実行されます。

[実験](../tool/flow_check/mri/predicates.rb)の 1 組目には、結果を捨てる `!!x` → `!x.nil?` も含めました。上の 3 組と `source.call` が戻り値の前提を満たす場合と破る場合を調べる 2 組で、変更前後それぞれに対して`nil`、`false`、`true`、`0`、文字列、レシーバーを得る途中の例外の 6 通りを使いました。割り込みを入れる場合と入れない場合の合計 120 回です。`non-false:call` を破って `false` が返ると、`if !!source.call` では偽の側、`if !source.call.nil?` では真の側に進みます。[同じソースを使うテスト](../test/lean_body_check.rb)で、`--lean` と二つの前提を指定したときの判定も照合しました。

## Lean での検査

[`Site.Predicate.checked`](../tool/flow_check/SitePredicates.lean) は、連続した判定をまとめて比較します。判定が連なる長さや Cop ごとに規則を用意する必要はありません。結果が外に渡るときは値、捨てるときは結果を除いた状態、分岐では確認の有無とその時点で見える値を比べます。入力がリテラルならその値、ほかは `nil`、`false`、`0` のうち戻り値の前提を満たす代表値を検査します。検査の成功から、前提を満たすモデルの全値についての一致が導けることを証明しています。入力がそのまま残る場合は代表値 `0` を元の値に戻すので、真として扱われるオブジェクトと `true` の違いも残ります。

[`Pred.evaluated`](../tool/flow_check/BodyPredicate.lean) は個々の呼び出しの前提から判定列の実行結果を導きます。[`Pred.sound`](../tool/flow_check/BodyBranches.lean) で両側の実際の命令、分岐先、割り込みと例外処理を検査し、[ファイル全体の実行](whole-iseq.ja.md)につなぎます。前提を指定しても、上の表の 2 行目と 3 行目はこの経路で採用されません。

### 繰り返しと複数のメソッド

[`Stack.Standard.binary`](../tool/flow_check/BodyStandard.lean) では、`!`、`nil?`、`== nil`、`=== nil`、`!= nil` の 5 種類に通常の真偽値を返す[具体的な実装](../tool/flow_check/BodyProtocols.lean)を与えました。`boolean-negation` と `nil-comparison` の一方または両方だけで検査が通る場合、残りの実行環境と入口の状態を任意に取っても、対応する実行が一致します。ほかの呼び出しが別の ISeq に入り、再帰したり、例外を送出したりする場合も含みます。Ruby がこれらの演算にどのメソッドを選ぶかはこの証明の外です。

戻り値の宣言を加えた場合には [`Stack.Uniform.binary`](../tool/flow_check/BodyProtocols.lean) を使えます。ファイル内のすべての変更が対応する種類かを `covers` で確認し、実行環境が宣言どおりに振る舞うことを仮定します。判定、戻り値を使う分岐、文字列への変換、`$0` と `$PROGRAM_NAME` の読み出しに対応します。変更区間の内部で呼ぶ処理は共通の実行環境が扱います。別の ISeq を直接呼び出す操作は変更区間の外で扱えます。繰り返しの途中で宣言が成立しなくなる実行は対象外です。ほかの種類の修正が混じる場合は `Uniform.conditions` がその修正分の条件を残します。

[検査結果](../tool/flow_check/experiments/SiteInventory.lean)の `ordinary` と `uniform` に、該当する定理名を記録します。`on_each_visit[].uniform` は個々の変更がこの方法の対象かを示します。いずれも実際の Ruby メソッドの契約を確認したという意味ではありません。

## RuboCop の spec に対する測定

2026 年 12 月 27 日、MRI 4.1.0preview2、Prism 2.1.0、RuboCop 1.93.0、Lean 4.24.0 での記録です。[公式 spec から抽出した入力](../tool/cop_audit/README.md)を Cop と元のソースで重複除去し、12,228 件を対象にしました。各 Cop の `-a` と `-A` を同じ入力に個別に適用しました。表の分母は各モードで実際に変更があった組数です。`-A` の件数には `-a` の分も含みます。

| 比較経路 | RuboCop | 二つの前提なし | 両方あり | 増加 |
| --- | --- | ---: | ---: | ---: |
| 通常 | `-a` | 3,428 / 6,885 | 3,443 | 15 |
| 通常 | `-A` | 3,520 / 10,232 | 3,542 | 22 |
| `--lean --sources=iseq,flow,guards` | `-a` | 3,404 / 6,885 | 3,419 | 15 |
| `--lean --sources=iseq,flow,guards` | `-A` | 3,500 / 10,232 | 3,522 | 22 |

追加されたのは両経路とも、`Lint/Void` の 2 組、`Style/NilComparison` の 6 組、`Style/NonNilCheck` の 7 組、`-A` のみの `Style/DoubleNegation` の 7 組です。これまで採用した組はすべて同じ理由で採用されました。ここで数えているのは指定した条件での一致です。入力を実行して個々のメソッドの実装を確認する実験ではありません。

`Style/DoubleNegation` の保留 11 組に出てくる 7 個のメソッド名を調べ、追加で `non-false` を仮定しました。すると 11 組すべてが採用され、`-A` の合計は通常 3,553 組、`--lean` で 3,533 組になりました。`-a` の合計は上表と同じです。これらは spec の例に現れる仮の名前であり、実際に `false` を返さないという根拠はありません。前提による増加を調べるための別集計です。

### 再現手順

7 個の名前を使う追加実験では `--assume` の引数を `nil-comparison,boolean-negation,non-false:something,non-false:foo0,non-false:foo1,non-false:foo2,non-false:bar1,non-false:baz1,non-false:quux` に変更します。

[入力ファイルの用意](../tool/cop_audit/README.md)に続き、`out` を 4 個の JSONL を置いたディレクトリの絶対パスとして実行します。`--lean` を付けた測定は、スクリプトが `iseq,flow,guards` を指定します。

```sh
root=$PWD
export BUNDLE_GEMFILE="$root/Gemfile"
set -- "$out"/{parser,index-parser}_{prism,whitequark}.jsonl
(
  cd "$(mktemp -d)" || exit 1
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n' > .rubocop.yml
  for mode in ordinary lean; do
    flags=()
    if [ "$mode" = lean ]; then flags+=(--lean); fi
    bundle exec ruby "$root/tool/cop_audit/assumptions.rb" "${flags[@]}" \
      --assume=nil-comparison,boolean-negation --replay example.rb "$@" \
      > "$out/$mode.jsonl"
  done
)
for mode in ordinary lean; do
  jq -s '
    ["safe_mode","all_mode"][] as $m |
    map(select(.[$m].after)) |
    [$m, length,
     (map(select(.[$m].before|startswith("prism_")))|length),
     (map(select(.[$m].after|startswith("prism_")))|length),
     (map(select(.[$m].before!=.[$m].after))|group_by(.cop)|map([.[0].cop,length]))]
  ' "$out/$mode.jsonl"
done
```
