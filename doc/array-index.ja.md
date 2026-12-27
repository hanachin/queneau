# 配列の添字を負数に置き換える条件

[分岐の検査](guard-flow.ja.md)に続き、RuboCop 1.93.0 の `Style/NegativeArrayIndex` の公式 spec から取り出した Unsafe の修正 153 組を調べました。MRI 4.1.0preview2（`30054fe83a`）、Lean 4.24.0 での 2026 年 12 月 26 日の記録です。

**添字の計算がどの配列長でも一致したのは 36 組でした。** その中には、呼び出し回数の変化がほかの処理に影響する例もありました。[後日の検査器での採否](#array-index-を指定した場合)も同じ入力で調べました。

| 対象 | 常に同じ位置 | 異なる長さの例あり | 開始位置が整数リテラル以外 |
| --- | ---: | ---: | ---: |
| 要素を 1 個読む | 3 | 66 | 0 |
| 範囲で切り出す | 33 | 42 | 9 |
| 合計 | 36 | 108 | 9 |

## 配列が短いときの違い

```ruby
a = [42]
a[a.length - 2]     # 42
a[-2]               # nil
a[0..(a.length - 2)]  # [42]
a[0..-2]              # []
a[0...(a.length - 2)] # []
a[0...-2]             # []
```

配列長を `n`、引く正の整数を `k` とします。MRI は[負の添字に配列長を 1 回足します](https://github.com/ruby/ruby/blob/30054fe83a/internal/array.h#L57-L71)。そのため `n - k` が負なら、修正前の添字は `2n - k` に補正されます。

[Lean の定理](../tool/flow_check/ArrayIndex.lean)では、同じ長さの通常の配列に対して、整数の変換や範囲の構築が正常に完了する場合を扱いました。

- **単一の添字**では、`a[n - k]` と `a[-k]` が指す位置（範囲外を含む）が違う必要十分条件は `n < k ≤ 2n` です。`k = 1` なら常に一致し、`k ≥ 2` なら `n = k - 1` が反例になります。
- **範囲**では、[開始位置の補正と長さの計算](https://github.com/ruby/ruby/blob/30054fe83a/range.c#L1914-L1946)も影響します。補正後の開始位置を `b` とすると、`n < k` かつ `0 ≤ b ≤ n` のときに限り、`..` は `b < 2n - k + 1`、`...` は `b < 2n - k` で差が出ます。特に `k = 2` の `...` では、どの開始位置でも一致します。

数えたのは位置と長さの差です。同じ値が複数の位置に入っていれば、読み出した値だけでは差が見えない場合があります。

## 位置が同じでも変わるもの

次の例に `rubocop -A --only Style/NegativeArrayIndex` を適用し、修正前後をそれぞれ別のプロセスで実行しました。

```ruby
a = [1, 2, 3, 4]
srand(12)
p [a.shuffle[1..(a.shuffle.length - 2)], rand(10_000)]
```

| 配列を切り出す式 | この環境での出力 |
| --- | --- |
| `a.shuffle[1..(a.shuffle.length - 2)]` | `[[2, 3], 278]` |
| `a.shuffle[1..-2]` | `[[2, 3], 7409]` |

内側の `shuffle` がなくなると乱数の消費量が変わります。配列の長さと切り出し位置だけを確かめても、削除される処理の影響は分かりません。実際の採用には、レシーバー、演算の呼び出し先、評価中の配列長、削除される呼び出しの副作用と例外についても根拠が必要です。

要素を 1 個読む 3 組については、[副作用と例外にどんな前提が必要か](effects.ja.md)を、実際のバイナリから Lean で検証しました。

## `array-index` を指定した場合

```sh
queneau --diff --assume=array-index
```

`a` がローカル変数なら、この指定で `a[a.length - 1]` → `a[-1]` や `a[0...a.size - 2]` → `a[0...-2]` を検査できます。`a[0..a.size - 2]` → `a[0..-2]` は長さ 1 で差が出るため保留します。この前提には「配列は十分に長い」という条件を含めていません。

通常の配列に対する整数の添字、または整数リテラルを始点とする範囲を扱います。引数とブロックのない `length`、`size`、`count` は同じ時点の要素数を返し、整数の引き算と範囲の生成は正常に終わると仮定します。省略される処理の副作用、例外や内部の割り込み確認は観測できないことも前提です。

* `[]` は、同じ配列の同じ位置、または同じ開始位置と長さを観測します。`nil` と空配列は区別します。実行時に作る Range と凍結されたリテラルは別の値のまま扱います。たとえば `range.frozen?` を見る独自の `[]` や、キーで引く Hash は前提に合いません。
* `items` がメソッドなら `--assume=array-index,pure:items` のように指定します。省略する呼び出しは、繰り返しても同じ値を返し、状態を変えないという前提です。引数内の呼び出しやインスタンス変数なども、個々の宣言が必要です。`a.shuffle` の例のように、この前提を実際に満たすかはバイナリから判断できません。
* 名前やブロックの有無、引数、開始位置、終端を含むかどうかを [ISeq の命令と実際のリテラル](../tool/flow_check/SiteOffsets.lean)で照合します。関係のない式の変更や、異なるレシーバーで長さを測る案はこの規則を通りません。ファイル内で `using` の呼び出しを検出した場合も保留します。

### 1 回の計算で全配列長を調べる

[Lean の `ArrayIndex.witness`](../tool/flow_check/ArrayIndex.lean) は、正の整数 `k` について、**長さ `k - 1` で同じ位置を選ぶことが、全配列長で同じ位置を選ぶ必要十分条件**だと示します。要素、`..`、`...` のすべてに適用でき、負の開始位置も含みます。配列の中身を列挙する必要はありません。

[受け手の評価](../tool/flow_check/BodyReadFrame.lean)では、呼び出しやその引数が自分の入力だけを読み、スタックの下に残った値を見ないことから、何段分の値を保存していても読み出しを再現できると示しました。[実行モデル](../tool/flow_check/BodyReadVM.lean)にこの性質を満たす実装があります。最初の評価で例外が起きれば、その状態と例外を両側に残します。

[添字の証明](../tool/flow_check/BodyOffsets.lean)は、成功した読み出し、長さの取得、引き算、必要なら Range の生成、`[]` の順で命令をつなぎます。最後の選択に伴う同じ作用や例外は許します。[メソッドへの入力](../tool/flow_check/BodyOffsetInputs.lean)については、対象が配列であることを要求する引数や、値の供給元の命令を列挙します。これらはユーザーが宣言した条件で、Lean が任意の Ruby の実装について証明した性質ではありません。

### RuboCop 1.93.0 での測定

2026 年 12 月 27 日、同じ公式 spec の入力に `-a` と `-A` を個別に実行し、実際に生成された案を比較しました。`Style/NegativeArrayIndex` はこの版では `pending` のため、測定時の設定を `NewCops: enable` にしました。`-a` での変更は 0 件です。

| `-A` の変更 153 組に対する前提 | 採用 | 追加で通る受け手 |
| --- | ---: | --- |
| 指定なし | 0 | |
| `array-index` | 3 | `self` |
| さらに `pure:arr` | 24 | 引数のないメソッド `arr` |
| さらに `pure:reverse,pure:rotate,pure:sort` | 33 | 各 3 組 |
| さらに `pure:shuffle` | 36 | 3 組 |

後ろの 2 行は、実際には成り立たない前提を含めて検査器の範囲を調べる実験です。通常の `reverse` や `rotate` が返す配列は呼び出しごとに別のオブジェクトです。`sort` は要素の比較を実行でき、`shuffle` は乱数を消費します。36 組すべてで、検査器が挙げた前提だけを指定して再現でき、その真部分集合では通りませんでした。

[計測用 MRI](../tool/flow_check/mri/array_offsets.rb)では、12 個の固定例、修正前後、10 種の入力、命令の特殊化の有無、分岐での割り込み注入の有無の組み合わせで 960 回実行しました。空配列、末尾の `nil` と `false`、例外と `ensure` も含みます。たとえば `items` の 2 回目だけが例外を投げると、`items[items.size - 1]` は `rescue` に進み、`items[-1]` は要素を返します。

[コミットと再検証](../test/lean_body_check.rb)では同じ 12 ファイルに対して対象 Cop を有効にし、`array-index,pure:@items,pure:items` を指定しました。9 ファイルの変更をまとめた `--commit=all` が `--verify=all` を通り、どれか一つの宣言を外すと検証が失敗しました。長さ 1 で差が出る 3 ファイルは変更されませんでした。

## 再現

[公式 spec の抽出](../tool/cop_audit/README.md#公式-spec-の抽出)で得た JSON Lines を使います。集計は修正後の式から引数を読み、`n < k` の全配列長と `k`、`k + 1` について、整数を順に入れた配列で定理の条件と MRI の返り値を照合します。入力された Ruby プログラムは実行しません。`n ≥ k` で差が出ないことは定理から導けます。

```sh
(cd tool/flow_check && lake env lean experiments/ArrayIndex.lean)
bundle exec ruby tool/flow_check/experiments/array_index.rb \
  "$out"/{parser,index-parser}_{prism,whitequark}.jsonl
```

`array-index` の表は [公式 spec の抽出](../tool/cop_audit/README.md#公式-spec-の抽出)と同じ `$out` を使い、リポジトリのルートから次のように測定できます。最後の 4 宣言は検証範囲の調査用です。

```sh
root=$PWD
out=$(cd "$out" && pwd)
mkdir -p "$out/array-index"
jq -c 'select(.cop == "Style/NegativeArrayIndex")' \
  "$out"/{parser,index-parser}_{prism,whitequark}.jsonl > "$out/array-index/rows.jsonl"
(cd tool/flow_check && lake build flow-check)
(
  cd "$out/array-index" || exit 1
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n' > .rubocop.yml
  laws=array-index,pure:arr,pure:reverse,pure:rotate,pure:sort,pure:shuffle
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$root/tool/cop_audit/entry_report.rb" \
    "$laws" example.rb rows.jsonl > report.json
  jq '.summary, ([.changes[].dependencies] | group_by(.) | map([.[0], length]))' report.json
)
```
