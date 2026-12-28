# 値の性質を使って分岐を比較する

```sh
queneau --lean --sources=iseq,flow,guards --diff
queneau --lean --sources=iseq,flow,guards --verify
```

`guards` を加えると、命令列も実行経路も一致しなかった修正について、分岐を省いたり条件を変更したりしても呼び出しと結果が一致するかを検査します。[ローカル変数への代入と末尾の return](frame-moves.ja.md)も別の規則で検査できます。Cop 名は検査に使いません。`--lean` の既定は `iseq,flow` です。

## 何を根拠に採用できるか

```ruby
def f
  x = []
  x.size if x  # Style/SafeNavigation は x&.size を提案する
end
```

修正前は `x` が偽なら呼び出しを飛ばします。修正後は `nil` のときだけ飛ばします。ここでは空の配列も真なので、どちらも同じ配列に対して `size` を 1 回呼びます。`size` の実装についての仮定は不要です。この例は MRI 4.1 と RuboCop 1.93.0 で修正案の生成から標準出力まで確認しました。

| 修正前 | 修正後 | 根拠 |
| --- | --- | --- |
| `x&.foo if x` | `x.foo if x` | 条件の評価後、同じローカル変数を読み出すまでに値が変わらない |
| `x = false; x&.foo` | `x = false; x.foo` | `false` は `nil` ではないので両方とも呼ぶ |
| `(x = false)&.foo` | `(x = false).foo` | 代入に使わずスタックに残したコピーも `false` |
| `x = nil; x && x.foo` | `x = nil; x&.foo` | `nil` は `false` ではなく、両方とも呼ばない |
| `x = []; x.foo if x` | `x = []; x&.foo` | 真であることと、読み直した値が同じことの両方が分かる |
| `if (y = x); x&.foo; end` | `if (y = x); x.foo; end` | 条件に使ったコピーと `x` の値が等しい |

`x = false; x && x.foo` を `x = false; x&.foo` にすると、修正後だけ `foo` が呼ばれます。`x = lookup; x && x.foo` のようにメソッドの戻り値が分からない場合も保留します。

## コピーした値に対する分岐

`y = x` の後で `y` が真なら、同じ値を保持している `x` も真です。代入先を別の値で上書きすると、その変数との関係は切れます。別の変数同士の関係は残ります。例えば `y = x; z = y; y = nil` の後でも `x` と `z` は同じ値です。未知のメソッドを呼んだり、割り込み処理から戻ったりすると、捕捉された変数が変わり得るので関係を破棄します。

`--explain` の `path` には読み書きしたスロットと通った分岐が出ます。`taken-only` と `fall-through-only` は、その地点に届く値から次の行き先が一つに決まったことを示します。分岐先に飛ぶ場合は、割り込み確認も比較します。[番号 434 の命令位置と、割り込みで差が出る対照例](proof-coverage.ja.md#工程-7-代入と分岐)

## 合流点に届く値

`y = x ? a : b; y&.name if y` では、どちらから来ても `if y` を通過してから `name` を呼びます。`a` や `b` の型を知らなくても、その時点では `y` が真なので `&.` を外せます。

```ruby
def test(x)
  y = x ? false : 1
  work if y&.respond_to?(:work)
end
```

この例では `if y` に相当する再検査がありません。MRI は `false` を積んだ後、`y` に代入する前に `jump` で割り込みを確認します。通常の `guards` は、割り込み処理がスタックの値を置き換える場合も考えるため、保留します。

```sh
queneau --lean --sources=iseq,flow,guards --assume=preserved-stack --diff
```

`preserved-stack` は、割り込みを処理して正常に復帰したときに、演算用スタックに残していた値が同じだと仮定します。`false` も `1` も `nil` ではないため、両経路で `respond_to?` を呼び出せます。割り込み確認の順序は変えません。割り込みで例外が起きれば両方で同じところまで進みます。片方を `nil` にすると保留に戻ります。

この仮定では外部状態やローカル変数を保護しません。たとえば `if x; y = false; else; y = 1; end` では `y` に代入した後で `jump` があり、`y` を読み直したときには値が変わっている可能性があります。未知のメソッドを呼んだ場合も、それ以前の情報は使いません。[検査した命令位置と実行結果](evidence-progress.ja.md#工程-2-命令から値の性質を導く)

## どこまで証明しているか

1. [バイナリの読み取りと正規化](lean-flow.md)は既存の検査と共通です。変更された各 ISeq について、まず同じ命令をたどれるかを検査します。
2. [Facts.lean](../tool/flow_check/Facts.lean) が、スタック上の値が `nil` でないか、`false` でないか、どのローカル変数と同じかを追跡します。両方を除外できる値は真です。代入時は対象の変数を更新し、古い値との対応を破棄します。スタックに残る値の性質は保持します。通常はメソッド呼び出しや割り込みの後はそれ以前の情報を使いません。
3. [GuardFlow.lean](../tool/flow_check/GuardFlow.lean) が両側の命令を入口から照合します。`dup; branchnil` は先頭が `nil` でなければ通過します。`branchunless` と `branchnil` は `false` が除外できれば同じ辺を選びます。`pop` または真と分かっている値の `branchunless` に続く再読み込みは、同じ値を復元できる場合だけ省略できます。同じ変数の再検査で必ず分岐せずに進む場合は読み出しとテストをまとめて省略できます。[実行されない呼び出しの例と証明](effects.ja.md)もあります。位置や変数番号を固定せず、これらの規則を両方向に組み合わせます。
4. [GuardIBF.lean](../tool/flow_check/GuardIBF.lean) の `Flow.GuardIBF.binary` は、2 個の IBF に対する成功から、リテラル表とレコード数の一致、および各 ISeq の一致条件を導きます。追加検査で変わってよいフレーム情報は `stack_max` の 1 段差だけです。`dup` による一時的なスタック使用量の差を許すためです。

追加検査では、対応する地点で両側のスタック、ローカル変数、外部状態が同じことを使います。観測からはイベントのない一部のスタック操作、読み出し、分岐の命令名を除きます。**メソッド呼び出しとその入力、割り込み検査、戻り値、例外、終了状態は残ります。** 同一の状態と命令に対して同じ処理を行う任意の実行環境を対象にしています。

証明には次の前提と制限があります。

- MRI の文字列、配列、ハッシュ、範囲を作る列挙済みの命令は、正常に完了すると真の値を積むと仮定します。C 実装の証明は含みません。`newhash` は Ruby と Lean の両方で直進する命令として扱います。
- 行トレースからの値の変更、スタック容量の限界、現在の命令位置を観測する動作はモデルの外です。[`TracePoint` から代入すると結果が変わる例](guard-laws.ja.md)があります。`--compare=trace-events` や `--compare=node-ids` を使うと `iseq` だけが対象になります。
- 対応する辺を経路ごとに独立に検査します。合流した先も各経路の条件で検査するため、片方の経路だけで成立した事実を他方へ流用しません。変更された本体に例外処理表や省略可能な位置引数がある場合は追加検査を行いません。
- 追加の探索は 1 本体につき深さ 256、訪問数 4,096 が上限です。未解決のループや上限到達は保留です。比較の打ち切りで一致した扱いにはしません。追加検査が成功した場合、実行モデルのステップ上限が 512 を超える任意の設定で観測結果が一致します。通常の `flow` が照合できるループにはこの上限を適用しません。

## 追加で確認できた件数

2026 年 12 月 26 日、MRI 4.1.0preview2（`30054fe83a`、Prism）、Lean 4.24.0 で測定しました。`iseq,flow,guards` の順で最初に一致した組を数えました。`--lean --sources=guards` 単独でも完全一致と通常の `flow` を含み、採用された組は同じでした。

| 入力 | 比較数 | `iseq` | `flow` で追加 | `guards` で追加 |
| --- | ---: | ---: | ---: | ---: |
| RuboCop 1.93.0 公式 spec、Safe | 8,961 | 4,218 | 65 | 0 |
| 同、Unsafe | 3,696 | 171 | 2 | 3 |
| rubocop-rspec 3.11.0 公式 spec、Unsafe | 107 | 0 | 0 | 0 |
| rubocop-rails 2.38.0 公式 spec、Unsafe | 991 | 0 | 0 | 0 |
| [標準ライブラリで保留していた指摘](validation.md) | 229 | 0 | 0 | 0 |
| MRI の `lib` 以下で `&.` に関係する 4 Cop を調査 | 65 | 0 | 0 | 0 |

追加の 3 組は [初期実験](guard-laws.ja.md)で見つかった `Lint/RedundantSafeNavigation` の文字列、ハッシュ、ブロック引数です。以前の実験で別途前提が必要だった `fileutils.rb` の 7 件は、`lstat!` が `false` を返さないことを確認できず保留されました。標準ライブラリでの既定の採用数は 347 件中 118 件のままです。

最後の行は MRI の配布物から別に採った標本で、前の行と重複があります。`lib` 以下の 636 ファイルのうち文字コードの条件で 6 ファイルを除き、630 ファイルで調べました。25 ファイルに `Style/SafeNavigation` が 60 件、`Lint/RedundantSafeNavigation` が 3 件、`Lint/SafeNavigationConsistency` が 2 件あり、`Lint/SafeNavigationChain` は 0 件でした。1 指摘ずつファイル全体を比較しました。

## 再現

[公式 spec](../tool/cop_audit/README.md#公式-spec-の抽出)と[標準ライブラリの保留分](../tool/cop_audit/README.md#実コードで保留された指摘の抽出)の抽出結果を `out` に置いた場合です。`additional_pairs` は重複を除いた後の入力順で 1 から始まります。

```sh
(cd tool/flow_check && lake build flow-check && lake env lean Axioms.lean)
bundle exec ruby test/lean_flow_check.rb
audit=tool/flow_check/compare.rb
JOBS=2 bundle exec ruby "$audit" --guards "$out"/{parser,index-parser}_{prism,whitequark}.jsonl
JOBS=2 bundle exec ruby "$audit" --guards "$out"/rspec-{prism,whitequark}.jsonl
JOBS=2 bundle exec ruby "$audit" --guards "$out"/rails-{prism,whitequark}.jsonl
JOBS=2 bundle exec ruby "$audit" --guards "$out/real.jsonl"
```

最後の行の追加調査では `mri` に MRI のソースディレクトリを指定します。

```sh
root=$PWD
sample=$(mktemp -d)
cp -R "$mri/lib" "$sample/lib"
cat > "$sample/.rubocop.yml" <<'YAML'
AllCops:
  TargetRubyVersion: 4.1
  NewCops: disable
Lint/RedundantSafeNavigation:
  InferNonNilReceiver: true
YAML
(
  cd "$sample" || exit 1
  export BUNDLE_GEMFILE="$root/Gemfile"
  bundle exec ruby "$root/tool/flow_check/experiments/navigation.rb" lib > navigation.jsonl
)
JOBS=2 bundle exec ruby "$audit" --guards "$sample/navigation.jsonl"
```

[次の調査では配列の添字と範囲指定を比較しました。](array-index.ja.md)
