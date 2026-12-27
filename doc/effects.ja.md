# 消えた呼び出しの影響を調べる

呼び出しがソースから一つ消えても、実行回数が減るとは限りません。反対に、返り値が同じでも、副作用や例外が消えることがあります。Queneau の `guards` では、実行時の呼び出しの順序と入力を保てるかを検査します。

## 実行されない呼び出し

```ruby
def f(x)
  if x
    x ? foo : bar
  else
    bar
  end
end
```

内側の `x ? foo : bar` を `foo` にできます。ここに来るのは `x` が真のときだけで、変数を読み直すまでに値が変わる機会はありません。外側の `else` では今までどおり `bar` が呼ばれます。`bar` がファイルを書き換えても、例外を投げても、同じ入力に対して両側で同じ処理が起きます。

これは検査用に作った例です。`--lean --sources=iseq,flow,guards` で両方向の一致を確認しました。途中で `x = false` を実行した場合や、別のメソッドを呼んだ場合は保留します。メソッドの呼び出し後に、先ほどの `x` が真のままとは仮定していません。

RuboCop の公式 spec には、`if` と `else` それぞれの末尾にあった `do_x` を条件式の後に 1 個だけ置く例がありました。`Style/IdenticalConditionalBranches` の 2 組です。どちらの道をたどっても `do_x` は 1 回で、既存の `flow` でも一致しました。

## 返り値が変わらない副作用

[添字の計算が常に一致した例](array-index.ja.md)のうち 3 組は、`self[length - 1]`、`self[size - 1]`、`self[count - 1]` を `self[-1]` に直す修正です。次の例では、要素も長さも期待どおりの値を返します。

```ruby
class CountedArray < Array
  attr_reader :reads

  def length
    @reads = @reads.to_i + 1
    super
  end
end

a = CountedArray[42]
b = CountedArray[42]
p [a[a.length - 1], a.reads.to_i]  # [42, 1]
p [b[-1], b.reads.to_i]            # [42, 0]
```

`length` が例外を投げる実装なら、修正後だけ要素を取得できます。[乱数を消費する `shuffle` の例](array-index.ja.md)も含め、[MRI で実行する回帰テスト](../test/lean_effects_check.rb)にしました。

MRI 4.1 の [`vm_opt_length`](https://github.com/ruby/ruby/blob/30054fe83a/vm_insnhelper.c#L7528-L7552) が配列長を直接読む経路には、クラスと再定義の検査があります。条件を満たさないと [`opt_length` からメソッド呼び出しに戻ります](https://github.com/ruby/ruby/blob/30054fe83a/insns.def#L1660-L1695)。`opt_minus`、`opt_aref` も命令名だけから呼び出し先を特定できません。`count` の例は `opt_send_without_block` です。

## Lean で証明した範囲

**`guards` で採用できる場合**。バイナリの検査成功から、[`binary_effects`](../tool/flow_check/GuardIBF.lean) は変更された各本体について、[実行記録](../tool/flow_check/GuardFlow.lean)の次の部分が一致することを導きます。

- 呼び出し情報を持つ命令の順序、命令名、イベント、メソッド ID、フラグ、引数の個数、キーワード、入力スタック
- 割り込み確認の順序と入力スタック
- 終了の種類、返り値または例外と、ローカル変数や外部状態を含む終了時の状態

同じ初期状態と共通の実行環境から始め、実行の上限を 512 ステップより大きくした場合の定理です。`getlocal_WC_0` の直後の `branchunless` または `branchnil` を省くには、そのスロットが存在し、分岐せず、割り込み確認も起きないことが必要です。位置の観測や行トレースからの変数変更など、[実行モデルの前提と限界](guard-flow.ja.md)は共通です。

**配列の 3 組で条件付きで言えること**。[`ArrayEffects.conditional`](../tool/flow_check/experiments/ArrayEffects.lean) は修正前後の IBF を読み、対象が単一の本体で、各命令と辺、呼び出し情報、対象のシンボルと `-1` の値が実験の形に合うことを検査します。その上で次の前提を置きます。

1. `self` の `length`、`size` または `count` は同じ配列の要素数を返す。
2. `-` は整数の引き算を行う。
3. 両辺の `[]` は同じ配列から通常の添字規則で同じ要素の参照を返す。範囲外なら `nil` を返す。
4. 各操作は正常に終了し、指定したスタック操作以外に状態を変えない。呼び出し自体のトレースは観測から外す。

このとき、空のスタックから 7 ステップ以上で実行すると、割り込み確認、終了結果と外部状態まで一致します。配列の長さや要素の値は任意です。[Lean のテスト](../tool/flow_check/experiments/ArrayEffectsTests.lean)では前提を満たす実行環境を構成し、長さを読むたびにカウンターを増やすと同じ `42` を返しても最終状態が異なることも確認しました。

これらの前提が対象アプリで成立するかは IBF だけでは分かりません。**3 組とも自動採用は保留です。** この実験の判定器は開発用で、CLI からは呼びません。

## 測定結果

2026 年 12 月 26 日、MRI 4.1.0preview2（`30054fe83a`、Prism）、Lean 4.24.0、RuboCop 1.93.0、rubocop-rspec 3.11.0、rubocop-rails 2.38.0 で測定しました。

| 入力 | 全組数 | `ISeq` で保留 | うち呼び出し箇所が減少 | うち配列の条件付き一致 |
| --- | ---: | ---: | ---: | ---: |
| RuboCop、Safe | 8,961 | 3,877 | 2,279 | 0 |
| RuboCop、Unsafe | 3,696 | 2,854 | 1,774 | 3 |
| RSpec、Safe | 456 | 354 | 152 | 0 |
| RSpec、Unsafe | 107 | 105 | 75 | 0 |
| Rails、Safe | 760 | 749 | 549 | 0 |
| Rails、Unsafe | 991 | 965 | 326 | 0 |
| [標準ライブラリの保留分](validation.md) | 229 | 203 | 137 | 0 |

`--lean --sources=iseq,flow,guards` で保留理由が `ISeq` だったうち、少なくとも一つのメソッド名で呼び出し情報の出現数が減った組を各 1 件と数えました。命令のオペランドが `C` の箇所を子 ISeq も含めて集計します。メソッド名の変更や分岐末尾の共通化も含みます。動的な実行回数や、すべての暗黙の呼び出しを数える方法ではありません。

標準ライブラリの 137 件のうち `Style/RaiseArgs` が 64 件、`Style/StringConcatenation` が 30 件、`Style/NumericPredicate` が 21 件です。`RaiseArgs` には[例外の種類が変わる例](guard-laws.ja.md)があります。公式 spec では `Lint/LiteralInInterpolation` の 326 組すべてと `Lint/RedundantTypeConversion` 343 組のうち 63 組で `to_s` が減りました。[この 389 組での文字列の生成、同一性とメソッド探索](string-effects.ja.md)を別に調べました。

[`Lint/LiteralInInterpolation` の修正で文字列の凍結状態が変わった例](safe-autocorrection.ja.md#文字列補間と凍結状態)では、`to_s` の実装を変えなくても、追記が失敗しました。

同じ変数をもう一度調べる処理を省く規則による追加採用は、どの標本でも 0 件でした。[RuboCop 本体の採用数](guard-flow.ja.md)は 12,657 組中 4,459 組です。

別に[実行結果や計測結果が変化した 42 例](safe-autocorrection.ja.md)を照合しました。5 例は厳密な ISeq 比較で既に一致し、`flow` と `guards` で追加された例はありませんでした。5 例の差はカバレッジ、例外の表示位置、構文木、RDoc、トレースに現れます。

## 再現

[公式 spec と標準ライブラリの抽出](../tool/cop_audit/README.md)による JSON Lines を使います。対象の Ruby コードは実行しません。

```sh
(
  cd tool/flow_check
  lake build flow-check array-effects
  lake env lean Axioms.lean
  lake env lean experiments/ArrayEffectsTests.lean
)
bundle exec ruby test/lean_effects_check.rb
audit=tool/flow_check/experiments/effects.rb
bundle exec ruby "$audit" "$out"/{parser,index-parser}_{prism,whitequark}.jsonl > core.jsonl
bundle exec ruby "$audit" "$out"/rspec-{prism,whitequark}.jsonl > rspec.jsonl
bundle exec ruby "$audit" "$out"/rails-{prism,whitequark}.jsonl > rails.jsonl
bundle exec ruby "$audit" "$out/real.jsonl" > stdlib.jsonl
```

標準エラーに集計、標準出力に組ごとの記録を出します。`status` は CLI と共通の判定です。`changed` には子 ISeq を含む本体ごとの呼び出し情報を前後の順で、`fewer` にはメソッド名別の減少数を記録します。`unverified` は調査が必要な観点の一覧です。`conditional` は配列の定理の形に合ったときだけ記録する測定用の値です。
