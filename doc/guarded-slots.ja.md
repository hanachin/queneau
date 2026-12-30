# 比較まで進むときに必要な数値の条件

[分岐と代入元](guarded-numbers.ja.md) · [受け手](guarded-receivers.ja.md) · [呼び出し元](guarded-calls.ja.md) · [Shellwords のマッチ](match-offsets.ja.md) · [再現手順](#再現手順)

**`seconds < 0` を `seconds.negative?` に直すときに、`seconds` は一度も変わってはいけないか。** `Time.strptime` で `-1` を `2` に替える処理を両版に挟むと、元の時刻とは異なるが、修正前後の結果は同じになった。`<` が使えて `negative?` のない値に替えると、秒の小数部があるときだけ結果が分かれた。

工程 25 では、数値の条件が必要な時点を Lean で絞った。**CLI で外せた宣言は 2 個中 0 個。** `FileUtils` の `number:s` と `Time` の `number:seconds` は、その回に使う値や外部操作の性質を確かめられるまで必要になる。`--assume=numeric-predicates` の対象や既定の採否は変えていない。

## どこで条件が要るか

修正前後の IBF の同じ位置で、比較に使うローカル変数を読み出す。位置は各 ISeq の先頭からのワード数。ISeq とローカル変数のスロットは 0 から数える。

| 読み出し | 値を作る処理 | 読み出しに至るまでの外部操作 |
| --- | --- | --- |
| [`fu_blksize`](https://github.com/ruby/ruby/blob/30054fe83a/lib/fileutils.rb#L2078-L2083) の `s`。ISeq 108、スロット 0、位置 13 | `st.blksize` が位置 2 で戻り、5 で代入 | 位置 9 の `branchif` が飛ぶときの割り込み確認。偽なら `nil` を返して終わる |
| [`Time.strptime`](https://github.com/ruby/ruby/blob/30054fe83a/lib/time.rb#L465-L475) の `seconds`。ISeq 13、スロット 6、位置 81 | `d[:seconds]` が位置 52 で戻り、55 で複製し 56 で代入 | 位置 64 の `d[:sec_fraction]` と 76 の `*`。小数部がなければ 76 と 81 は通らない |

比較前の読み出しまで進み、通常の数値として振る舞う値を使えればよい。後で `Time.at` に渡すための位置 105 の読み出しには、位置 81 の比較に必要な条件を課さない。`d` 自体を取り出す前の[位置 19 の割り込みと 44 の `raise`](guarded-receivers.ja.md#time-で読み出すのはどのキーか)には別の条件がある。

### 分岐を通った後に変わる値

`Time.strptime` のうち、次の比較だけを直した。

```ruby
if seconds = d[:seconds]
  if sec_fraction = d[:sec_fraction]
    usec = sec_fraction * 1000000
    usec *= -1 if seconds < 0  # 修正後は seconds.negative?
  end
end
```

次の例では `Date._strptime` が作ったハッシュをそのまま使う。小数部の読み出しが戻るとき、`TracePoint` からローカル変数 `seconds` を変更する。行番号は上記の配布版用。両版で同じ処理を挟んだ。

```ruby
require 'time'

class Tick
  def <(other) = to_int < other
  def to_int = -2
  def to_r = Rational(-2)
end

path = Time.method(:strptime).source_location.first
frame = nil
hook = TracePoint.new(:line, :c_return) do |event|
  if event.event == :line
    next unless event.path == path && event.method_id == :strptime

    frame = event.lineno == 469 ? event.binding : nil
  elsif frame && event.method_id == :[] && event.self.equal?(frame.local_variable_get(:d))
    frame.local_variable_set(:seconds, Tick.new)
  end
end
hook.enable { p Time.strptime('-1.100 +0900', '%s.%N %z', Time.at(0)).to_r }
```

修正前の出力は `(-21/10)`、修正後は `NoMethodError`（`negative?`）。どちらも最初の `d[:seconds]` は整数の `-1` だった。**戻り値が整数でも、その後の読み出しまで数値であることは別の条件になる。** この例は実行中に意図して変数を書き換えた場合の観測。標準の `Date._strptime` や `Hash#[]` の挙動だけで差が出た例ではない。

[実行例](../tool/flow_check/mri/guarded_time.rb)では、`%s` と `%Q` を使い、最初の値がそれぞれ整数と有理数になることを確認した。次は `Time#to_r` での結果。

| 介入 | 小数部がある入力での修正前 → 修正後 | 小数部がない入力 |
| --- | --- | --- |
| 小数部の読み出し直後に `2` または `-3/2` に変更 | 両版とも `21/10` または `-8/5` | 両版とも `2` または `-3/2` |
| 同じ時点で `Tick` に変更 | `-21/10` → `NoMethodError`（`negative?`） | 両版とも `-2` |
| 同じ時点で `nil` または `false` に変更 | `NoMethodError` の名前が `<` → `negative?` | 両版とも `TypeError` |
| 最初の読み出しの前にハッシュの `:seconds` を `nil` または `false` に変更 | 両版とも別の分岐で `1/10` | 両版とも `ArgumentError` |
| 最初の読み出しの前にハッシュの `:seconds` を `Tick` に変更 | `-21/10` → `NoMethodError`（`negative?`） | 両版とも `-2` |

小数部の読み出しと乗算の直後、または小数部なしの 3 通りで各 9 条件。さらにハッシュを先に変える 3 条件を小数部の有無で試した。形式 2 種で **66 組、両版で 132 回**。時刻または例外クラスと `NoMethodError#name` で比べると、52 組で一致、6 組で時刻から例外に変わり、8 組で例外の名前が変わった。`IOError`、`Interrupt` で抜ける場合も含む。比較前に `seconds` を読んだ 60 回と、読まなかった 72 回を区別した。

### 2 回目の呼び出しだけ変える

[`FileUtils.compare_stream` の実行例](../tool/flow_check/mri/guarded_files.rb)では `s == 0` を `s.zero?` に直した。入力は同じファイルの先頭から読む場合と、片方だけ 1 バイト先から読む場合。通常の `File` では最初の `blksize` が正なので 2 回目に進まない。他の例では 1 回目に `0` を返して 2 回目まで進めた。`0` は Ruby の分岐で真なので、どちらの版でも最初の比較を実行する。

[工程 24 の 12 条件](guarded-calls.ja.md#2-回目の結果が異なる場合)に次の 9 条件を追加した。

| 2 回目の処理 | 観測 |
| --- | --- |
| `stat` の中で `fu_blksize` の呼び出し先を切り替える | 引数は渡るが、対象のメソッドには入らない。呼べば例外を出す `blksize` にも到達しない |
| `blksize` が `8` を返し、真の分岐を通った後で `s` を `16`、`0` のいずれかに変更、または `st` だけ変更 | 両版とも入力に応じて `true` または `false` |
| 同じ位置で `s` を `nil`、`false`、`to_int` を持つ `Capacity` のいずれかに変更 | 修正前は `true` または `false`。修正後はいずれも `NoMethodError`（`zero?`） |
| 同じ位置で `IOError` または `Interrupt` を送出 | 両版とも読み出しに進まず同じ例外クラス |

計 **42 組、両版で 84 回**。うち 30 組で結果が一致し、12 組で真偽値から例外に変わった。`s` に代入した 144 回のうち、位置 13 で読み直したのは 132 回だった。

## Lean で示したこと

[`GuardedSlots.lean`](../tool/flow_check/experiments/GuardedSlots.lean) の `numeric` は、実際にその読み出しに達したときに、同じスロットについて次の二つの事実を合わせる。

1. **真なら数値である。** `assigned_value` が、読み出しに届く代入をたどる。`Feeds` は呼び出し後の状態から、必要なら `dup` を通り、`setlocal` を実行して読み出しに至る経路を表す。`nil` と `false` はこの条件を満たす。
2. **真である。** `true_value` が、同じ値を検査した分岐からたどる。偽なら読み出しまで来られないことを確認する。

外部操作が変数を変えないという従来の条件 `Local.Private` から、両方の性質を保つ `Stable` を導ける。`Stable` は数値を別の数値に替える処理も許す。局所的な読み書き、定数を積む操作、分岐が飛ばない側など、対象を変えないと命令の意味から示せた部分には外部の保証を求めない。対象を上書きする命令や、途中から入る経路を見落としたまま証明に使うこともできない。

`Leads` はそのフレームで再代入せずに読み出しまで進む有限の経路。長さに上限はない。`through` が実際の到達からその経路を組み立て、`requests` に残った操作のうち、通常復帰して読み出しにつながる回にだけ性質の保持を求める。これらは**十分条件**。途中で一度失って後で回復する場合まで網羅していない。

- [`Access.file`](../tool/flow_check/experiments/GuardedAccess.lean) は、該当する表とキーを使った実際の読み出しについて、比較に届く戻り値の条件を使う。
- [`Forward.whole`](../tool/flow_check/experiments/GuardedStack.lean) は、引数を用意して実際に対象メソッドを選んだ回に `Used` を要求する。`Answer` はその入口の引数について、比較につながる `blksize` の戻り値に条件を課す。以前の `Produced` と `Contract` からそれぞれ導ける。入口でフックが動く場合の別の定理 [`callee`](../tool/flow_check/experiments/GuardedCalls.lean) には従来の `Local.Private` と `Contract` が残る。
- 両方ともこの条件を [`Agreement`](semantics.ja.md) に結び付けた。比較と述語の振る舞いについての `Source.Standard`、受け手や外部操作についての条件は残る。`streams.each` の実装、時刻の計算や任意の `TracePoint` の動作を Lean で再現したわけではない。

[`GuardedReturns.lean`](../tool/flow_check/experiments/GuardedReturns.lean) の `follows` と `feeds` は、テスト用の実行器が答えを返せば、読み出しに進むという判定がそれぞれ `Leads` と `Feeds` に一致することを示す。実行回数の上限に達したときは未判定。`retained` と `replaced` は、二つの経路が重なる外部操作で、数値を保つことと同じ数値を保つことを区別する。

### 照合の範囲

[`Time` の検査](../tool/flow_check/experiments/GuardedNumberTests.lean)では `:seconds` を返した直後から、[`FileUtils` の検査](../tool/flow_check/experiments/GuardedCallTests.lean)では `blksize` を返した直後から、両版の命令で調べた。読み出しに進むかと値の分類が全実行で一致した。時刻は整数、有理数、`Tick`、`nil`、`false` に分類した。標準のファイルのブロックサイズは正の整数として照合した。最終的な時刻、ファイルの比較結果、例外は Ruby 側で別に確認した。

`Time` では外部の `[]` と `*` に固定入力に対応する結果と作用を与えた。`FileUtils` は MRI の行フックで位置 13 の直前に加えた介入を、モデルでは位置 9 の分岐から戻るときに加えた。行フックと VM の割り込み確認が同じイベントという主張はしていない。計測用 MRI の分岐で割り込んで局所変数を変更する検査には、別に[小さいプログラム](../tool/flow_check/mri/guarded_number_fixtures.rb)を使った。

## 再現手順

基準は [`7f3bd63`](https://github.com/hanachin/queneau/commit/7f3bd63dfb8253e123da9b28d95d80466a09cd3e)。2026 年 12 月 30 日、Linux x86_64、MRI 4.1.0preview2（`30054fe83a`）、date 3.6.0、Lean 4.24.0、RuboCop 1.93.0。[計測用 MRI](lean-flow.md#照合の再現) をビルドしたディレクトリの絶対パスを `probe` とする。

```sh
(cd tool/flow_check && lake build flow-check experiments.Observation)
(cd tool/flow_check && ruby mri/guarded_numbers.rb "$probe/miniruby")
# 49 guarded number pairs, 196 predicate, 64 receiver runs, 132 Time calls
(cd tool/flow_check && ruby mri/guarded_calls.rb "$probe/miniruby")
# 27 caller pairs, 56 stack traces, 84 FileUtils calls

checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
bundle exec ruby tool/cop_audit/number_observations.rb "$probe" "$checker" |
  jq -c 'select(.declared) | [.location, .step.status, .declared.status, .declared.proof.assume]'
```

`Time` は date が利用できる同じ版の `ruby` で実行する。両ファイルともソースの SHA-256 を固定し、実行する ISeq のバイナリを Lean に渡した IBF と照合する。計測用 MRI で小さい 2 例を 7 入力、7 設定、両版で 196 回実行した。追加した 28 回には、分岐の割り込みから復帰するときに `0` を `-1`、`-1` を `0` に変更する経路がある。[工程 25 の版](https://github.com/hanachin/queneau/commit/1dbe4317a087946a82526c864231730875be0f82)では実験用の 8 モジュールで重複を除く 78 項目の `#print axioms` を確認した。依存は `propext`、`Classical.choice`、`Quot.sound` の範囲。

同じ位置でもキーや対象のメソッドが違う例、誤った位置や重複した証拠は、実験の検査で拒否した。正しい位置で条件自体が偽になる例では、条件付きの定理を適用できない。署名の [`Integer?`](guarded-calls.ja.md#モデルと外部の条件) だけでは 2 回目のメソッド選択や比較までの変更は分からない。[`Date._strptime` の署名](guarded-numbers.ja.md#time-の場合)もこの入力での有理数を表さない。

上の最後のコマンドでは、配布版に対する個々の提案が `numeric-predicates` だけで 2 件とも `held`、それぞれに対応する名前付きの宣言を加えると `matched` になった。新規採用と採用減はともに 0。これらの例で宣言を外すには、呼び出しの解決、値の性質、読み出しまでの外部操作について、その実行に適用できる根拠が必要になる。既存の `--trust` は数値の性質を扱わない。[開発計画](plan.ja.md#次の工程)に再開条件を記載した。
