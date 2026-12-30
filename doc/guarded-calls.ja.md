# 呼び出し元で作った引数をメソッドの中までたどる

[受け手と引数の位置](guarded-receivers.ja.md) · [数値の前提](guarded-numbers.ja.md) · [実行モデル](semantics.ja.md) · [再現手順](#再現手順)

**`FileUtils` の `s == 0` を `s.zero?` に変えるには、どのオブジェクトの `blksize` について情報が必要か。** 見つかったのは、`fu_stream_blksize` のブロックで `stat` がその回に返したオブジェクトだった。ストリームが二つなら、1 回目が条件を満たしても 2 回目は分からない。

[工程 23](guarded-receivers.ja.md#fileutils-ではどの引数を読むか)では `fu_blksize` の入口にある引数を特定した。今回の実験では、**呼び出し元から始まる実行**を Lean で比較した。実際に渡した引数に必要な性質があり、比較に進む値が通常の数値演算に従うなどの条件の下で、修正前後の実行が一致する。**条件が実行時に成立するかは未確認。** CLI の採用条件に加えた規則はなく、`number:s` も引き続き必要になる。

## 配布時の FileUtils

[`lib/fileutils.rb` の該当箇所](https://github.com/ruby/ruby/blob/30054fe83a/lib/fileutils.rb#L2069-L2083)からコメントを省いた。

```ruby
def fu_stream_blksize(*streams)
  streams.each do |s|
    next unless s.respond_to?(:stat)
    size = fu_blksize(s.stat)
    return size if size
  end
  fu_default_blksize()
end

def fu_blksize(st)
  s = st.blksize
  return nil unless s
  return nil if s == 0
  s
end
```

同じ `s` という名前が二つある。ブロックの `s` はストリームで、メソッドの `s` はブロックサイズ。`respond_to?(:stat)` からは `stat` の戻り値の性質は分からない。

| 場所 | 左右の IBF で確かめたこと |
| --- | --- |
| ブロックの ISeq 179、位置 15 | 引数なしで `stat` を呼ぶ。直前で `self` とブロック引数を積んでいる |
| 同、位置 18 | `fu_blksize` に一つの引数を渡す。位置 15 を通らずに入る分岐先、再開先や例外処理表の継続先がない |
| メソッドの ISeq 108、位置 0、2 | 必須引数 `st` のスロット 1 を読み、引数なしで `blksize` を呼ぶ |
| 同、位置 5、13、15 | 結果をスロット 0 に代入し、真のときだけ読み直して比較に進む |

ファイル全体で 209 ISeq。番号は 0 から数えた。命令位置は各 ISeq の先頭からのワード数。ブロックには `redo` と `next` の処理表がある。どちらも位置 18 から再開しない。メソッド名は呼び出し候補を探すために使う。実行時の呼び出し先や戻り値の性質をそこから推論することはない。

## 証明が扱う範囲

[`GuardedCalls.lean`](../tool/flow_check/experiments/GuardedCalls.lean) が両版の定数表と命令を調べ、[`GuardedStack.lean`](../tool/flow_check/experiments/GuardedStack.lean) が実際のフレームをたどる。

1. `scan` は対象の名前を持つ送信命令を列挙する。`coverage` と `certificates` により、実行時に該当する各命令に、調べた引数の生成元と変更先の証明条件が対応する。ファイル内に同名のメソッド定義が複数あれば保留する。一つでも未対応の経路があれば、この検査は通らない。
2. `reached` は各呼び出しへの到達から、直前の `stat` がその回に正常に戻ったと導く。`stat` が例外を出して引数を渡さなかった回に、戻り値の条件は不要。
3. `passed` と `argument` は、呼び出し先が選ばれれば、受け取る引数が直前の結果と同じで、割り当ての途中に配列の確保や既定値の評価が入らないことを示す。`at_entry` は呼び出しのたびにこの関係を調べる。別の呼び出し、ハンドラ、再開先から条件を持ち込まない。
4. `offered` と `GuardedNumbers.during` は、`blksize` が整数か `nil` を返すという条件から、分岐を経た比較に必要な条件を得る。`whole` はファイル内のほかの ISeq が一致することも調べ、対応する入口からの [`Agreement`](semantics.ja.md) を導く。戻り値と例外、観測した作用と割り込み確認、終了しない場合、モデルが未対応とする実行の有無が対象。呼び出し回数や繰り返し回数の上限はない。

### モデルと外部の条件

以下は[工程 24 の版](https://github.com/hanachin/queneau/commit/455e6d1d89ab34d40324a3bfbe30031a30ea94c8)の記録。[工程 25](guarded-slots.ja.md) では、実際に該当のメソッドに入る場合に `Sources` の条件を絞った。`whole` では `Contract` と `Local.Private` に代えて、比較に進む場合の `Answer` と `Stable` を使う。

`whole` が使う呼び出しの規則では、比較対象のメソッドの外から、その名前への通常の引数一つの呼び出しを明示的なフレームで実行する。この中にはブロックの位置 18 からの呼び出しがある。呼び出し先の決定は外部の処理。異なる呼び出し先が返される場合に、このメソッドに入ったという前提は使わない。ほかの呼び出し、たとえば `streams.each` 自体や `blksize` の実装は、両版で共通の外部操作として扱う。**`each` がブロックをどう実行するかは、この証明では展開していない。** ブロックの入口は独立に比較できる。

- `Sources` は、該当する位置の生成元が正常に戻った各回に、その結果とその時点の状態について必要な性質を要求する。`Contract` は、その性質を満たす受け手への問い合わせが正常に戻るとき、結果が整数か `nil` になるという条件。呼び出し先メソッドを直接の開始地点にする場合だけ、`First` として初期引数にも条件が要る。
- 外部の処理が比較に使うローカル変数を変更しない `Local.Private` と、実際に使う比較と述語が通常の数値演算として振る舞う `Source.Standard` も残る。呼び出しの解決や対応していない VM 操作を含むすべての実行が有効と示したわけではない。
- このフレームモデルでは引数を割り当てた状態から最初の命令を実行する。メソッド入口で処理が挟まる場合は、別の定理 `callee` で、両版が同じ状態で再開し、対象の引数とその性質、オペランドスタックを保つ場合を扱う。ほかのローカル変数や状態の全体一致を入口の前後には求めない。フック自体の実装やフック中に例外になった場合を `whole` がモデル化するわけではない。

型の署名から最後の条件をすべて導くことはできない。RBS 4.2.0 の `FileUtils.compare_stream` の引数は `IO` が二つ。`IO#stat` の戻り値は `File::Stat`、`File::Stat#blksize` の戻り値は `Integer?`。次の実験はこの三つを区別する。

## 2 回目の結果が異なる場合

[最初の例](guarded-numbers.ja.md#独自のストリームで比較する)では `StringIO` を使った。今回は実際に開いた `File` を二つ渡した。例では対象のオブジェクトにだけメソッドを定義している。Ruby 標準の `File::Stat#blksize` が署名に反する値を返したという観測ではない。

```ruby
require 'fileutils'

Capacity = Data.define(:to_int)
File.open(__FILE__) do |left|
  File.open(__FILE__) do |right|
    first = left.stat
    second = right.stat
    first.define_singleton_method(:blksize) { 0 }
    second.define_singleton_method(:blksize) { Capacity.new(8) }
    left.define_singleton_method(:stat) { first }
    right.define_singleton_method(:stat) { second }
    p FileUtils.compare_stream(left, right)
  end
end
```

最初の `0` では、両版とも `fu_blksize` が `nil` を返して 2 本目に進む。次の `Capacity.new(8)` は `== 0` に `false` を返し、`to_int` で読み込みサイズに使える。`zero?` は持たない。引数のクラス、`stat` の戻り値のクラスは署名に合っている。2 回目の `blksize` の戻り値の条件が成立しない。

[実行用の検査](../tool/flow_check/mri/guarded_files.rb)は工程 24 の時点で両版で 12 条件 × 2 入力、計 48 回。入力は同じファイルを先頭から読む場合と、片方を 1 バイト進める場合。`TracePoint` で `stat` の戻り値、`fu_blksize` の実引数、`blksize` の受け手を照合した。

| 条件 | 修正前 | 修正後 |
| --- | --- | --- |
| 標準の `File` のまま | `true`、`false` | 同左 |
| 1 本目は `0`、2 本目は `8`、`0`、`nil` のいずれか | `true`、`false` | 同左 |
| 2 回目の `stat`、メソッド入口、`blksize` のいずれかで `IOError` | `IOError` | 同左 |
| 2 回目のメソッド入口で `Interrupt` | `Interrupt` | 同左 |
| 2 回目の `blksize` が `Capacity` を返す | `true`、`false` | どちらも `NoMethodError` |
| 入口で `st` を別の `File::Stat` に変更し、`Capacity` を返す | `true`、`false` | どちらも `NoMethodError` |
| 入口で同じオブジェクトの `blksize` を変更し、`Capacity` を返す | `true`、`false` | どちらも `NoMethodError` |
| 入口で `s` だけ変更し、その後の代入で上書きする | `true`、`false` | 同左 |

## 再現手順

2026 年 12 月 30 日、MRI 4.1.0preview2（`30054fe83a`、Linux x86_64）、Lean 4.24.0。[計測用 MRI](lean-flow.md#照合の再現)を `probe` とする。基準は [`cf441a4`](https://github.com/hanachin/queneau/commit/cf441a485ebb357e8520c2fdad2b72d13d0be91a)。

```sh
(cd tool/flow_check && lake build flow-check experiments.Observation)
(cd tool/flow_check && ruby mri/guarded_calls.rb "$probe/miniruby")
# 工程 24 では 27 caller pairs, 56 stack traces, 48 FileUtils calls
# 工程 25 では 27 caller pairs, 56 stack traces, 84 FileUtils calls
```

[固定した 27 組](../tool/flow_check/mri/guarded_call_fixtures.rb)はすべて、メソッド内で先頭引数に問い合わせるところまでは判定できた。[呼び出し元の検査](../tool/flow_check/experiments/GuardedCallTests.lean)で 8 組が通った。実ファイル 1 組、単純な呼び出し、`self` を明記する例、2 回呼ぶ例、ブロック内、早期復帰、`rescue` と `retry`、`while` の例。途中に別の処理が入る、別の値を渡す、引数の形が違うなどの 18 組は保留。残り 1 組は呼び出し自体の条件を得られたが、ほかのメソッドにも未検証の差があり、`whole` の対象にならなかった。これらは実験の検査件数で、CLI の新規採用数ではない。

2 回呼ぶ例では[実行用の Lean コード](../tool/flow_check/experiments/GuardedCallVM.lean)と計測用 MRI を同じ IBF で照合した。7 入力 × 割り込みの設定 4 種 × 両版で 56 回。全実行の合計で 984 命令について、命令位置、スタック、ローカル変数と呼び出し元の復帰位置が一致した。219 回の割り込み確認と実行結果も一致した。試験時のステップ上限 128 はこの固定例にだけ適用する。

2 回目に `Object.new` が返る例では条件が成立しない。通常は `false` から `NoMethodError` に、例外でのフレーム離脱時に割り込む設定では `false` から `Interrupt` に変わった。Lean と MRI の照合は、修正前後のそれぞれの挙動を再現することを確認した。
