# Shellwords でマッチの開始位置を比較する

[開発計画](plan.ja.md) · [途中で変わるローカル変数](guarded-slots.ja.md) · [再現手順](#再現手順)

**`$~.begin(0)` が全体一致の開始位置を返すことを使えば、`b` という変数名に頼らず比較の一致を示せる。** ただし、その呼び出しが実際にどの実装を使ったかは ISeq だけでは分からない。工程 26 で `number:b` は外せなかった。既定の判定も `--assume=numeric-predicates` の範囲も変えていない。

## 比較までに二度マッチを読む

[配布時の `Shellwords.shellsplit`](https://github.com/ruby/ruby/blob/30054fe83a/lib/shellwords.rb#L89-L99) で閉じていない引用符や NUL が見つかったときの処理。RuboCop 1.93.0 の `Style/NumericPredicate` は 3 行目の `b > 0` を `b.positive?` に直す。[既定の設定](https://github.com/rubocop/rubocop/blob/v1.93.0/config/default.yml#L5390-L5399)では呼び出し先が変わり、変数の型に関する情報が必要になることが説明されている。`Safe: false` の Cop で、`-A` の対象。

```ruby
b = $~.begin(0)
line = $~[0]
line = "..." + line if b > 0
```

`b` はブロック内のローカル変数。`line` は外側のメソッドの引数。計測した両版はともに 15 個の ISeq を持つ。対象は 0 から数えて ISeq 13。位置はその先頭からのワード数。

| 位置 | 命令 | 確かめること |
| --- | --- | --- |
| 4、6、7 | `getglobal`、`putobject_INT2FIX_0_`、`send` | そのときの `$~` を受け手にし、整数 `0` を一つ渡して `begin` を呼ぶ |
| 10 | `setlocal_WC_0` | 呼び出しの結果を手元のスロット 0 に置く |
| 12、14、15 | `getglobal`、`putobject_INT2FIX_0_`、`send` | 改めて `$~` を読み、`[]` を呼ぶ。最初と同じマッチとは限らない |
| 18 | `setlocal_WC_1` | 結果を親のスロット 2 に置く |
| 20 | `getlocal_WC_0` | 比較に使うスロット 0 を読む |
| 22 から | 修正前は `0` を積んで `>`、修正後は `positive?` | 戻ったときに分岐の判断に使う値を照合する |

### どの開始位置か

```ruby
hit = /(x)?y/.match("例y")
p hit.bytebegin(0)  # 3
p hit.begin(0)      # 1
p hit.begin(1)      # nil
```

[`match_begin`](https://github.com/ruby/ruby/blob/30054fe83a/re.c#L1992-L2003) は[添字の範囲](https://github.com/ruby/ruby/blob/30054fe83a/re.c#L1671-L1675)を確認し、開始バイト位置が負なら `nil`、そうでなければ文字位置を返す。この例では `-1` と `2` は `IndexError`。全体一致の先頭と、マッチしなかったグループの先頭は違う。RBS 4.2.0 の `core/match_data.rbs` 135 行は `begin` の戻り値を `Integer?` としている。この型だけから `0` を渡したときの結果は決まらない。

### 比較で例外の名前が変わる例

次は `String` の派生クラスで `scan` を置き換え、ブロックに渡すマッチ一つだけに特異メソッドを定義した例。通常の `String#scan` から作ったマッチではこの差は観測していない。

```ruby
require 'shellwords'

class Line < String
  def scan(pattern, &block)
    hit = pattern.match(self, 2)
    hit.define_singleton_method(:begin) { |_n| nil }
    frame = block.binding
    frame.local_variable_set(:hit, hit)
    frame.eval('$~ = hit')
    block.call(*hit.captures)
  end
end

begin
  Shellwords.shellsplit(Line.new('a "'))
rescue NoMethodError => e
  p [e.name, e.receiver.class]
end
```

修正前は `[:>, NilClass]`、修正後は `[:positive?, NilClass]`。この `begin(0)` は戻り値の型だけなら `Integer?` に入るが、全体一致の開始位置を返すという条件を満たさない。`NoMethodError#name` を使う側からは違いが見える。

## Lean で示したこと

1. [`IndexedNumbers.lean`](../tool/flow_check/experiments/IndexedNumbers.lean) は両端の IBF を読み、比較に届く一つの代入と、値を作った命令を特定する。命令が参照するシンボルを各版の表で引き、引数の個数と値、呼び出しフラグ、読み出し先も確認する。`receiver` は到達した呼び出しのスタックを、`file` は各入口からの条件付きの一致を示す。
2. [`MatchOffsets.lean`](../tool/flow_check/experiments/MatchOffsets.lean) は `$~` と親の変数表を別々に持つ。`getglobal` で外部状態を更新でき、`setlocal_WC_1` で親のスロットに書き込める。どちらも手元の `b` を変更しない。代入と読み出しの間で、さらに確認が要る位置は 12、15、18 のうち **15 だけ**。`Match.file` ではこの `[]` が `b` を別の整数に替えてもよい。例外や割り込みで比較まで進まない回にはこの条件を課さない。
3. [`MatchDispatch.lean`](../tool/flow_check/experiments/MatchDispatch.lean) の `Dispatch.model_file` は、全体一致に対応するレコードを使い、`begin(0)` と `[0]` の応答を計算する。正常復帰し、比較まで値が届く呼び出しでこの処理が選ばれることを条件にする。マッチの表は実行時の状態と参照先で引く。最初の呼び出しが戻るときに `$~` が替わってもよい。このモデル内では[整数の演算](../tool/flow_check/BodyArithmetic.lean)から任意の整数について比較の一致を導ける。

どの定理も、別のメソッドに入る処理を共通の外部操作として扱う。結論の [`Agreement`](../tool/flow_check/BodyStack.lean) は、対応する入口から見たモデル上の終了結果と履歴、発散、無効状態、観測できる履歴の各接頭部の一致。`TracePoint` に見える二つのメソッド名は一致を求める観測に含めていない。

**実際の呼び出し先、正規表現エンジンが作るマッチの内容、文字位置の計算はモデルの外に残る。** 特異メソッドや割り込み後の処理が上の条件を満たすかも、その回について確認する必要がある。`Dispatch.model_file` では条件を外れた呼び出しに別の実装を許すが、その処理が普通に戻って値が比較に届く場合、呼び出し先の条件を使った証明は適用できない。

## 実測

[32 組の IBF](../tool/flow_check/mri/offset_fixtures.rb) のうち、対象の `$~.begin(0)` を両端で特定できたのは 9 組。ほかの 21 組は受け手、引数、代入経路などが対象外。うち 6 組は実際に書かれた別の名前や添字を指定すればその箇所を特定できた。修正のついでに `begin` を `end` に替えた例と添字を替えた例の 2 組は、その前の命令の比較で保留した。9 組は条件を特定した件数で、CLI の新規採用は 0 件。

[計測用 MRI](../tool/flow_check/mri/offset_runs.rb) と [Lean の実行](../tool/flow_check/experiments/OffsetTests.lean) を、引用符が先頭の文字列、ASCII の接頭部、多バイトの接頭部、NUL を含む文字列で比較した。4 入力、12 条件、前後の 2 版で計 96 回。

| 両版に与えた条件 | 組数 | 修正前 | 修正後 |
| --- | ---: | --- | --- |
| 通常、途中で `$~` を交換、別の変数を変更、`b` を 0 または −1 に変更 | 20 | 真 9、偽 11 | 真 9、偽 11 |
| `begin` が独自の値を返す、または途中で `b` をその値に変更 | 8 | `>` が真。後続の `ArgumentError` | `positive?` で `NoMethodError` |
| `begin` が `nil` を返す、または途中で `b` を `nil` に変更 | 8 | `NoMethodError` の名前が `>` | 同じ例外型で名前が `positive?` |
| `begin` で例外、または `[]` の復帰時に例外や割り込み | 12 | `IOError` 8、`Interrupt` 4 | 同じ。比較まで進まない |

MRI 上の代入後と比較直前の `b`、親の `line` に入った文字列の由来、比較結果または例外の種類と失敗した比較の名前を照合した。`$~` を交換した 4 組は新しい文字列と最初のマッチの位置を使った。比較後の `ArgumentError` のメッセージは Ruby 側で別に検査した。`Interrupt` は `TracePoint` から送出し、Lean では外部処理の例外として扱った。非同期の割り込みがどの時点に配送されるかは検証していない。

## 再現手順

2026 年 12 月 30 日、Linux x86_64、MRI 4.1.0preview2（`30054fe83a`）、Lean 4.24.0。[工程 25](https://github.com/hanachin/queneau/commit/1dbe4317a087946a82526c864231730875be0f82)との比較。`probe` は[計測用 MRI](lean-flow.md#照合の再現)をビルドしたディレクトリの絶対パス。

```sh
(
  cd tool/flow_check
  lake build flow-check experiments.Observation
  ruby mri/match_offsets.rb "$probe/miniruby"
)
# 32 indexed pairs, 96 Shellwords calls
```

[実行スクリプト](../tool/flow_check/mri/match_offsets.rb) は配布時のファイルの SHA-256 を検査し、上記 1 か所だけを直す。Prism で `specialized_instruction: false` を指定し、実行する命令列と Lean に渡すバイナリの一致を確認する。実験の 6 モジュールで 55 項目の `#print axioms` を検査した。依存は `propext`、`Classical.choice`、`Quot.sound` の範囲。
