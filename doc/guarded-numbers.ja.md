# 分岐の後で数値として使う値をたどる

[受け手の追跡と割り込み](guarded-receivers.ja.md) · [代入から分かること](number-stores.ja.md) · [外部の型情報](type-evidence.ja.md) · [実験の Lean コード](../tool/flow_check/experiments/GuardedNumbers.lean) · [再現手順](#再現手順)

**比較に使う値を作った呼び出しを一つに絞れる。** たとえば `Time.strptime` の `seconds < 0` を `seconds.negative?` に変えるには、`d[:seconds]` が返す数値についての条件が要る。`d[:zone]` が文字列を返しても構わない。両方とも命令のラベルは `send []` で、引数は一つ。

比較の前に偽の値を除く分岐があるときに限り、代入元の戻り値に `nil` と `false` を許せる。Lean でこの条件から命令列の実行の一致を導いた。**戻り値が実際に条件を満たすかは残る。** この実験で CLI の採用条件は変えていない。

## 実際の二つの修正

MRI 4.1.0preview2（`30054fe83a`、Linux x86_64）、date 3.6.0、Prism 2.1.0、RuboCop 1.93.0、Lean 4.24.0 で 2026 年 12 月 29〜30 日に調べた。対象は `Style/NumericPredicate`。どちらも `-a` では変わらず、`-A` で変わった。Queneau では配布時のファイルの 1 件だけを変えて `--lean --sources=iseq,flow,guards` で調べた。

| 修正 | `--assume=numeric-predicates` | 左に加えると検証できた宣言 |
| --- | --- | --- |
| [fileutils.rb 2081 行](https://github.com/ruby/ruby/blob/30054fe83a/lib/fileutils.rb#L2078-L2083) の `s == 0` → `s.zero?` | 保留 | `number:s` |
| [time.rb 471 行](https://github.com/ruby/ruby/blob/30054fe83a/lib/time.rb#L465-L479) の `seconds < 0` → `seconds.negative?` | 保留 | `number:seconds` |

`--types=rbs,spinel,typeprof` を付けて照会しても、名前の宣言を外した 2 件は保留。現行の `--trust` で許可できる性質は `non-nil`、`non-false`、`truthy` で、数値かどうかは対象外。

[標準ライブラリと 30 gem](number-validation.ja.md)の配布時の Unsafe 候補からこの Cop の指摘を選んだ。59 宣言で 1 件ずつ検証した結果のうち、`numeric_source.via` が `guarded` だったのは上の 2 件。数値を使う前に分岐を通ることを既存の `--explain` でも確認できる。

| 対象 | 指摘 | 採用 | うち `guarded` |
| --- | ---: | ---: | ---: |
| 標準ライブラリ 35 ファイル | 21 | 18 | 2 |
| 調査用 20 gem | 84 | 29 | 0 |
| 検証用 10 gem | 37 | 4 | 0 |

### FileUtils の場合

```ruby
def fu_blksize(st)
  s = st.blksize
  return nil unless s
  return nil if s == 0
  s
end
```

`st.blksize` が `nil` または `false` を返せば比較に進まない。`0` は真なので比較に進む。`nil` または整数という条件は、値については十分。RBS 4.2.0 の `core/file_stat.rbs` では `File::Stat#blksize` の戻り値は `Integer?`。命令からは `st` が `File::Stat` かどうかまでは分からない。

[独自のストリーム](#独自のストリームで比較する)で `blksize` が `to_int` を持つ値を返すようにすると、比較の結果が変わった。`to_int` の有無から `zero?` の有無を導くことはできない。

### Time の場合

```ruby
d = Date._strptime(date, format)
raise ArgumentError, "invalid date or strptime format - '#{date}' '#{format}'" unless d
if seconds = d[:seconds]
  if sec_fraction = d[:sec_fraction]
    usec = sec_fraction * 1000000
    usec *= -1 if seconds < 0
  end
  # …
end
```

`Time.strptime` には同じラベルの `[]` が 21 か所ある。`Date._strptime` の返す値を実際に調べると、同じ呼び出しでもキーごとに値の種類が違った。

```ruby
require 'date'

p Date._strptime('-1.100 +0900', '%s.%N %z')
# {seconds: -1, sec_fraction: (1/10), zone: "+0900", offset: 32400}

p Date._strptime('-1.100 +0900', '%Q.%N %z')
# {seconds: (-1/1000), sec_fraction: (1/10), zone: "+0900", offset: 32400}
```

RBS 4.2.0 の `stdlib/date/0/date.rbs` 250 行では `Date._strptime` の戻り値は `Hash[Symbol, Integer]`。この入力では `:zone` が `String`、`:sec_fraction` は `Rational` で、`:seconds` も `%Q` では `Rational` だった。`:seconds` が整数であるという前提も、どのキーの値も数値であるという前提も、上の例を含む範囲には使えない。

[実行用の例](../tool/cop_audit/guarded_number_probes.rb)では、秒数の文字列 8 種、秒の小数部 4 種、タイムゾーン 4 種、形式 2 種を組み合わせた。各版で 256 入力について `Hash#[]` が返す 3 個の値とクラス、時刻、UTC との差を照合した。`:seconds` は `Integer` と `Rational` が 128 件ずつ。両版で結果は一致した。

#### 同じ呼び出しでキーを変える

次の例は `time.rb` と別に作った。トレース処理やクラスの変更は使っていない。

```ruby
require 'date'

def zero_zone?(input)
  fields = Date._strptime(input, '%z')
  zone = fields[:zone]
  return nil unless zone

  zone == 0
end

p zero_zone?('+0000')
```

`zone` の値は文字列 `"+0000"`。`-a --only Style/NumericPredicate` では変更なしで `false`、`-A` で `zone.zero?` に変わると `NoMethodError` だった。Queneau は `numeric-predicates` だけでは保留し、`number:zone` を追加した場合に `--verify=all` で採用した。この判定で使われたのは、利用者が明示した `number:zone`。今回の入力ではその宣言が成立していない。

さらに、変数名 `zone` と `zone == 0` を変えずに `Date._strptime` の引数を `'1', '%s'`、読み出すキーを `:seconds` に変えた。どちらも `[]` を呼ぶのは同じ位置で、キーのオブジェクト番号も同じだった。実験では両版の定数表でシンボルの中身を調べるため、`key` はこの組だけを `:seconds` の例に対応付けた。

#### 同じキーの中身を変える

`Time.strptime('-1.100 +0900', '%s.%N %z')` の実行中に `TracePoint(:line)` で 468 行目の直前に介入した。`Tick` は `<`、`to_int`、`to_r` に対し `-1` 相当の結果を返し、`negative?` は定義していない。表の時刻は `Time#to_r`。

| 介入 | `d` は同じオブジェクトか | 修正前 | 修正後 |
| --- | --- | --- | --- |
| 読むだけ | はい | `-11/10` | `-11/10` |
| `d[:seconds] = Tick.new` | はい | `-11/10` | `NoMethodError` |
| `d` に `:seconds` が `Tick` の別のハッシュを代入 | いいえ | `-11/10` | `NoMethodError` |
| `d[:zone] = '-0500'` | はい | `-11/10`、時差 −18,000 秒 | 同左 |

**ローカル変数に同じオブジェクトが入っていても、中身が変わることがある。** `Date._strptime` から戻った時点の型だけで、`[]` の実行時点の値を決めることはできない。

## Lean で確かめたこと

両版で `RubyVM::InstructionSequence.compile_prism` の `specialized_instruction: false` を指定し、`to_binary` で得た IBF を Lean に渡した。位置は各 ISeq の先頭から数えたワード位置。表のスロットは `getlocal_WC_0` のオペランドから 3 を引いた値。

| 対象 | ISeq 番号 / ファイル内の総数 | スロット | 値を作る命令 → 代入 → 読み出し | 変更区間の開始 |
| --- | --- | ---: | --- | ---: |
| `s` | 108 / 209 | 0 | `2 blksize` → 5 → 13 | 15 |
| `seconds` | 13 / 22 | 6 | `52 []` → 56 → 81 | 83 |
| `[]` の受け手 `d` | 13 / 22 | 7 | `12 _strptime` → 15 → 48 | 変更なし。50 で `:seconds` を積む |

[`GuardedNumbers.lean`](../tool/flow_check/experiments/GuardedNumbers.lean) の各定理は次の条件を扱う。

1. `checked` と `selected`。両版で読み出しに届く代入が一つだけあり、同じ呼び出しが値を作る。ほかの入口、分岐、例外処理から条件を飛び越えられないことを検査する。元の [`Context.numbers`](../tool/flow_check/BodyRequirements.lean) が選ぶ条件に対応付ける。
2. `no_stronger`。元の十分条件から新しい条件を導ける。元の `Binding.Output` は同じラベルのすべての正常な結果に条件を課す。`prior_miss` は、別の場所でこのラベルが述語を使えない真の値を返し得ると、元の十分条件が成り立たないことを示す。これは元のプログラムが必ず壊れるという意味ではない。
3. `sound`。新しい条件は、対象の命令に実際に到達して正常に戻った各回について、値が `nil`、`false`、または対象の数値のいずれかであることを要求する。代入と分岐の検査から比較に進むときは数値だと導く。`nullable` は `nil` または整数でこの条件を満たせることを示す。
4. `argument` と `keyed`。`[]` までのすべての経路で指定したシンボルがスタックの先頭にあると証明し、そのキーでの読み出しだけに戻り値の条件を課せる。`receiver_key` と `projected` では、受け手のスロットの保存も仮定すると、その受け手を作った呼び出しにまで条件を絞れる。読み出し時点で受け手とキーについての約束が有効であることは、引き続き外部の前提。
5. `file`。両版のすべての ISeq に条件を並べ、各入口でその行の条件が成立すれば [`Agreement`](semantics.ja.md) を得る。対象のスロットの値を保つ `Local.Private`、呼び出しを共通の外部操作として扱う `Scope.Opaque`、比較と述語が通常の数値演算として振る舞う `Source.Standard` を使う。Rational などの参照値が対象の数値であることも外部から与える。

構造の比較では CLI と同じ名前の宣言で候補を探す。実験ではその宣言を値の証拠に使わず、検査した代入元についての条件を別に求める。2 件について条件付きで十分なことを証明した段階で、**実装済みの CLI から外せた宣言は 0 件**。Ruby の実行時のメソッド選択や外部の署名を Lean が証明したわけではない。

### 計測用 MRI との照合

[最初に固定した 20 組](../tool/flow_check/mri/guarded_number_fixtures.rb)では、配布時の 2 ファイルと小さい例 9 組で条件を得た。ほかの変数を検査する、条件を飛び越える、代入元が二つあるなどの 7 組は構造の照合を通っても追加の検査で保留。片側だけキーや述語を変えた 2 組は構造の照合で保留した。比較対象の変数に届く代入と、`[]` の受け手に届く代入は区別する。受け手の代入元が二つあると `projected` は使えず、別の代入で上書きされればその代入元に変わる。

[実行した例](../tool/flow_check/mri/guarded_numbers.rb)は、`blksize` を 2 回呼ぶものと、`[]` を異なるキーで 2 回呼ぶもの。2 回目に返す文字列は数値の比較に使わない。2 種類 × 7 入力 × 6 設定 × 修正前後で 168 回実行した。代入と読み出しの値、命令、スタック、作用の順、例外と割り込み確認をそれぞれの期待値に照合した。割り込みは計測用のフックで発生させた。

- `nil` と `false` では比較に進まない。1 回目、2 回目の呼び出しでの例外、分岐時、復帰時、例外でフレームを抜けるときの割り込みを含めた。
- 分岐時の割り込みから戻るとき、ほかの変数を変えても結果は一致した。比較対象の値を `0` から `nil` に変えると、`== 0` は `false`、`zero?` は `NoMethodError` になった。`Local.Private` が成り立たない対照例。
- 1 回目から `Object.new` が返る場合も対照例にした。`== 0` は `false`、`zero?` は `NoMethodError`。`< 0` と `negative?` はどちらも `NoMethodError` だが例外の `name` が異なる。

上の件数は工程 23 の記録。続く[受け手の検査](guarded-receivers.ja.md#検査の再現)で 29 組を加えた。[工程 25](guarded-slots.ja.md) で比較までに変数の値が変わる場合を加え、比較に進むときだけ必要な条件を調べた。以下の再現手順では 49 組すべてを調べる。

## 独自のストリームで比較する

```ruby
require 'fileutils'
require 'stringio'

Stat = Data.define(:blksize)
Capacity = Data.define(:to_int)

class Stream < StringIO
  attr_accessor :stat
end

left = Stream.new('hello')
left.stat = Stat.new(Capacity.new(8))
p FileUtils.compare_stream(left, StringIO.new('hello'))
```

右の入力を `'hi'`、`'hello'` とした。`blksize` が `nil`、`false`、`0`、`1`、`8` のときは両版とも順に `false`、`true`。`Capacity.new(8)` では修正前は同じ 2 結果、修正後はどちらも `NoMethodError`（`zero?`）。`Object.new` では `TypeError` から `NoMethodError` に変わった。

RBS 4.2.0 の `stdlib/fileutils/0/fileutils.rbs` は `compare_stream` の両引数を `IO` としている。ここで使った `StringIO` はその署名の対象外。`File::Stat#blksize` の宣言に反する値を実際の `File::Stat` が返したという観測ではない。

## 再現手順

[計測用 MRI のビルド](lean-flow.md#照合の再現)で用意したディレクトリを `probe` とする。`number_observations.rb` は配布時のソースと RuboCop の個別の提案を実行し、`guarded_numbers.rb` は実験の定理、両版の IBF と計測用 MRI を調べる。

```sh
(cd tool/flow_check && lake build flow-check experiments.Observation)
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
bundle exec ruby tool/cop_audit/number_observations.rb "$probe" "$checker" |
  jq -c 'select(.declared) | [.location, .step.status, .declared.proof.assume, .results]'
(cd tool/flow_check && ruby mri/guarded_numbers.rb "$probe/miniruby")
```

[宣言を減らした履歴の再検査](../tool/cop_audit/README.md#宣言を減らした履歴を再検査する)で、工程 22 の検査器を使って作った `fewer.new` から同じ指摘を取り出せる。`numeric_source` に `via`、`slot`、`pc` と `stores` がある。

```sh
for group in library discovery validation
do
  jq -s 'map(select(.cop == "Style/NumericPredicate")) |
    [length, (map(select(.declared.status == "matched")) | length),
     [.[] | select(any(.declared.proof.sites[]?; .numeric_source.via == "guarded")) |
        [.path, .location[0]]]]' "$out/compare-$group/fewer.new"
done
```
