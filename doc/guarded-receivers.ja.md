# 数値を取り出す相手を特定する

[呼び出し元で作った引数をたどる](guarded-calls.ja.md) · [分岐と数値の比較](guarded-numbers.ja.md) · [外部の型情報](type-evidence.ja.md) · [検査の再現](#検査の再現)

**`Time.strptime` ではハッシュを作ってから読むまでの間に、割り込みでその中身が変わり得る。** `FileUtils` の例ではメソッドの先頭で引数に問い合わせており、間にそのような処理が入らない。外部の情報を使うとき、どの値について、いつの情報が必要かが違う。

[前の実験](guarded-numbers.ja.md#lean-で確かめたこと)では `seconds < 0` と `s == 0` に使う値を、最後に代入した呼び出しまでたどった。今回はその呼び出しの受け手までたどった。どちらも Lean で各入口の条件からファイルの実行の一致を導いた。**条件が実際に成立するかは別に確かめる必要がある。** CLI の採否は変えていない。`number:seconds` と `number:s` のうち外せた宣言は 0 個。

## Time で読み出すのはどのキーか

[配布時の time.rb](https://github.com/ruby/ruby/blob/30054fe83a/lib/time.rb#L465-L479) から一部を抜粋した。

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

`seconds < 0` を `seconds.negative?` に変えた版と比較した。`Time.strptime` では `[]` が同じ命令で 21 回現れる。`:seconds` の読み出しだけが対象になる。ISeq 番号は両版とも 13（全 22）。番号と位置は 0 から数え、位置の単位はワード。

| 位置 | 動作 | 確かめること |
| --- | --- | --- |
| 12、15 | `_strptime` を呼び、結果を `d` に代入 | 正常に戻り値を得た時点で、真の値なら目的のキーについて必要な性質があるか |
| 17、19 | `d` が真なら 48 へ分岐 | 割り込み確認から正常に戻るとき、同じ `d` でその性質が保たれるか |
| 44、47 | `d` が偽なら `raise` を呼び、戻れば結果を捨てる | この呼び出しから 48 に進む通常復帰がないか |
| 48、50、52 | `d` と `:seconds` を積み、`[]` を呼ぶ | 実際に選ばれた受け手とキーの組で、比較に使える値か、`nil` か `false` を返すか |
| 56、81、83 | `seconds` に代入し、分岐を経て読み、比較する | [比較に進む経路で対象の数値を使う](guarded-numbers.ja.md#lean-で確かめたこと)か |

[`GuardedAccess.lean`](../tool/flow_check/experiments/GuardedAccess.lean) は両版の定数表、命令、位置と 48 に入るすべての経路を調べる。`present` と `receiver` は、呼び出しの結果についての条件を、読み出し時の状態に結び付ける。**分岐が真であることだけでは読み出し時の保証にならない。**

- 生成と代入の直後に読むなら、戻った時点での性質をそのまま使える。
- `branchif` で読み出しへ飛ぶ場合、割り込み確認から戻った状態に条件が付く。`on_resume` が同じ受け手とその性質の両方を要求する。割り込みで例外が出て戻らないときには要求しない。`branchunless` が飛ばずにそのまま読み出しへ進む場合には、この位置での割り込み確認はない。
- もう一つの入口につながる `send` と `pop` があれば、その呼び出しの正常復帰を除外する条件が付く。`raise` という名前から推論しない。`returned` は実際にそこから通常復帰すると、今回の十分条件が成立しないことを示す。
- 生成した値と読み出し時の性質の関係は外部から与える。ハッシュ全体の不変性を要求しない。`[]` の呼び出し方が変わる場合や、同じオブジェクトを別の経路で変更する場合も、この関係が必要になる。

`Access.file` はこの条件を [`Agreement`](semantics.ja.md) に接続する。外部の処理が標準の `Date._strptime` や `Hash#[]` を呼ぶこと、時刻の値が整数や有理数になることを、名前から決める箇所はない。実際に `%Q` で `Rational` が得られる例は[前の測定](guarded-numbers.ja.md#time-の場合)にある。

### 割り込みを入れた結果

[計測用 MRI の例](../tool/flow_check/mri/guarded_access.rb)では、`d = st.lookup` の後と `x = d[:seconds]` の前に次の 4 種類の処理を置いた。`x` が偽なら `nil` を返し、真なら修正前は `x < 0`、修正後は `x.negative?` を実行する。両版でそれぞれ Lean に渡したものと同じバイナリを実行した。

| `d` を調べる処理 | `d` が真のときの最初の分岐の割り込み確認 | `d` が `nil` のとき |
| --- | --- | --- |
| `raise("empty") unless d` | 読み出し前 | `RuntimeError`。`raise` を通常復帰させると `nil[:seconds]` を呼んだ |
| `return nil unless d` | 読み出し前 | `nil` を返した |
| `st.warn unless d` | 読み出し前 | `warn` が戻って `nil[:seconds]` を呼んだ |
| `if d` の本体で読む | 読み出し後 | `nil` を返した |

初期値を `{seconds: -1}` とし、最初の分岐の割り込み確認から戻るときに値を変えた。`Tick` は `< 0` に `true` を返し、`negative?` は定義していない。介入は計測用フックが別のローカル変数を書き換える際に `TracePoint` で行った。

| 書き換える場所 | 読み出し前に介入した 3 例 | 読み出し後に介入した 1 例 |
| --- | --- | --- |
| 別のローカル変数だけ、または `:zone` も変更 | 両版とも `true` | 両版とも `true` |
| 同じハッシュの `:seconds` に `Tick` を代入 | `true` → `NoMethodError` | 両版とも `true` |
| `d` を `:seconds` が `Tick` の別のハッシュに変更 | `true` → `NoMethodError` | 両版とも `true` |

4 種類 × 両版 × 8 条件で 64 回。割り込みから戻らず `Interrupt` を送出した場合にも `[]` の実行の有無、例外と割り込み確認の順序を照合した。`nil[:seconds]` の例では両版とも `NoMethodError`（`[]`）だった。これは「通常復帰しない」という条件の反例。修正前後の動作の差が出たのは上の表の 6 組。

## FileUtils ではどの引数を読むか

[`fu_blksize`](https://github.com/ruby/ruby/blob/30054fe83a/lib/fileutils.rb#L2078-L2083) の `s == 0` を `s.zero?` に変えた。ISeq 番号 108（全 209）の最初の 2 命令は `getlocal_WC_0` と `send blksize`。最初の命令が読むスロットは 1。`s` はスロット 0。ローカル変数の表は引数の順と逆なので、スロット 1 が先頭の引数 `st` に当たる。

[`GuardedArguments.lean`](../tool/flow_check/experiments/GuardedArguments.lean) では両版で必須の位置引数の番号、送るメソッド名、実引数が 0 個であることを検査する。

1. `at_zero` と `actual` は、開始位置へ戻る経路やハンドラからの進入を除き、`blksize` を呼び出す直前には初期状態のスタックに `st` 一つを積んだだけだと示す。
2. `bound` と `prepared` は、呼び出し先が決まり、引数の割り当てに成功した場合に、その値が呼び出し元の何番目の実引数かを示す。ブロックでは値を分解してから引数に割り当てる場合があるため、同じスロット番号でもこの証明を使わない。
3. `from_call` と `sufficient` は、この値への呼び出しが引数割り当て後の状態で正常に戻ったとき、戻り値が整数か `nil` なら数値についての条件を満たせると示す。`Argument.file` は各入口の条件から `Agreement` を導く。`st` をその後も保つという条件は要らない。

`st` が `File::Stat` かどうか、`blksize` が期待するメソッドに解決されるかは未確認。[独自のストリームで差が出る](guarded-numbers.ja.md#独自のストリームで比較する)。工程 23 では `Time` と `FileUtils` に共通して、対象の数値のスロットを外部から変更しない `Local.Private`、外部操作の扱いに関する `Scope.Opaque`、比較と述語の振る舞いに関する `Source.Standard` が残る。

[工程 25](guarded-slots.ja.md) では `Access.file` と呼び出し元を扱う `Forward.whole` で、変数を変更しても比較に必要な性質が保たれる場合まで扱った。以下の表と内訳は工程 23 の記録。

## 検査の再現

[計測用 MRI](lean-flow.md#照合の再現)のディレクトリを `probe` に指定する。2026 年 12 月 30 日、MRI 4.1.0preview2（`30054fe83a`、Linux x86_64）、Lean 4.24.0 で確認した。基準は [`220a7af`](https://github.com/hanachin/queneau/commit/220a7af0eb734dddd33a39b98e6516cce19e4dcd)。

```sh
(cd tool/flow_check && lake build flow-check experiments.Observation)
(cd tool/flow_check && ruby mri/guarded_numbers.rb "$probe/miniruby")
# 工程 23 では 49 guarded number pairs, 168 predicate, 64 receiver runs
# 工程 25 では 49 guarded number pairs, 196 predicate, 64 receiver runs, 132 Time calls
```

[49 組のテスト](../tool/flow_check/experiments/GuardedNumberTests.lean)は前の 20 組に[受け手の経路 15 組](../tool/flow_check/mri/guarded_number_fixtures.rb)と[引数の例 14 組](../tool/flow_check/mri/guarded_argument_fixtures.rb)を加えた。以下の二つの検査では前の例も一部再利用した。**件数は十分条件を取り出せた組数で、採用した修正数ではない。**

| 検査 | 対象 | 条件を得た | 保留 |
| --- | ---: | ---: | --- |
| 生成元と `:seconds` をたどる | 22 | 9（直後 4、分岐あり 5） | キー 2、受け手 2、途中の書き込みや別の分岐など 9 |
| メソッド引数をたどる | 16 | 6 | 先行処理、代入、引数の形、ブロックなど 10 |

各組ごとに求めるメソッドとキーまたは引数番号を指定した。条件を得た組は要求するメソッド、キー、引数番号のいずれか一つを誤らせるとすべて保留になった。生成元が別の呼び出しで上書きされた場合は、最後に代入した呼び出しに条件が付く。

検査は [`guarded_numbers.rb`](../tool/flow_check/mri/guarded_numbers.rb) が一時ディレクトリに実験用モジュールをビルドして行う。三つのモジュールの主要な定理と定義 35 件で `#print axioms` を実行した。依存先は `propext`、`Classical.choice`、`Quot.sound` の範囲だった。
