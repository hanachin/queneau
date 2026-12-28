# 分岐を省略できる条件を Lean で調べる

この記録は固定した 3 種類のグラフを使った初期実験です。実装した比較方法と追加調査は [`guards` の検査](guard-flow.ja.md)にまとめています。

[通常の `flow` 検査](lean-flow.md)は、到達する命令が違うと修正を保留します。今回は、片側にしかない `nil` 検査について、実際に分岐する可能性を調べました。**RuboCop 本体の公式 spec で 3 組、標準ライブラリで追加の前提が必要な 7 件**が見つかりました。この実験のパターン照合は CLI の採用条件に含めていません。

## 何が分かったか

### 生成したばかりの値に対する `&.`

```ruby
{k: :v}&.count  # 修正前
{k: :v}.count   # 修正後
```

MRI 4.1 の出力は次のようになります。どちらも同じハッシュを作る命令から始まります。

```text
修正前  duphash → dup → branchnil → opt_send_without_block count → leave
修正後  duphash                 → opt_send_without_block count → leave
```

`duphash` が正常に完了するとスタックの先頭はハッシュです。`dup` は値を複製し、`branchnil` はその複製を取り出します。値が `nil` でなければジャンプせず、割り込み検査も発生しません。したがって、同じ状態から同じ `count` を呼びます。`count` が例外を投げてもこの説明は成り立ちます。

同じ形が `'2012-03-02 16:05:37'&.to_time` にもありました。`to_time` が存在するかどうかの判定は不要です。いずれも正常に生成された値が `nil` にならないことは、MRI の [命令定義](https://github.com/ruby/ruby/blob/30054fe83a/insns.def#L385-L492)、[ハッシュ](https://github.com/ruby/ruby/blob/30054fe83a/hash.c#L1799-L1802)、[文字列](https://github.com/ruby/ruby/blob/30054fe83a/string.c#L2112-L2136)の実装を根拠に置いた前提です。Lean で C 実装の正しさまでは証明していません。

### `if` を通過したローカル変数

```ruby
foo.each do |v|
  if v
    v&.bar  # 修正後は v.bar
  end
end
```

`nil` と `false` の場合はどちらも `if` の本体を通りません。それ以外の場合、分岐から呼び出しまでに同じローカル変数を読み直すだけです。モデルではすべての引数について一致しました。`if foo` と `foo&.bar` の `foo` がそれぞれメソッド呼び出しなら、2 回の戻り値が異なる可能性があります。検査はこの場合を除外します。

Ruby では行の切り替わりに外部から値を変えることもできます。この例をファイルの 1 行目から保存し、`Lint/RedundantSafeNavigation` の `InferNonNilReceiver: true` で `-A --only Lint/RedundantSafeNavigation` を実行しました。

```ruby
tp = TracePoint.new(:line) do |t|
  t.binding.local_variable_set(:v, nil) if t.path == __FILE__ && t.lineno == 7
end
tp.enable do
  [42].each do |v|
    if v
      v&.odd?
    end
  end
end
```

修正前は正常終了し、`v.odd?` に変えた後は `NoMethodError` になりました。実験の検査器はこの組にも `local` と表示しました。モデルには行イベントからのローカル変数の書き換えがありません。

### `and` を `&.` に変える場合

```ruby
s = lstat!
s and s.file?  # 修正後は s&.file?
```

| `s` | `s and s.file?` | `s&.file?` |
| --- | --- | --- |
| `nil` | 呼ばずに `nil` | 呼ばずに `nil` |
| `false` | 呼ばずに `false` | `false.file?` を呼ぶ |
| それ以外 | `s.file?` を呼ぶ | `s.file?` を呼ぶ |

[`branchunless` と `branchnil`](https://github.com/ruby/ruby/blob/30054fe83a/insns.def#L1292-L1318) が同じ分岐を選ぶ必要十分条件は、値が `false` でないことです。Lean では、これに加えて、元の命令列にある取り出しと再読み込みを省略しても呼び出しと割り込み検査が一致することを確認しました。

`lib/fileutils.rb` では `file?`、`directory?`、`symlink?`、`chardev?`、`blockdev?`、`socket?`、`pipe?` の 7 件がこの形です。調査した `lstat!` は `lstat` を呼び、`SystemCallError` を捕捉すると `nil` を返します。通常は `File::Stat` または `nil` が期待できます。ただし呼び出し側の IBF だけから、実行時のメソッド定義や戻り値の範囲は決まりません。`false` を返すメソッドに置き換えて試すと、修正前は `false`、修正後は `NoMethodError` でした。7 件はすべて保留です。

### 同じ値を使う場合ともう一度呼ぶ場合

[配布時のファイルでの追試](../tool/cop_audit/pristine_fileutils.rb)では 7 件を 1 件ずつ直し、通常のファイル、存在しないパス、`lstat!` を置き換えた場合を確認しました。`File::Stat`、`nil`、`ArgumentError` の場合は元の結果、例外および呼び出し回数が両版で一致しました。`false` では 7 件とも `false` から `NoMethodError` に変わりました。`--assume=non-false:lstat!` を指定した場合だけ 7 件を採用でき、`unobserved-repeat:lstat!` だけでは採用できませんでした。

一方、同じファイルの `stat!` では条件の評価中にも `lstat!` を呼び直します。

```ruby
lstat! and lstat!.symlink?  # 修正前の条件
lstat!&.symlink?            # 修正後の条件
```

| 試験用の `lstat!` | 修正前の `stat!` | 修正後の `stat!` |
| --- | --- | --- |
| 通常ファイルの同じ `File::Stat` を返す | 同じオブジェクトを返す。3 回呼ぶ | 同じオブジェクトを返す。2 回呼ぶ |
| 最初は通常ファイルの `File::Stat`、次は `nil` | `nil.symlink?` で `NoMethodError` | `nil` を返す |
| 毎回 `nil` | `nil` を返す。2 回呼ぶ | `nil` を返す。2 回呼ぶ |

2 行目では `false` は一度も返りません。2 回目の読み出しを観測できないという前提は、この例では成立しません。3 行目には[割り込み確認の違い](semantics.ja.md)もあります。この修正は両方の宣言を渡しても保留しました。判定を変えるための宣言と、その宣言が実行時にも成り立つ根拠は別に確認する必要があります。

## 測定結果

2026 年 12 月 26 日、MRI 4.1.0preview2（`30054fe83a`、Prism）、Lean 4.24.0 で測定しました。各入力の初版と最終版を `--lean` の条件で比較し、ソース側の条件を通過して ISeq と flow が両方不一致になった組だけを追加で調べました。

| 入力 | Unsafe | 現行の `--lean` で一致 | 追加調査 | リテラル | `if` 内のローカル変数 | `false` を除外できれば一致 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| RuboCop 1.93.0 公式 spec | 3,696 | 173 | 2,857 | 2 | 1 | 0 |
| rubocop-rspec 3.11.0 公式 spec | 107 | 0 | 105 | 0 | 0 | 0 |
| rubocop-rails 2.38.0 公式 spec | 991 | 0 | 965 | 0 | 0 | 0 |
| 標準ライブラリの保留分 | 229 | 0 | 203 | 0 | 0 | 7 |

- spec では `safe: false` の組を抽出し、同じ Cop で修正前後が同じ組の重複を除きました。拡張の数は [共通の設定で Cop を再実行した集計](extensions.ja.md)とは分母が異なります。本体で該当したのは `Lint/RedundantSafeNavigation` の spec の 87、120、1114 行の例です。
- 標準ライブラリは [`-a` 後の 347 件から既定の比較で 118 件を採用した時点](validation.md)の残りを、指摘ごとにファイル全体で比較しました。コメント 11 件、ローカル変数名 14 件、行番号 1 件は追加調査の前に保留されました。
- この検査器は変更された ISeq が 1 本で、そのグラフ全体が特定の形と一致する場合だけを数えます。同様の部分列を含む別のプログラムや、複数箇所をまとめた修正は集計に含めていません。

## 証明の範囲

[検査器と定理](../tool/flow_check/experiments/Guards.lean)は既存の IBF 読み取り、正規化、グラフ構築、[命令の実行モデル](../tool/flow_check/Machine.lean)を使います。分岐先、イベント、呼び出し情報を含む両側のグラフが一致した証拠 `Witness` を作ります。比較対象のオブジェクト表と他の ISeq は一致が必要です。最初の 2 パターンでのみ、`dup` が消えることに対応する `stack_max` の 2 から 1 への変化を許します。

`Guards.matched` は、照合したグラフの組と各規則の入口条件 `Ready` から、両方を入口から実行した観測結果の一致を導きます。対象はループのない 3 種類のグラフで、実行ステップの上限は各グラフの最長経路より大きく取っています。`dup`、`pop`、ローカル変数の読み出し、条件分岐の命令名は観測から外します。分岐時の割り込み検査とその際のスタック、メソッド呼び出し、戻り値、例外、終了状態は残します。

`Ready` の成立を自動判定する機能はありません。呼び出しなどの外部処理は同じ状態と命令に同じ結果を返すものとして扱います。行トレースによる介入、スタック容量の限界、命令位置の観測などは対象外です。実験は CLI の `flow` が要求する命令単位の一致よりも弱い条件を検討するためのものです。

## ほかの修正を保留した理由

標準ライブラリの候補と同じ形の小さな例を作り、RuboCop 1.93.0 の `-A` で各 Cop を単独で実行しました。以下は条件を外した場合の例です。標準ライブラリの当該箇所で同じ結果になるとは限りません。

- **`Style/RaiseArgs`（64 件）**。`raise E.new('msg')` から `raise E, 'msg'` への修正です。`class E < StandardError; def to_str = message; end` を定義すると、修正前は `RuntimeError`、修正後は `E` になりました。MRI の [`make_exception`](https://github.com/ruby/ruby/blob/30054fe83a/eval.c#L969-L1006) は引数が 1 個の場合に文字列への変換を試みます。
- **`Style/StringConcatenation`（30 件）**。`name = nil` のとき `'user: ' + name` は `TypeError`、`"user: #{name}"` は `"user: "` になりました。
- **`Style/SlicingWithRange`（5 件）**。`ary[i..-1]` と `ary[i..]` は、配列長 0〜64 と整数 `i` が −70〜70 の 9,165 組で同じ値を返しました。ところが `i = Object.new; def i.to_int = 1` とし、`ary = [7, 8]` にすると、修正前は `ArgumentError`、修正後は `[8]` になりました。MRI の[範囲から長さを求める処理](https://github.com/ruby/ruby/blob/30054fe83a/range.c#L1914-L1946)では終端の `nil` と `-1` が同じ扱いでも、その前の[範囲を作る処理](https://github.com/ruby/ruby/blob/30054fe83a/range.c#L51-L60)で `<=>` を呼ぶ条件が異なります。

### 特殊変数の名前を変える 22 件

`Style/SpecialGlobalVars` の保留分を指摘単位で調べると、`require 'English'` の追加を含むものは 6 件でした。残りの 16 件もまとめて同じ名前として扱えるかを調べました。

- 12 件は `$~`、`$!`、`$>` から [English が定義する別名](https://github.com/ruby/ruby/blob/30054fe83a/lib/English.rb)への置換です。単独の修正には読み込みが含まれません。`ruby --disable-gems` で `/a/ =~ "a"` を実行すると、`$~` はマッチ結果、`$LAST_MATCH_INFO` は `nil` でした。`require 'English'` の後は両方でマッチ結果を読めました。
- 4 件は `$0` から `$PROGRAM_NAME` への置換です。MRI は[初期化時に同じ保存先を使います](https://github.com/ruby/ruby/blob/30054fe83a/ruby.c#L3222-L3223)。ただし `$other = "different"; alias $PROGRAM_NAME $other` の後は `$PROGRAM_NAME` だけが `"different"` を返しました。

## 再現

リポジトリのルートで実行します。付属の 11 組では `literal` が 2 組、`local` と `requires-nonfalse` が各 1 組、該当なしが 7 組になります。入力の Ruby コードはコンパイルのみ行います。

```sh
(cd tool/flow_check && lake build flow-check)
audit=tool/flow_check/experiments/guards.rb
bundle exec ruby "$audit" tool/flow_check/experiments/guards.jsonl
```

[公式 spec](../tool/cop_audit/README.md#公式-spec-の抽出)と[保留された指摘](../tool/cop_audit/README.md#実コードで保留された指摘の抽出)の抽出結果も同じ形式で読めます。本体はプロジェクト索引を使った追加分を含めました。`out` は抽出先です。

```sh
bundle exec ruby "$audit" "$out"/{parser,index-parser}_{prism,whitequark}.jsonl
bundle exec ruby "$audit" "$out"/rspec-{prism,whitequark}.jsonl
bundle exec ruby "$audit" "$out"/rails-{prism,whitequark}.jsonl
bundle exec ruby "$audit" "$out/real.jsonl"
```
