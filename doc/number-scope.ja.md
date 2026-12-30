# 数値の前提を一つのブロック引数に限定する

[工程 17](plan.ja.md#17-一つのブロック引数にだけ前提を許す) · [名前の重複を調べた結果](named-evidence.ja.md) · [数値の比較](assumption-laws.ja.md) · [ファイル単位の指定](file-numbers.ja.md) · [別の修正と一緒に検証した結果](number-validation.ja.md#複数の-cop-を一緒に使う)

`number:i` は、別のファイルの `i` にも適用される。`block-number` は、受け手と呼び出しを指定して、ブロックの仮引数を一つだけ選ぶ。`each_with_index` が毎回数値を渡すことや、そのメソッドが実行時にどの実装を呼ぶかは、命令からは分からない。

## 修正を選ぶ

MRI 4.1.0preview2 の配布時の `lib/open3.rb` と `lib/pp.rb` に、どちらも `i == 0` を `i.zero?` に変える指摘がある。[PP のプリンターを変えた例](stdlib-observations.ja.md#二つのブロックが同じ引数名を使う場合)では、`i` は添字として使えるが `zero?` を持っていない。次のコマンドでは Open3 の修正だけが通る。

```sh
queneau --lean --sources=iseq,flow,guards --preview --explain \
  --only Style/NumericPredicate \
  --assume=numeric-predicates,block-number:lib/open3.rb:pipeline_run:cmds.each_with_index:2:i \
  lib/open3.rb lib/pp.rb
```

| `numeric-predicates` と一緒に指定した前提 | `open3.rb` 1365 行 | `pp.rb` 648 行 |
| --- | --- | --- |
| なし | 保留 | 保留 |
| `sync-yield:each_with_index,yield-truthy:each_with_index:i` | 保留 | 保留 |
| `number:i` | 採用 | 採用 |
| `block-number:lib/open3.rb:pipeline_run:cmds.each_with_index:2:i` | 採用 | 保留 |

`block-number:PATH:METHOD:LOCAL.CALL:POSITION:NAME` は、対象の相対パス、その中のメソッド、受け手のローカル変数と呼び出すメソッド、引数の位置（1 始まり）、仮引数名の順に書く。パスは英数字と `_`、`.`、`+`、`-` を含む要素を `/` でつなぐ。`.` と `..` だけの要素は使えない。`number:i` と同じ名前を同時に指定するとエラーになる。

- 対象は、定義が一つのメソッドで、同じ呼び出し名でブロックを直接渡す箇所が一つのとき。ブロック以外の引数がない通常の呼び出しに限る。入れ子のブロックからの呼び出しや、省略可能な仮引数は対象外。
- 数値の前提は、ブロックの引数を束縛した**後**の値について、呼ばれるたびに必要になる。`Binding`、外部のコールバック、割り込みなどで対象のスロットを外から書き換えないことも必要。`numeric-predicates` は比較と述語の結果や作用に関する前提として残る。
- 直接の再代入や内側のブロックからの書き込みが見つかると、許可を使わない。内側から同じ番号の別のスロットに書くときも保留し得る。比較する値を同じブロック内の `getlocal_WC_0` 一つで読み、続いてゼロと比較する場合が対象。割り込み確認の省略と同時には使わない。

## 命令と照合する範囲

Ruby は入力のパスと前提を受け取り、Prism で両版をコンパイルして IBF を渡す。Lean は各版のパスと定義、受け手の読み出し、子 ISeq を参照する `send`、親子関係、仮引数の順序、スロットの名前と使用箇所を検査する。行番号や Ruby が表示したブロック名には依存しない。

この例の [`--explain`](explain.ja.md) は、ISeq 15 の PC 54 でブロックを渡し、ISeq 22 の PC 47 でスロット 2 を読むことを示す。`proof.sites[].block_number` の `call_pc` と `read_pc` はそれぞれ `[54,54]` と `[47,47]`。`argument: 1` は 0 始まりの第 2 引数。`assumes` に `numeric-on-every-entry` と `private-slot` が残る。

| 検証すること | Lean の定理 |
| --- | --- |
| 同じ宣言の文字列に対応するブロックとスロット、両版の呼び出し位置が一意 | [`NumberScope.checked`、`exclusive`](../tool/flow_check/NumberScope.lean) |
| 各経路が指定した値を読み、その読み出しに入口の条件を使える | [`NumberEvidence.at_read`、`sound`](../tool/flow_check/NumberEvidence.lean)、[`Local.slot`](../tool/flow_check/BodyParameters.lean) |
| 元の指定で許可されない各変更に両版で確認した根拠があり、ファイルの入口から結果が対応する | [`NumberAdmission.required`、`dispatch_sound`、`binary`](../tool/flow_check/NumberAdmission.lean) |

候補の列挙に限って `number:i` 相当の名前を使う。その候補を採用する前に、全変更箇所について元の宣言で許可されるか、該当箇所で両版の照合に成功したかを検査する。先に別のブロックで同じ名前を見つけても許可を持ち越さない。新しい規則は対象の ISeq での呼び出しを既存の実行モデルの外部操作として扱う。証明はそのモデルの下での正常終了、例外、発散、ローカル変数、作用、割り込み確認を含む。MRI 自体や外部操作の実装は証明の外にある。

## 再検査

2026 年 12 月 29 日。[工程 16](named-evidence.ja.md) と同じ入力と設定で、既存の指定を変えない場合と、60 個の指定の `number:i` を上の `block-number` に置き換える場合を分けた。

- [配布時の 3,177 件](pristine-results.ja.md)、[`-a` 後の 347 件と公式 spec 延べ 20,225 組](delivery-results.ja.md)、標準ライブラリの Unsafe 349 件と調査用 gem 678 件の既存の指定では、指摘ごとの採否と表示した根拠に変化はなかった。
- 指定を狭めた場合、349 件で 257 件から 256 件に変わった。保留に戻ったのは PP の 1 件。Open3 の 1 件は限定した宣言で通った。678 件はどちらも 64 件。前提を外した実績には含めない。

比較の基準は [`230ddc3`](https://github.com/hanachin/queneau/commit/230ddc3bc422c0b8c2c80b058b0c663d31d4631b) の検査器。既存の指定での測定時間は配布時 584.4 秒、`-a` 後 220.1 秒、公式 spec は本体 163.2 秒、Rails 33.7 秒、RSpec 18.2 秒、Unsafe 349 件と 678 件は 211.7 秒、74.0 秒。限定した宣言では 213.6 秒、63.2 秒。複数の測定を並行して実行した。

[CLI の固定例](../test/lean_numbers_check.rb)では、引数順、再代入、片側だけの変更、同名の別のブロック、過去の判定の流用を試した。`--commit=cop` と `--commit=all` は同じツリーになり、対応する `--verify` で再検証できた。許可を外す、許可先を変える、もう一つの同名の引数も直すと検証に失敗した。

[計測用 MRI](../tool/flow_check/mri/number_inputs.rb)には、実際に実行した両版の IBF を渡した。正常、2 回目の例外、分岐・ブロック・メソッド・例外処理中に割り込む 7 通りの計 9 組で、読み出した値、作用の順序、`ensure`、結果、割り込み確認が対応した。別に **2 回目だけ `nil`** を渡すと、`nil == 0` は `false` だが、`nil.zero?` は `NoMethodError` を送出した。これは同じスロットに対する前提そのものが崩れた例。

```sh
(cd tool/flow_check && lake build flow-check site-inventory)
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
bundle exec ruby test/lean_numbers_check.rb
bundle exec ruby tool/cop_audit/pristine_names.rb "$mri" "$checker"
ruby tool/flow_check/mri/number_inputs.rb "$probe/miniruby"
```

`mri` は MRI 4.1.0preview2 の展開先、`probe` は[計測用ビルド](lean-flow.md#照合の再現)のディレクトリ。[指摘ごとの比較](../tool/cop_audit/README.md#名前付きの前提と値の出所を調べる)では `named` の `number:i` だけを置き換え、同じ入力から `snapshot.rb record` を取り直す。
