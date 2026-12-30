# 標準ライブラリで保留した 229 件に必要な前提

[`rubocop -a` 後の Unsafe 347 件](validation.md#rubocop--a-後に取り込めた--a-の修正)のうち、Queneau の既定で 118 件を採用し、26 Cop、21 ファイルの 229 件が残りました。`--assume=string-conversion` で増えたのは 0 件です。

**件数が最も多いのは例外の生成方法を変える 64 件です。** うち 36 件は組み込みの例外クラス、28 件は `Resolv` の例外クラスを使います。**すでに Lean で条件付きの一致を確認できるのは別の 7 件です。** いずれも `FileUtils` の同じメソッドの戻り値に関する条件で説明できます。

[実装後の測定](assumption-laws.ja.md)では、選んだ前提に応じて 48 件または 104 件を追加で採用しました。[残る 125 件の再調査](after-laws.ja.md)には、文字列のエンコーディングや定数の凍結を含む[実行時の観測](stdlib-observations.ja.md)があります。

以下は実装前に公理の候補を選ぶために行った調査です。公理は実行環境について利用者が認める前提です。正しい対象に当てはめたことや、変更の前後でほかの処理が変わらないことは、検査器の側で確かめる必要があります。

## 前提を足したときの規模

[全指摘の分類](held-assumptions.csv)に沿って、実験用のコピーに RuboCop の修正を 1 件ずつ適用しました。毎回、直前の版から提案を作り直し、Prism でファイル全体をコンパイルしました。段階ごとに全 Cop で再集計しています。

「適用」は実験で選んだ修正数です。「合計」はその全件に前提が成立し、検査器が対応できたと仮定したときの見積もりです。証明に成功した件数は別に記します。

| 追加する前提の範囲 | 追加 | 累計適用 | 既定 118 件を含む合計 / 347 | 再検査で残った Unsafe |
| --- | ---: | ---: | ---: | ---: |
| 既定の比較のみ | 0 | 0 | 118（34.0%） | 229 |
| 通常の例外生成と `raise` | 64 | 64 | 182（52.4%） | 165 |
| `FileUtils::Entry_#lstat!` が `false` を返さない | 7 | 71 | 189（54.5%） | 158 |
| `$0` の別名 4 件、Hash の別名 3 件、末尾までの切り出し 5 件 | 12 | 83 | 201（57.9%） | 146 |
| 数値と 0 の比較。数値が左辺にあるものに限定 | 18 | 101 | 219（63.1%） | 127 |
| 文字列リテラルから始まる連結。匿名クラスの例を除外 | 14 | 115 | 233（67.1%） | 113 |
| 0 が左辺にある比較 1 件、動的な文字列から始まる連結 15 件 | 16 | 131 | 249（71.8%） | 96 |
| `English` で定義される別名が使用時にすでに有効 | 12 | 143 | 261（75.2%） | 84 |
| さらに `require 'English'` の実行自体が観測に影響しない | 6 | 149 | 267（76.9%） | 78 |

- 例外生成とメッセージの連結は `resolv.rb` の 7 行で入れ子になっていました。先に `raise` を変更しても、内側の連結 7 件を続けて修正できました。
- `size > 0` を `size.positive?` にすると `!empty?` への提案が消えます。`0 < off` を `off.positive?` にすると `off > 0` への提案も消えます。このため、149 件の適用で指摘は 151 件減りました。別途、不要な括弧を指摘する Safe が 4 件発生しました。
- 各行は前の行を含みます。最後の 2 行は読み込み順を管理できる環境の試算です。通常のライブラリ利用で自動的に成立する条件とは限りません。

## 例外を生成して送出する 64 件

```ruby
raise ArgumentError.new(message)
raise ArgumentError, message
```

メッセージを渡す形が 62 件、`raise NotImplementedError.new` から `raise NotImplementedError` に変わる形が 2 件です。`resolv.rb` に 56 件、`time.rb` と `open-uri.rb` に各 4 件ありました。

| ソース中のクラス名 | 件数 |
| --- | ---: |
| `ArgumentError` | 33 |
| `StandardError` | 1 |
| `NotImplementedError` | 2 |
| `DecodeError` | 12 |
| `ResolvError` | 11 |
| `RequestError` | 2 |
| `Config::NXDomain`、`Config::OtherResolvError`、`EncodeError` | 各 1 |

### 必要な約束

MRI の [`make_exception`](https://github.com/ruby/ruby/blob/30054fe83a/eval.c#L969-L1006) は、引数 1 個のときに文字列への変換を試みます。変換されなければ、元のコードは生成済みの例外に `exception()` を呼び、修正後はクラスに `exception(message)` または `exception()` を呼びます。

- 呼び出し先が標準の `Kernel#raise` で、対象の定数は想定した例外クラスを指す。メッセージの評価をまたいでも必要なメソッド定義が保たれる。
- `E.new` と [`E.exception`](https://github.com/ruby/ruby/blob/30054fe83a/error.c#L3778) は同じ引数から同じように例外を生成する。[例外インスタンスの `exception()`](https://github.com/ruby/ruby/blob/30054fe83a/error.c#L1579-L1585) は副作用なく自身を返す。
- `raise` が引数 1 個で受け取るインスタンスと、引数なしの形で渡すクラスに対し、`to_str` の探索や呼び出しが変換や副作用を起こさない。インスタンスに `to_str` を定義すると [`RuntimeError` と `E` に分かれる例](guard-laws.ja.md#ほかの修正を保留した理由)があります。
- 呼び出しの増減を `TracePoint` や呼び出しスタックから観測しない。生成処理が参照する呼び出し元の差、位置情報、資源の枯渇も対象外とする。

`message` が常に文字列だという前提だけでは、上記の呼び出し先や効果は決まりません。一方、`message` の計算自体に副作用があっても、同じ順序で 1 回評価したことを検査できれば、計算全体に副作用がないと仮定する必要はありません。

### 確認した範囲

1. [診断用の比較](../tool/cop_audit/raise_args.rb)で Prism の呼び出しを読み、定数と引数のソース、呼び出しの外側のバイト列を照合しました。`specialized_instruction: false` でコンパイルして、位置に由来するメタデータを除き、ラベルを出現順に対応させました。ファイル全体の `ISeq#to_a` で、`new` の削除と直後の `raise` の引数の対応だけで **64 件すべて** が一致しました。同じブロックが呼び出し側と例外処理表の両方に現れる場合は、両方の差を照合しています。
2. この版の MRI で 9 クラスの `new`、クラス側の `exception`、インスタンス側の `exception`、`initialize` の定義元はそれぞれ `Class`、`Exception` の特異クラス、`Exception`、`Exception` でした。メッセージありの 8 クラスに通常の文字列、凍結した日本語、バイナリ文字列、`nil` を渡し、引数なしの 1 クラスも含めて、外側の例外の有無を変えた 66 通りで比較しました。例外クラス、メッセージの値・エンコーディング・凍結状態・引数との同一性、`cause`、バックトレースのラベルが一致しました。
3. 64 件をまとめて適用する前後で、Ruby 同梱の `test_time.rb`、`resolv/test_addr.rb`、`resolv/test_resource.rb`、`resolv/test_svcb_https.rb` と `open-uri/test_open-uri.rb` の引数に関する 4 テストを実行しました。両方とも計 88 テストで失敗・エラーは 0 件でした。

この比較は Ruby の `==` で照合した診断です。通常の MRI が生成する `opt_new` と分岐、IBF の参照番号のずれ、呼び出しや例外の意味は証明していません。通常の IBF では 64 件とも最初に異なる本体の組を現行の直線的な命令の検査で扱えませんでした。公理を登録するだけで 64 件が通る段階にはありません。

## 条件付きで証明できた 7 件

```ruby
s = lstat!
s and s.file?   # 修正後は s&.file?
```

`s` が `nil` なら両方とも `nil` です。`false` なら元は `false` を返し、修正後は `false.file?` を呼びます。必要なのは **正常に返るときに `false` にならない** ことだけです。`nil` や例外は許せます。

`FileUtils::Entry_#lstat!` は `lstat` の結果を返し、`SystemCallError` を捕捉すると `nil` を返します。通常の `File.stat`、`File.lstat` とキャッシュを使う限り、期待する値は `File::Stat` または `nil` です。同名のメソッドすべてにこの性質を求める必要はありません。

[Lean の診断](../tool/flow_check/CallContracts.lean)は `file?`、`directory?`、`symlink?`、`chardev?`、`blockdev?`、`socket?`、`pipe?` の 7 件で上の条件を見つけました。元のファイルから 1 件ずつ比較した場合も、直前の修正を反映しながら 7 回比較した場合も同じでした。[実行モデル](guard-flow.ja.md)の下での条件付きの結論です。暗黙のレシーバーがこのクラスであることや前提の成立を検出する検査はありません。

残る `Style/SafeNavigation` の 14 件では、メソッドや `[]` の読み直し 6 件、インスタンス変数の読み直し 4 件、別のローカル変数 4 件を区別しました。たとえば `lstat! && lstat!.symlink?` は呼び出しが 1 回減ります。戻り値の条件に加えて、消える 2 回目の呼び出しが同じ値を返し、例外や副作用を起こさないという根拠が要ります。

## ほかの公理候補

### 別名と範囲指定

- **`$0` と `$PROGRAM_NAME` の 4 件**。MRI の初期状態で同じ保存先を参照し、実行時まで別名の付け直しがないことを仮定します。[特殊変数 22 件の内訳](guard-laws.ja.md#特殊変数の名前を変える-22-件)で残る 18 件には `English` が必要です。12 件は指摘単位の修正に読み込みが含まれず、6 件は読み込みも追加します。後者では別名の有効性に加えて、追加の `require` の例外、フック、`$LOADED_FEATURES` などへの影響も考慮します。
- **`has_key?` と `key?` の 3 件**。`open-uri.rb` の `options` に対する呼び出しです。MRI で `Hash.instance_method(:has_key?) == Hash.instance_method(:key?)` は真です。両方がその実装に解決され、呼び出したメソッド名の違いを観測しないことが条件です。
- **`x[i..-1]` と `x[i..]` の 5 件**。通常の配列または文字列、組み込みの範囲生成と切り出し、通常の整数の開始位置を仮定します。配列、ASCII と日本語の UTF-8 文字列、バイナリ文字列について、長さ 0〜64、開始位置 −70〜70 の計 36,660 組で結果が一致しました。独自の `to_int` を持つ値には[範囲生成時に差が出る例](guard-laws.ja.md#ほかの修正を保留した理由)があります。

### 数値の比較 21 件

`x == 0`、`x > 0`、`x < 0` をそれぞれ `zero?`、`positive?`、`negative?` に変えるときは、両方が同じ真偽値を返し、例外や副作用も一致するという約束が必要です。通常の Integer、Float、Rational から、巨大な整数、負のゼロ、NaN、無限大を含む 14 値を取り、左右を逆にした不等式も含む 70 比較で一致しました。

- 18 件は左辺の値がこの数値の性質を満たせば候補になります。たとえば `size > 0` で、メソッド名だけから `size` の戻り値を推定することはできません。
- `time.rb` の `0 < off` は比較の向きも変わるため、`0 < off` と `off > 0` の対応をさらに要求します。
- `timeout.rb` の `0 > sec` と `fileutils.rb` の `casecmp(...) == 0` は次節の理由で除外しました。[後の検査](timeout-comparison.ja.md#前提が崩れた例)では、`sec` が整数という宣言を使った場合と、その前提を満たさない入力とを分けて調べました。

### 文字列連結 30 件

全 30 件で、Prism から抽出した連結の各項と補間の各部分を順に並べ、リテラルのエスケープを解いた値と式のソースを照合できました。必要な前提は、各項が通常の文字列で、`+` と補間でバイト列、エンコーディング、凍結状態、例外が一致し、評価中の変更や中間結果の有無を観測しないことです。`to_s` が文字列を返すという約束だけでは不足します。

- 15 件はリテラルから始まります。うち 1 件は `PP` で実際に差が出たので外し、14 件を選びました。
- 残り 15 件は動的な式から始まります。ASCII のみのバイナリ文字列でも、後ろに UTF-8 のリテラルをつなぐと結果のエンコーディングが変わる場合があります。各項が通常の UTF-8 文字列であると確認できる場合などに限定が必要です。

```ruby
s = "abc".b
(s + "/").encoding # ASCII-8BIT
"#{s}/".encoding   # UTF-8
```

空文字、ASCII、日本語、バイナリ、US-ASCII、EUC-JP、UTF-16LE を含む 9 入力で、`"ab" + s` と `"ab" + s + "cd"` は補間と各 9 入力で一致し、`s + "ab"` と `s + "ab" + s` は各 6 入力で一致しました。エンコーディング非互換の例外はクラスとメッセージを比較しました。これらは代表入力でのテストで、各箇所で実行時に流れてくる値についての証明はありません。

## 適用から外した 80 件

### 実際のファイルで結果が変わった例

保留した指摘を 1 件だけ適用したファイルと適用前のファイルを、それぞれ別の Ruby プロセスで読み込みました。行番号は `-a` と既定の Queneau を適用した後のものです。

| 場所と入力 | 修正前 | 修正後 |
| --- | --- | --- |
| `pp.rb:223` で `out = +""` とし、`PP.new(out).object_group(Class.new.new) {}` を実行 | 匿名クラスの `name` が `nil` なので `'#<' + nil` で `TypeError` | 補間され、`out` は `"#<>"` |
| `resolv.rb:809` で `Resolv::DNS::Requester::UnconnectedUDP.new.lazy_initialize` を実行 | 初期化したオブジェクトを返す | 可変長引数から作った配列への `each_key` で `NoMethodError` |
| `timeout.rb:283` で `Timeout.timeout(Complex(1, 2)) { 0 }` を実行 | `NoMethodError` のメソッド名が `>` | 同じ例外クラスでメソッド名が `negative?` |

最後の例は通常の待ち時間の指定範囲を外した入力です。`Numeric` の全インスタンスを一括で対象にすると、例外の違いを見落とします。

`fileutils.rb:2491` には `File.expand_path(...).casecmp(...) == 0` もあります。`File.expand_path("é").casecmp(File.expand_path("\xff".b))` はこの環境で `nil` を返しました。`nil == 0` は `false` で、`nil.zero?` は例外です。当該行は `File::FNM_SYSCASE.nonzero?` の分岐内で、この Linux 環境では分岐に入らないため、式を取り出して調べました。

### 残りの分類

| 件数 | 修正の内容 | 追加で確かめること |
| ---: | --- | --- |
| 14 | `SafeNavigation` の残り | 値が `false` にならないこと、読み直しの安定性、例外と副作用 |
| 11 | `MutableConstant` | 凍結後の更新と `frozen?` の観測。`WARNED` や `RequestID` には実際に書き込みがある |
| 10 | `AccessModifierDeclarations` | 定義の移動、可視性、フックとコメント。うち 7 件はコメント比較で保留 |
| 8 | `YodaCondition` の 6 件、`ClassEqualityComparison` と `InverseMethods` の各 1 件 | 左右の評価順、文字列・数値・クラスの比較の対称性、クラス判定、時刻の順序 |
| 8 | `SymbolProc` の 6 件、`HashEachMethods` の残り 2 件 | yield の引数個数と順序、メソッドの可視性、ブロックの観測、Hash の実装とローカル変数表 |
| 5 | `Loop` と `InfiniteLoop` | `Kernel#loop` の `StopIteration` 捕捉とブロックスコープ |
| 4 | `CommentedKeyword` と `FrozenStringLiteralComment` | コメント本文の保持と文字列の凍結。どちらも既存の比較で保留 |
| 3 | `RedundantInterpolation` | 補間で作る文字列と明示的な `to_s` の参照、凍結状態、サブクラスの違い |
| 3 | `GlobalStdStream` | 標準入出力が差し替えられていないこと |
| 3 | 同じ式の別提案 | 数値判定への変更と重なる `YodaCondition` 2 件と `ZeroLengthPredicate` 1 件。足し合わせない |
| 2 | `IdenticalConditionalBranches` | [2 件を一括で比較すると合流先を共有できた例](control-flow.md)。割り込み確認の扱いが残る |
| 2 | `ClassAndModuleChildren` | 字句的な定数探索とモジュールの再オープン |
| 1 | `RedundantSafeNavigation` | スケジューラーが `nil` のときの `respond_to?` が副作用なく偽になり、分岐だけが結果を使うこと |
| 1 | `CaseLikeIf` | `match?` と `case` による正規表現のマッチ情報の違い |
| 1 | `InheritException` | `StandardError` に変えると、引数のない `rescue` の捕捉範囲に入る |
| **76** | **上の実行例 3 件と `casecmp` 1 件を除いた合計** | |

最後の段階で残った指摘数は 78 件です。元の 80 件のうち、同じ式の別提案 2 件は数値判定の修正で消え、`Timeout` の別提案 1 件は残りました。

## 再現手順

MRI 4.1.0preview2（`30054fe83a`、Prism 2.1.0）、RuboCop 1.93.0、Lean 4.24.0 で測定しました。[35 ファイルでの計測方法](validation.md#計測方法)に従い `rubocop -a`、既定の Queneau を実行したコピーを使いました。`erb.rb`、`mkmf.rb`、`securerandom.rb` は元の計測と同じく対象外です。

`root` は Queneau のルート、`sample` はそのコピーの `lib` と `.rubocop.yml` がある場所、`out` は別の空の出力先です。いずれも絶対パスです。

```sh
cd "$root"
export BUNDLE_GEMFILE="$root/Gemfile"
(cd tool/flow_check && lake build flow-check call-contracts)
tool="$root/tool/cop_audit"
(
  cd "$sample" || exit 1
  bundle exec "$root/exe/queneau" --preview > "$out/preview.jsonl"
  bundle exec ruby "$tool/remaining.rb" "$out/preview.jsonl" > "$out/real.jsonl"
  bundle exec ruby "$tool/held_scenarios.rb" "$out/real.jsonl" \
    > "$out/steps.jsonl" 2> "$out/counts.jsonl"
)
bundle exec ruby "$tool/raise_args.rb" "$out/real.jsonl" > "$out/raises.jsonl"
bundle exec ruby "$tool/assumptions.rb" "$out/real.jsonl" > "$out/defaults.jsonl"
audit=tool/flow_check/experiments/contracts.rb
bundle exec ruby "$audit" "$out/real.jsonl" > "$out/individual.jsonl"
jq -c 'select(.group == "lstat")' "$out/steps.jsonl" > "$out/lstat.jsonl"
bundle exec ruby "$audit" "$out/lstat.jsonl" > "$out/sequence.jsonl"
```

[再適用用のスクリプト](../tool/cop_audit/held_scenarios.rb)では、この測定のファイル、行、列、Cop と [CSV](held-assumptions.csv) の順序が一致することを確認します。CSV は手作業の分類で、製品の採用判定からは参照しません。`steps.jsonl` は各手順の前後、`counts.jsonl` は各段階の再集計です。`individual.jsonl` と `sequence.jsonl` の `contract` が Lean の求めた条件です。
