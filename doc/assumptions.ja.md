# Ruby の慣習を前提にした検証

`foo.to_s&.strip` を `foo.to_s.strip` にするのに、`to_s` の実装を知る必要はあるでしょうか。

`to_s` が正常に返るときに文字列を返すなら、`&.` が呼び出しを省くことはありません。もっと弱い「正常に返るときに `nil` を返さない」でも十分です。`to_s` がログを書いたり例外を投げたりしても、前後とも同じ場所で 1 回呼ぶので、その効果を残せます。

一方、`'hello'.to_s` を `'hello'` にする修正では呼び出しが消えます。[`to_s` が大文字の文字列を返す例](safe-autocorrection.ja.md#refinements-と-to_s)は「文字列を返す」という約束を守っています。それでも出力が変わります。**同じ約束が、ある修正には十分でも、別の修正には足りません。**

[例外生成、戻り値、数値判定、文字列連結の指定と実測結果](assumption-laws.ja.md)も記録しています。

## string-conversion

```sh
queneau --assume=string-conversion --diff
queneau --assume=string-conversion --verify
```

このオプションは引数、キーワード、ブロックのない `x.to_s` について二つの性質を仮定します。既定の判定は変えず、通常の比較で一致しなかった場合に限り、Lean 4 による証明を追加します。

- **戻り値**。正常に返れば `String` です。`foo.to_s&.strip` は `foo.to_s.strip` にできます。両側で同じ呼び出しが残り、例外と副作用も残ります。
- **同一性と副作用**。レシーバーがサブクラスを含まない通常の `String` なら、`to_s` は例外を投げず、状態を変更せず、レシーバー自身を返します。`'abc'.to_s` と `'abc'&.to_s` を `'abc'` にできます。呼び出し自体を `TracePoint` で観測する用途は対象外です。

`x.to_s` を `x` に変えるには、`x` が通常の `String` だと分かる必要があります。現在はリテラルを生成した直後に限ります。`x.to_s.to_s` の最初の戻り値は `String` のサブクラスかもしれないため、二度目の変換を保留します。[サブクラスで参照と凍結状態が変わる例](string-effects.ja.md#明示的な-to_s-の削除)があります。

ファイル内に `using` の直接の呼び出しがあると、どのメソッドが refinement で変わるか分からないため、この前提に頼る修正を保留します。`:using` というシンボルがあるだけなら対象外です。外部での再定義や動的な呼び出しまで検出して前提の成立を証明する機能はありません。

`--assume` は Cop を有効化しません。比較対象に Prism といずれかの命令列の比較（`iseq`、`flow`、`guards`）が必要です。命令ごとの情報を保持する `--compare=node-ids`、`--compare=trace-events` とは併用できません。

`--lean` との併用時も、指定した通常の検査を先に試します。追加検査はローカル変数名と `__LINE__` の値を保持し、コメントや指定された警告の条件を緩めません。初回のビルドと必要な環境は[通常の Lean 検査](lean-flow.md#cli-での検査)と共通です。

JSON Lines の `assume` に指定した前提、`matched_by` に最後に一致した検査が出ます。この前提だけで一致した場合は `prism_conversion_guards` または `prism_string_conversion` です。コミットには `Assumptions: string-conversion` と記録します。`--verify` はその行を読み込まず、実行時に指定された条件で判定し直します。

### 判定の範囲

`prism_conversion_guards` は[変更のある命令列全体を検査](whole-iseq.ja.md)した結果です。各箇所の検査をつなぎ、同じファイルの複数のメソッドや `rescue` の中にも適用できます。例えば次の 3 か所をまとめて検査できます。`strip` が例外を投げる場合にも両側で対応する `rescue` をたどり、`ensure` の呼び出しまで照合します。

```ruby
def text(x)
  x.to_s&.strip  # → x.to_s.strip
  'ok'.to_s      # → 'ok'
rescue Problem
  'error'.to_s   # → 'error'
ensure
  record
end
```

`prism_string_conversion` は変更した命令列が 1 本の場合の追加検査です。[`StringConversion.binary`](../tool/flow_check/StringConversion.lean) は、前後の IBF から変更された本体が 1 本であることを確認し、以下のいずれかが成立することを示します。どちらも読み取りと再出力の往復検査に成功した入力を使います。

1. 呼び出しを残す場合は、[正常な戻り値の条件](../tool/flow_check/CallContracts.lean)を呼び出し箇所ごとに探し、対象が明示的な `to_s` であることをシンボル、命令、フラグ、引数から照合します。文字列が参照であることから `nil` でも `false` でもないと導きます。既存の `guards` のモデルで、呼び出しとその入力、割り込み確認、終了結果、外部状態が一致します。
2. 呼び出しを省く場合は、同じ文字列の生成命令を対応させ、直後の `to_s` と、必要ならそれを囲む `dup` と `branchnil` だけを片側で進めます。凍結状態に関係する命令、リテラル、後続のメソッド名と呼び出し形式を保持します。シンボル `to_s` が表から消えて参照番号がずれた場合は、番号を対応させて照合します。ほかの呼び出し、割り込み確認、終了結果、外部状態の一致を示します。

この 1 本に対する二つの検査は [VM モデル](guard-flow.ja.md)を前提にした有限の経路の検査です。呼び出しを残す場合は共通の先頭 32 命令までを探索し、実行上限が 544 ステップより大きい場合の一致を示します。省く場合は直線的な経路を最大 128 段照合し、384 ステップより大きい上限での一致を示します。例外処理表やオプション引数を含む本体、未対応の命令や参照の移動があると保留します。

### RuboCop をかけ直した結果

2026 年 12 月 26 日、MRI 4.1.0preview2（`30054fe83a`、Prism 2.1.0）、Lean 4.24.0、RuboCop 1.93.0 で確認しました。公式 spec の修正前のコードに同じ設定で `-a` と `-A` を別々に実行し、実際に変更された入力と最終出力の組を比較しました。1 組に複数の指摘を含むことがあります。

| 修正したモード | 修正前後の組数 | Queneau 既定 | `--assume=string-conversion` | 増加 |
| --- | ---: | ---: | ---: | ---: |
| `-a` | 6,885 | 3,428（49.79%） | 3,459（50.24%） | 31 |
| `-A` のみ | 3,347 | 92（2.75%） | 94（2.81%） | 2 |
| `-A` 全体 | 10,232 | 3,520（34.40%） | 3,553（34.72%） | 33 |

`-a` が変更した入力はすべて `-A` でも同じ出力でした。既定で一致していた組のうち、オプションの指定で保留に変わったものはありません。追加した 33 組は二つの Cop に集中しています。

- `Lint/RedundantTypeConversion` が 31 組。`'string'.to_s` のほか、引用符、括弧、ヒアドキュメント、`&.`、後続のメソッド呼び出しなどの違いを含みます。
- `Lint/RedundantSafeNavigation` が 2 組。`foo.to_s&.strip` と `foo.to_s&.respond_to?(:class)` の `&.` を `.` にします。

各 Cop を有効にしてこの 33 組を 1 入力 1 ファイルで Queneau の CLI に渡すと、指定なしで 0 組、指定ありで 33 組が変わり、すべて RuboCop の出力と一致しました。RuboCop 1.93.0 の `Lint/RedundantTypeConversion` は `Enabled: pending` です。`NewCops: disable` のまま有効化しなければ、RuboCop の `--only` による単独実行で得た 31 組は Queneau の修正候補に出ません。

[本体で観測した差 42 例](safe-autocorrection.ja.md)では既定で採用した 11 例が引き続き採用され、新規採用は 0 例でした。`refined_to_s` はこの入力のままでは検査範囲に入らず保留です。外部で同じ再定義を読み込んだ場合も検出できるという結果ではありません。

### 標準ライブラリに全 Cop を実行した結果

[配布物の `lib/*.rb` 35 ファイル](validation.md#入力と手順)を複製して、既定と `--assume=string-conversion` のそれぞれで `-j3` を指定し、有効な全 Cop を変更がなくなるまで実行しました。3 ファイルは入力条件により対象外でした。

| 開始時のコード | 収束までの周回数 | 変更ファイル | 追加の Lean 検査回数 | 追加採用 |
| --- | ---: | ---: | ---: | ---: |
| 配布時のコード | 6 | 32 | 5,856 | 0 |
| `rubocop -a` 適用後 | 3 | 15 | 693 | 0 |

両方の開始条件で、各 Cop の判定と最終ファイルの全バイトが指定の有無によらず一致しました。検査回数には一括案と個別の試行を含みます。`-a` 後の Unsafe は[従来の 347 件中 118 件](validation.md)から増えませんでした。保留 229 件を個別に比較しても追加採用はありません。

[保留 229 件を起点にした調査](held-assumptions.ja.md)に、ほかの前提を認めると何件が候補になるかと、実際に動作が変わった例をまとめました。

配布時の 35 ファイルを RuboCop で `--only Lint/RedundantTypeConversion,Lint/RedundantSafeNavigation` として別に調べました。指摘は `timeout.rb` の `(scheduler = Fiber.current_scheduler)&.respond_to?(:timeout_after)` の 1 件だけでした。この例では `to_s` の戻り値の仮定は使えません。

### 公式 spec の期待結果を直接比較した場合

上の集計と区別するため、各 spec の設定や対象 Ruby バージョンで生成された元の組についても測定しました。こちらの分類には抽出時の Safe 情報を使っています。

| 入力 | 全組数 | 既定 | 既定と仮定を併用 | `--lean --sources=iseq,flow,guards` | 同じ条件と仮定を併用 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Safe | 8,961 | 4,325 | 4,356 | 4,283 | 4,314 |
| Unsafe | 3,696 | 171 | 173 | 176 | 178 |
| 合計 | 12,657 | 4,496 | 4,529 | 4,459 | 4,492 |

[測定コマンドと入力の数え方](../tool/cop_audit/README.md#string-conversion)

## 何を正しいとするか

以下では、CLI に組み込んだ文字列の検証と、そのほかの慣習も調べる開発用の試作について、根拠を次のように分けます。

| 根拠 | 言えること | 例 |
| --- | --- | --- |
| コンパイル結果の比較 | 選んだ正規化と比較条件で一致した | Prism の ISeq が一致した |
| VM の実行モデルでの証明 | モデルが扱う観測について、任意の共通のメソッド実装で一致した | 真だと分かっているローカル変数を再検査しても分岐しない |
| 慣習の下での証明 | ある呼び出しについて、明記した約束が成立すれば一致した | `to_a` が正常に返ったら `nil` ではない |
| 実行による観測 | ある環境と入力で、その結果になった | refinement が有効なとき `"HELLO"` が `"hello"` に変わった |

[VM モデル](guard-flow.ja.md)にも、命令の意味や観測範囲について前提があります。たとえば行トレースからローカル変数を書き換える動作は扱いません。これとは別に、どんなプログラムを対象と考えるかを、メソッドやライブラリの約束として表します。`--compare` で何を見るかを指定することと、正常な戻り値の範囲を仮定することは独立です。

## 反例がどの前提に関わるか

MRI 4.1.0preview2 で、呼ぶたびにカウンターを増やしてから指定した値を返す `to_s` を用意し、式ごとに新しいレシーバーで試しました。

| `to_s` の戻り値 | `x.to_s&.strip` | `x.to_s.strip` | `to_s` の呼び出し回数 |
| --- | --- | --- | --- |
| `" abc "` | `"abc"` | `"abc"` | どちらも 1 回 |
| `false` | `NoMethodError` | `NoMethodError` | どちらも 1 回 |
| `nil` | `nil` | `NoMethodError` | どちらも 1 回 |

`nil` の行は、すべての Ruby プログラムを対象にすると結果が変わる例です。「`to_s` は文字列を返す」と仮定すれば、この行は対象外です。`false` の行もその慣習からは外れますが、検査に必要な「`nil` を返さない」は満たしています。

冒頭の refinement は、文字列を返すという慣習の範囲内で、`to_s` の削除により出力が変わる例です。呼び出しを削除するには、どの実装が呼ばれるかを絞り込む必要があります。さらに、`TracePoint` で呼び出し自体を観測すれば、組み込みの `String#to_s` でも削除を検出できます。反例を記録するときは、仮定を満たしていたか、どの観測で結果が分かれたかも残します。

## どこまで Ruby プログラマーの常識にできるか

| 約束の候補 | 利用できる場面 | 適用範囲の境界 |
| --- | --- | --- |
| `to_s`、`to_i`、`to_f`、`to_a`、`to_h` は成功時に `nil` を返さない | 結果を受け取る次の呼び出しの `&.` を外す | 変換の削除、同一性、副作用の有無は導けない |
| `String#empty?` は真偽値を返す | `nil` の可能性を除く | `false` はあり得る。`?` で終わるメソッド全体にも広げられない。`2.nonzero?` は `2`、`0.nonzero?` は `nil` |
| `Array#size` は整数を返す | `nil` と `false` の両方を除く | `Enumerator.new { \|y\| y << 1 }.size` は `nil` を返す。`size` という名前だけでは決まらない |
| 比較演算には対応する逆の演算がある | 順序関係の分かっている値の比較を反転する | `Float::NAN` は通常の大小関係に従わない |
| `FileUtils::Entry_#lstat!` は `File::Stat` または `nil` を返す | `s && s.file?` を `s&.file?` にする | [特定の実装](https://github.com/ruby/ruby/blob/30054fe83a/lib/fileutils.rb#L2224-L2228)に依存する。`!` の意味や同名の別メソッドからは導けない |
| 同じ式を評価すると同じ対象が得られる | 評価の重複を取り除く | [`items.shift`](extensions.ja.md) は配列を変える。戻り値の型が分かっても評価回数は減らせない |

比較演算の境界は、MRI 4.1.0preview2 で `x = Float::NAN` として確認しました。`p !(x > 0)` は `true` です。RuboCop 1.93.0 の `Style/InverseMethods` は `-a` では変更せず、`-A` で `p x <= 0` に変更し、結果は `false` でした。JSON の `correction.safe` は `false` です。組み込みの型とメソッドだけでも、値の範囲に関する前提が必要な場合があります。

約束の候補には、Ruby のリファレンス、RBS、RuboCop 本体の判断、対象プロジェクトの宣言を使えます。RBS 4.2.0 の `Kernel#to_s` は `String`、`String#empty?` は `bool`、`Enumerator#size` は `(Integer | Float)?` です。署名から必要な性質を取り出すには、実際のレシーバーと適用する署名を特定する必要があります。型だけから副作用、参照の同一性、例外の有無までは決まりません。試作は RBS を自動適用しません。

## 修正が要求する前提を先に求める

[Lean の検査器](../tool/flow_check/experiments/Contracts.lean)は、メソッド名に期待する性質を与える前に、前後の IBF から一致に十分な条件を探します。現在は同じ呼び出しが両辺に残る場合に限ります。

| 前提 | `nil` | `false` | その他の値 | 試作で一致した修正 |
| --- | --- | --- | --- | --- |
| `non-nil` | 除外 | 許す | 許す | `x.size&.odd?` → `x.size.odd?` |
| `non-false` | 許す | 除外 | 許す | `s = x.size` の後で `s && s.odd?` → `s&.odd?` |
| `truthy` | 除外 | 除外 | 許す | `s = x.size` の後で `s.odd? if s` → `s&.odd?` |

`truthy` は `true` に限らず、`nil` と `false` 以外のあらゆる値です。最後の例では、`s` が `nil` の場合も式の返り値はどちらも `nil` です。試作は同じ呼び出し箇所で単独の除外を先に試し、最初に見つかった十分条件を一つ報告します。`truthy` と報告しても、より弱い条件では証明できないという意味にはなりません。

1. 通常の `--lean --sources=iseq,flow,guards` が `ISeq` で保留した組を対象にします。既存の必須条件を緩めません。
2. 正規化後のリテラル表が一致し、変更された本体が 1 本だけであることを確認します。入口から両辺で同じ命令を最大 32 個たどり、後続が一つの共通部分にある呼び出しを調べます。
3. 正常終了時のスタック先頭だけに仮定を置き、[既存の分岐検査](guard-flow.ja.md)で後続の両側を照合します。呼び出し前のローカル変数の情報は持ち越しません。例外を投げた場合は両側でそこで終了します。
4. `Contracts.conditional` は、対象の版、本体、命令位置においてその前提が成立すれば、実行上限が 544 ステップを超えるとき、呼び出し情報と入力スタック、割り込み確認、終了結果と外部状態が一致することを示します。`Contracts.covers_iff` は 3 種の約束の含意関係を検査します。
5. この結果に対して、別途指定した仮定が条件を満たすか集計します。例えば `truthy` は `non-nil` にも `non-false` にも十分です。後者二つは互いを導きません。

### 宣言をクラスや定義の版に限定するための設計案

- 約束には根拠と適用範囲を持たせます。Ruby 全体で仮定する変換の規約、レシーバーを特定できたときだけ使う型の規約、プロジェクト固有の宣言を区別します。呼び出し形式、引数、キーワード、ブロック、適用中の refinement も範囲に含みます。
- 宣言の範囲を特定できない場合や、既知の定義が約束と矛盾する場合は保留します。未知の `foo` に対して十分条件が見つかっても、それを新しい約束として自動登録しません。
- ある修正で使った前提は、通常の一致と分けて記録します。パス、前後の版、MRI、比較条件、本体と命令位置、要求した性質、採用した宣言とその版を残します。
- 連続した修正で必要な前提はすべて保持します。後続の変更で定義や適用範囲が変われば再検査します。`--verify` では同じ宣言と観測条件から計算し直し、一括コミットでは最初と最後の直接比較も行います。現在の CLI での名前の指定は実行全体に及びます。

## 開発用の試作で 5 種の変換を調べた結果

2026 年 12 月 26 日、MRI 4.1.0preview2（`30054fe83a`、Prism）、Lean 4.24.0、RuboCop 1.93.0、rubocop-rspec 3.11.0、rubocop-rails 2.38.0 で測定しました。入力と重複排除は[呼び出し箇所の調査](effects.ja.md)と同じです。

[仮定の例](../tool/flow_check/experiments/conversions.json)では、レシーバーを明示した引数・ブロックなしの 5 種の変換が正常に返るとき、`nil` を返さないと仮定しました。RuboCop 1.93.0 の `Lint/RedundantSafeNavigation` にも、[この 5 メソッドの定義](https://github.com/rubocop/rubocop/blob/v1.93.0/lib/rubocop/cop/lint/redundant_safe_navigation.rb#L175)と[その利用箇所](https://github.com/rubocop/rubocop/blob/v1.93.0/lib/rubocop/cop/lint/redundant_safe_navigation.rb#L246-L254)があります。ほかの Cop でも同じ前提を使っているとは限りません。

| 入力 | 全組数 | `ISeq` で保留 | 十分条件を発見 | 変換の仮定で説明可能 |
| --- | ---: | ---: | ---: | ---: |
| RuboCop、Safe | 8,961 | 3,877 | 1 | 0 |
| RuboCop、Unsafe | 3,696 | 2,854 | 15 | 6 |
| RSpec、Safe と Unsafe | 563 | 459 | 0 | 0 |
| Rails、Safe と Unsafe | 1,751 | 1,714 | 1 | 0 |
| 標準ライブラリの保留分 | 229 | 203 | 7 | 0 |
| [本体で観測した差](safe-autocorrection.ja.md) | 42 | 18 | 0 | 0 |
| [拡張の反例と対照例](extensions.ja.md) | 16 | 15 | 0 | 0 |

6 組は `to_s` が 2 組、`to_i`、`to_f`、`to_a`、`to_h` が各 1 組です。すべて `Lint/RedundantSafeNavigation` でした。残りは本体の `foo` が 9 組、`build_collection` が 1 組、Rails の `foo` が 1 組です。標準ライブラリの 7 件はいずれも `FileUtils::Entry_` 内の `lstat!` が `false` を返さないという前提を必要とする証明でした。

試作は保留された修正を自動採用しません。**6 組は例示した慣習の下での一致です。** 12,657 組の本体の入力について、仮定の指定の有無で、元の判定と Lean が発見した条件は変わりませんでした。`to_s` 自体を削除する[別の 31 組](string-effects.ja.md)には、より強い前提が必要です。

## 開発用の試作の再現

[修正前後のソースの抽出](../tool/cop_audit/README.md)で得た JSON Lines を使用します。[開発用スクリプト](../tool/flow_check/experiments/contracts.rb)の `--assume FILE` は集計用の JSON ファイルを受け取ります。Queneau の CLI は [`--assume=LIST`](assumption-laws.ja.md) で前提を受け取ります。

```sh
(cd tool/flow_check && lake build flow-check call-contracts && lake env lean experiments/ContractsTests.lean)
bundle exec ruby test/lean_contracts_check.rb
dir=tool/flow_check/experiments
bundle exec ruby "$dir/contracts.rb" --assume "$dir/conversions.json" \
  "$out"/{parser,index-parser}_{prism,whitequark}.jsonl > contracts.jsonl
```

このスクリプトは `--assume FILE` を省略すると条件の探索だけを行います。仮定ファイルは、指定した呼び出し形式に当てはまる全レシーバーが約束を守るものとして集計します。個々の実装が約束を守るかは検査しません。各行の `status` は元の判定、`contract` は呼び出し箇所と十分条件、`assumed` は指定した仮定のうちその条件を満たすものです。`contract` がない行には、検査対象外や探索範囲を超えた組も含まれます。
