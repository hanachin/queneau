# 変更した命令に入る前に何が分かればよいか

[入口からの実行](whole-iseq.ja.md) · [標準ライブラリの集計と再現手順](semantic-coverage.ja.md)

`raise ArgumentError.new('IPv4 address with invalid value: ' + arg)` を
`raise ArgumentError, "IPv4 address with invalid value: #{arg}"` に直すと、文字列と例外の作り方が一緒に変わります。

この式を含む `resolv.rb` の `create` では、最初に `ArgumentError` を読み出し、次に第 1 引数を使って文字列を作り、その後で例外を初期化します。途中のどこで例外が起きても、同じ順序で同じ作用が起きる条件を知りたいところです。

[Lean の検査](../tool/flow_check/BodyContext.lean)で、メソッドの入口の値と共通の実行環境にどのような条件が必要かを集めます。**列挙するのは十分条件です。Ruby のプログラムが実際にそれらを満たすかは別途確認が必要です。** この集計は開発用です。Queneau の採用条件や既定値は変えていません。

## どうやって条件を集めるか

1. 修正前後の IBF から得た命令列を使い、[命令位置の対応](../tool/flow_check/BodyIBF.lean)を検査します。両方で同じ命令と変更区間を区別します。
2. [入口を一つ選び](../tool/flow_check/BodyScope.lean)、そこから入れる例外ハンドラを再帰的に加えます。例外処理表が指す先を見落としていないことも検査します。通常のメソッド呼び出しには共通の外部処理を使います。別の ISeq に明示的に入る[再帰呼び出しの証明](whole-iseq.ja.md#別のメソッドに入る場合)には別の検査があります。
3. それぞれの変更に対して、[適用できる解析](../tool/flow_check/BodyRequirements.lean)を探します。必要な条件を返す関数と、その条件から当該の変更に必要な事実を導く証明が対になっています。共通の命令は新しい条件を要求しません。一つでも説明できない変更があれば、その入口については一覧を返しません。
4. [`Context.Scheme.binary`](../tool/flow_check/BodyContext.lean) は、得られた条件がすべて成立すれば、元の各変更区間を何回訪れても必要な事実が成り立ち、入口からの実行が一致すると示します。到達回数や途中の具体的なスタックを外から与える必要はありません。実行が一致する範囲は[終了・発散と観測の定義](whole-iseq.ja.md#何が一致するか)に従います。両側が同じ未対応状態で止まる場合もあり、任意の入力で実行できることまでは含みません。

## 値を使う時点まで追う

- **ローカル変数**。読み出しからさかのぼり、[入口の引数か、そこに届く代入](../tool/flow_check/BodyBindings.lean)を調べます。代入された値を作る呼び出しには、正常に戻ったときの性質を要求します。途中で別のコードが `binding` などを使って対象のスロットを書き換えないという前提があります。
- **数値**。たとえば `IPAddr#mask!` で使う `prefixlen` は第 1 引数と `to_i` の返り値に由来します。得られた条件では、第 1 引数が数値であること、`to_i` が数値を返すこと、2 箇所の `raise` が例外を投げること、通常の数値演算が必要です。第 1 引数が文字列の場合まで証明できたことにはなりません。分岐で絞り込める場合には、`nil` と `false` を除いた値だけに条件を要求します。
- **例外**。[定数の読み出しから例外生成まで](whole-iseq.ja.md#例外クラスの値はどこから来るか)の値の受け渡しを確かめます。定数解決で得たクラスとそのインスタンスが所定の例外生成・送出の動作をすることが必要です。
- **文字列**。[引数を計算する命令列](../tool/flow_check/BodyExpression.lean)が先に積まれた値を消費しないことを調べます。先頭のリテラルの読み出しが同じなら、途中で起きた作用や例外も両側でそのまま使えます。[各演算の条件](../tool/flow_check/BodyStrings.lean)には、読み出したバイト列の互換性、変換が余計な作用を起こさず同じバイト列を返すこと、連結と補間が同じバイト列から同じ結果を生成することが含まれます。仮引数の場合は、扱うすべてのヒープでその値を互換性のある文字列として読めるという強めの条件を置きます。内容は途中で変わっても構いません。末尾にもリテラルがある場合は、途中の一時文字列の生成が失敗せず、観測できる状態に影響を残さない条件も必要です。
- **分岐**。`fileutils.rb` の `s = lstat!; s && s.file?` と `s = lstat!; s&.file?` では、`lstat!` が正常に戻るとき `false` を返さなければよく、`nil` は許します。新しいオブジェクトを作る命令が正常に戻れば、その結果が真と扱われるという条件も使っています。

## 別名の受け手を確かめる

`$0` と `$PROGRAM_NAME` は同じ保存先を読み出す必要があります。`has_key?` と `key?` は、対象の値で両方が同じ実装に解決され、呼び出し名そのものが作用や結果に影響しないことを要求します。キーの評価や、共通の処理中に生じる例外は残ります。[別名の証明](../tool/flow_check/BodyAliases.lean)では、キーの評価前にどの命令で受け手を得たかを確認します。

`open-uri.rb` の `open_uri` では、`options = rest.shift if ...` と `options ||= {}` を経て受け手を読みます。[値が合流する箇所の検査](../tool/flow_check/BodyFallback.lean)で、真の側では元の値を使い、もう一方では新しいハッシュを使うことを確かめました。初期値が `nil` でも、真として使う値について条件を満たせば足ります。`open_loop` では引数に加えて、反復の途中で `options.dup` が返す値にも条件が必要です。

ブロックの命令列を参照する例外処理表の行には `break` もあります。ここでハンドラの本体に入るのは `rescue` と `ensure` です。`break` の再開位置は引き続き検査します。

## 範囲の開始位置と受け手を別々に調べる

`a[i..-1]` と `a[i..]` では、作った範囲の終端はそれぞれ `-1` と `nil` です。[範囲の生成と読み出し](../tool/flow_check/BodyRanges.lean)では、生成した値から元の両端を復元できることを要求します。開始位置が整数で、通常の `[]` が[切り出す位置と長さ](aliases-and-slices.ja.md)だけを使う場合に、一致が導けます。生成時の作用や失敗は終端に依存せず、範囲そのものが外に残らないという前提があります。

[スタック上の二つの値](../tool/flow_check/BodyRangeInputs.lean)を異なる方法で調べます。たとえば `optparse.rb` の受け手は第 1 引数で、開始位置は `length` が返す整数です。途中の `length` が例外を投げれば、その作用と例外を保ったまま終了し、範囲生成や `[]` に進みません。

`fileutils.rb` の `real_sdirs` は `rescue nil` を含む代入から来ます。そこで[先に引数として渡した呼び出し](../tool/flow_check/BodyConsumers.lean)を利用します。PC 162 の `fu_common_components(real_sdirs, real_ddirs)` が正常に戻るとき、第 1 引数が通常の切り出しをサポートし、返り値が整数であることを仮定します。前者は**引数に関する追加の前提**です。後者やメソッド名だけからは導けません。任意の `[]` を定義したオブジェクトに一般に成立する条件ではありません。この呼び出しを通らない分岐や、その後の上書きがある[対照例](../test/lean_body_check.rb)ではこの推論を使えません。

### 引数を計算してから呼び出す場合

```ruby
o.has_key?(o)
ary[fetch_start(true).first..-1]
ary[1..-1]
```

最初の式では `o` を 2 回呼び出します。1 回目の返り値が受け手で、2 回目の返り値がキーです。2 番目の式では、`ary` の評価後に `fetch_start` と `first` が呼ばれます。[共通の検査](../tool/flow_check/BodyPrepared.lean)では、引数の計算に必要な命令を後ろから探し、どの経路でもその命令を通り、計算がその下にある受け手を消費しないことを確かめます。計算中の例外や割り込みで呼び出しに到達しなければ、両側の共通部分でそのまま扱います。

`ary[1..-1]` と `ary[1..]` では、凍結した別々の範囲を読み込みます。[`frozen_ranges`](../tool/flow_check/BodyRanges.lean) は IBF のリテラル表で、それぞれが終端を含む範囲で、開始位置が同じ整数、終端が `-1` と `nil` であることを確認します。範囲のまま渡される場合や、終端を除外する `...` は対象外です。

**参照が残ることと、呼び出し先が同じことは別の条件です。** 次の例では引数の評価で `key?` の定義が変わります。

```ruby
def key(h)
  h.define_singleton_method(:key?) { |_| false }
  :a
end

h = { a: 1 }
h.has_key?(key(h)) # true
h = { a: 1 }
h.key?(key(h))     # false
```

また `[]` が `range.end` をそのまま返す場合、結果は `-1` と `nil` です。どちらも分岐に使うと、変更後だけ割り込みを確認する場合がありました。[MRI での照合](../tool/flow_check/mri/prepared.rb)では、変数の差し替え、同じオブジェクトの内容の変更、メソッドの再定義、例外、分岐での割り込みを含め、既定のコンパイル設定と `specialized_instruction: false` で計 176 回実行しました。これは用意したプログラムでの観測です。実際のプログラムで前提が成り立つことまでは示しません。

## 補間の前に作る文字列

`un.rb` の `'-' + s.tr(':', ' ')` では、最初に `dupstring` で `'-'` のコピーを作ります。`"-#{s.tr(':', ' ')}"` は同じバイト列の定数をスタックに積みます。`tr` の実行中にスタックの下にある参照が異なります。

[引数の評価の証明](../tool/flow_check/BodyHidden.lean)では、必要な個数の値をスタックに積んでから各命令を実行することを検査します。外部処理には、引数より下の値に依存せず、正常時はその部分を保ち、例外時はそれにかかわらず同じ状態と例外を返すことを要求します。引数の評価がほかのオブジェクトに作用しても構いません。評価が失敗した場合は連結を行いません。

[コピーを扱う証明](../tool/flow_check/BodyDuplicate.lean)ではさらに、先頭のコピーの作成が必ず成功し、外から見えず、内容が保たれると仮定します。`entry.claims` の `copied` がこのコピー、`protected` がその上で行う計算、`temporary` が末尾にもリテラルがある場合の中間結果を示します。`tr` が通常の文字列を返しても、[コピーの有無が返り値に現れる例](stdlib-observations.ja.md#補間の途中で一時オブジェクトを観測した場合)には適用できません。

### 末尾の文字列をコピーする場合

Matrix 0.4.3 の `Vector#to_s` では、`# frozen_string_literal: false` の下で次の変更があります。

```ruby
"Vector[" + @elements.join(", ") + "]"
"Vector[#{@elements.join(', ')}]"
```

先頭と末尾はどちらも `dupstring` から `putobject` に変わります。二つのコピーに必要な条件は同じではありません。

| 値 | いつまで必要か | 入口の条件に表示する項目 |
| --- | --- | --- |
| `"Vector["` のコピー | `join` が終わるまで。途中で起きた作用の後でも同じバイト列が読める | `copied`、`protected` |
| 1 回目の `+` の結果 | 2 回目の `+` の左辺になるまで。作成は成功し、外部に作用しない | `temporary` |
| `"]"` のコピー | 作成直後の `+` で読めれば足りる。作成は成功し、外部に作用しない | `copied_suffix: true` |

[`Text.suffix`](../tool/flow_check/BodyStrings.lean) は、元の定数とコピーについて、その場で同じバイト列が読めることを導きます。先頭にリテラルがない `x + "]"` の形にも同じ補題を使います。より強い従来のコピーの条件があれば新しい条件を満たすことを [`Duplicate.immediate`](../tool/flow_check/BodyDuplicate.lean) で示しました。`Text.frozen_suffix` は定数を直接使う末尾に追加の条件がないことを示します。末尾がなければ中間の `+` もありません。

[`Text.completed`](../tool/flow_check/BodyStrings.lean) は、左から順に連結した結果と補間で一度に連結した結果を比べます。`join` 自体の作用は両側に残り、そこで例外が出ればどちらも末尾を読みません。`join` が正常に戻る場合は連結と補間で同じように扱える文字列が必要です。コピーのオブジェクト ID、割り当て回数や [`+` を呼んだこと自体が外から見える場合](stdlib-observations.ja.md#2-回目の文字列の連結を観測する)は対象外です。

[配布時から全 Cop で直した履歴](ordered-predicates.ja.md#配布時から全-cop-で修正を繰り返す)では、BigDecimal 4.1.3 の `Jacobian.dfdxi` にも同じ形がありました。例外メッセージ中の `i.to_s` が `join` に相当します。診断用の `site-inventory` では以下の 2 ファイルで、従来は各変更箇所を通るたびに必要だった条件を、実行の入口で要求する形にまとめられました。`--assume=string-concatenation` の意味と修正の採否は変えていません。

| 対象 | 対象の ISeq と変更開始位置 | 動的な項の評価 | 入口をまとめた定理 | ファイル内の入口数 |
| --- | --- | --- | --- | ---: |
| `bigdecimal/jacobian.rb` | 3 番、PC 168 | `getlocal_WC_0`、`send` | `Site.Exec.Stack.Context.Scheme.file` | 10 |
| `matrix.rb` | 156 番、PC 0 | `getinstancevariable`、`dupstring`、`send` | `Site.Exec.Stack.Composed.file` | 316 |

入口数は ISeq ごとの通常の入口と省略可能な引数の入口を含みます。実際の呼び出し回数や修正箇所の数ではありません。ISeq 番号と PC はこの入力を専用命令なしでコンパイルしたときの 0 始まりの番号です。

[計測用 MRI の例](../tool/flow_check/mri/copied_suffix.rb)では、`to_s` と `join` の二つの変更を同じ呼び出し元から実行します。正常終了、2 回目の変換での例外と割り込み、メソッドや呼び出し元からの復帰時、例外での巻き戻し中の割り込みを含め、専用命令の有無を合わせた 30 組で、結果、作用の順番、割り込み確認と `ensure` の記録が一致しました。[CLI テスト](../test/lean_body_check.rb)では同じ例を RuboCop に渡し、凍結の指定を変えた場合、末尾の記号だけを取り違えた場合、宣言を外した場合も照合します。

59 宣言と 7 宣言で作った二つの Cop 別の履歴から、同じ内容の版を 1 回だけ選び、[MRI 内部の記録と Lean が読み取った IBF](lean-flow.md#照合の再現)を比較しました。Matrix は 57 版、16,986 ISeq、専用命令ありで 374,278 命令、なしで 362,935 命令。Jacobian は 14 版、112 ISeq、3,772 命令と 3,688 命令。両方とも一致しました。

### 修正の採否が変わらないことをどう調べたか

入口の条件を集める処理と、修正を採用する検査器は、一部の Lean の定義を共有しています。末尾のコピーへの対応で採用範囲も変わっていないか、[変更前の版](https://github.com/hanachin/queneau/commit/c9adfa8b11fe1e6a9cf8bdcbef19db8e5e939e94)と比べました。

[`CompareChecker.lean`](../tool/flow_check/experiments/CompareChecker.lean) は、指定した宣言の型と本体が参照する宣言を再帰的にたどり、両方の環境から集めた名前ごとに `ConstantInfo` を比較します。以下の `old` は、同じ Lean 4.24.0 で `lake build flow-check` を済ませた変更前のリポジトリの絶対パスです。比較する二つのビルドは、内容が分かっているものを使います。

```sh
cd tool/flow_check
lake build flow-check
before="$old/tool/flow_check/.lake/build/lib/lean"
after="$PWD/.lake/build/lib/lean"
lake env lean --run experiments/CompareChecker.lean "$before" "$after" main
lake env lean --run experiments/CompareChecker.lean "$before" "$after" Site.Exec.Stack.Context.strings
```

| 調べた起点 | 変更前 | 変更後 | 追加・削除・変更の合計 |
| --- | ---: | ---: | ---: |
| 検査器の `main` | 12,652 | 12,652 | 0 |
| 文字列の入口の条件 `Site.Exec.Stack.Context.strings` | 6,469 | 6,472 | 12 |

差を見つけた場合は終了コード 1 で、上の例では 2 回目に該当します。別に `main` が呼ぶ `serve` の出力を `ibf-v1` から `ibf-test` に変えると、`serve` だけが差として出ました。

比較の対象は Lean が読み込んだ宣言です。コンパイラが生成した機械語、外部関数、Ruby 側の動作は含みません。実際の判定は[同じ修正案と Git 履歴](ordered-predicates.ja.md#個別の修正案を再検査する)でも照合しました。

## 文字列と例外を同じ環境で扱う

[`MessageVM.certified`](../tool/flow_check/experiments/MessageVM.lean) は、冒頭の式を含む前後の IBF が検査を通り、必要な条件が実装した二つの規則の範囲に収まるとき、計測用モデルで実行が一致することを示します。第 1 引数が入力文字列を指すことが前提です。バイト列の長さや内容は限定しません。例外生成、文字列の各演算、スロットの保持の条件もこのモデルで証明しています。共通のモデル外の演算では両側とも未対応状態になり得ます。

[実機で動かした例](../tool/flow_check/mri/message_fixtures.rb)では、定数の取得や初期化に失敗する状況も作るため、式を `BasicObject` の子クラス内に置き、`ArgumentError` を計測用の例外クラスに解決しています。前後の文字列は実際に `Style/StringConcatenation` と `Style/RaiseArgs` を順にかけて得た結果と照合しました。

- 空文字列、`300.0.0.1`、`日本語`、NUL を含む `"a\0b"` の 4 入力で、定数解決の失敗、初期化の失敗、初期化成功後の送出を検査しました。前後 **24 実行**で MRI と Lean のログ、例外の種類、初期化に渡ったバイト列が一致しました。
- 計測用モデルは、生成した文字列をリテラルや引数と異なる位置に一つだけ確保し、その参照を初期化に渡したことも調べます。割り当て失敗の **8 実行**は Lean のみで検査し、初期化前に停止することを確認しました。実機側のメモリ不足やオブジェクトのアドレスは比較していません。

再現には[実機との照合手順](whole-iseq.ja.md#前提を実際に検査した例)にある `mri/frames.rb` を使います。

## 変更がない本体から例外ハンドラに入る場合

`resolv.rb` の `get_label` は次の形です。コメントを省いています。

```ruby
def get_label
  Label::Str.new(get_string)
rescue ArgumentError => e
  raise DecodeError.new(e.message)
end
```

`raise DecodeError, e.message` に書き換えると、変わる命令列は `rescue` だけです。しかし、`get_label` の入口から実行すると例外処理中にその変更に到達し得ます。そこで[ファイルの検査](../tool/flow_check/BodyFile.lean)は、入力の IBF から両側の ISeq を読み、順にすべての本体を入口に選びます。例外ハンドラに必要な条件も親の一覧に含めます。途中で解析できない箇所があれば、ファイル全体の結果を返しません。

`Context.Scheme.file` は、一覧と両側の本体の数が一致し、**どの本体を選んでも**、その行の条件と共通の実行環境の仮定から、対応する各入口以降の実行の一致を導きます。各行では通常の呼び出しを共通の外部処理とします。たとえば、ほかの行のメソッドを実際に呼んだとき、その引数が呼び先の条件を満たすことまでは示していません。

## 標準ライブラリでの検査

[再測定](semantic-coverage.ja.md)の 12 ファイルで変わった **76 本、116 箇所すべて**について条件を列挙しました。内訳は例外生成 64、数値判定 19、文字列連結 14、返り値による分岐 7、別名 7、切り出し 5 です。複数の規則が同じ式を変えた場合も、規則の適用ごとに数えています。RuboCop の指摘件数や、採用した Unsafe 233 件とは数え方が異なります。

`resolv.rb` の例では、本体 78 の PC 149 で読み出したクラスが PC 158 まで保たれ、その間の PC 151 で始まる連結には第 1 引数を使います。一つの式の内側と外側を独立に数え、どちらの条件も要求します。

同じ 12 ファイルにある変更のない本体も含めると、**1,535 本、入口 1,656 組**でした。個別の条件が必要な本体は 77 本です。変更した 76 本に加え、上の `get_label`（本体 333）に `rescue`（本体 438）の `DecodeError` 生成の条件が必要です。ほかの本体も共通の実行環境の仮定は残ります。

[再現手順](semantic-coverage.ja.md#再現手順)の `sites.json` の各本体の `entry` に結果があります。引数番号は 0 から始まります。親の検査とハンドラ自身の検査に同じ条件が現れる場合があるため、ファイル名、本体番号、修正前の命令位置の組で重複を除きます。

```sh
jq '[.files[].file_entry | select(.)] |
    {files: length, bodies: (map(.bodies) | add), entries: (map(.entries) | add),
     with_conditions: (map(.with_conditions) | add)}' "$audit/sites.json"
jq '.files["lib/resolv.rb"].file_entry.inherited' "$audit/sites.json"
jq '.files["lib/resolv.rb"].bodies[] | select(.index == 78) | .entry' "$audit/sites.json"
jq '[.files[].bodies[]? | select(.entry)] | length' "$audit/sites.json"
jq '[.files | to_entries[] | .key as $path | .value.bodies[]? |
     .entry.claims[]? | . + {path: $path}] | unique_by(.path, .body, .pc) |
     group_by(.contract) | map([.[0].contract, length])' "$audit/sites.json"
```

## 入口のどの値が必要か

`IPAddr#set` では第 1 引数 `addr` を 2 回比較します。`mask!` でも比較は 2 回ありますが、読み出す `prefixlen` には途中で値が代入されます。代入元をたどると、入口で必要な値は第 1 引数 `mask` です。一方、`unspecified?` の `@addr` は実行中にインスタンス変数から読み出すので、引数への条件はありません。外部の読み出しがどのような値を返すかという条件が残ります。

[`Context.Dependencies`](../tool/flow_check/BodyDependencies.lean) は、規則ごとに入口のローカル変数のうち必要なスロットを集め、重複を取り除きます。[途中の配列を使う場合](#多重代入で途中の配列を読む場合)は実行状態も依存先になります。`contextual: false` の場合、`Dependencies.iff` は、同じ実行環境かつ同じ入口 PC の下で、そのスロットの値が同じ二つの入口状態に対し、**検査の前提が成り立つかどうかが同じ**であることを示します。ほかのローカル変数、スタック、`self`、外部状態が異なっていても使えます。比較するのはあくまで一つの入力ごとの変更前と変更後です。異なる引数に対する戻り値同士の一致を求めるものではありません。

[`Dependencies.file`](../tool/flow_check/BodyProjection.lean) は、この情報を使って IBF の 2 ファイルから実行の一致までをつなぎます。共通の実行環境は通常の呼び出しを処理する必要があります。呼び出しが別の変更済みメソッドに直接入る場合には、[明示的な呼び出しの証明](whole-iseq.ja.md#別のメソッドに入る場合)など別の根拠が必要です。

### 14 本の入口に残った条件

同じ 12 ファイルを使った集計です。個別の条件が必要な 77 本のうち、63 本は入口のローカル変数を条件に使いませんでした。残る 14 本は次のように分かれました。

| 本体 | 本数 | 入口の条件が参照する値 |
| --- | ---: | --- |
| メソッド | 10 | それぞれ 1 個の位置引数 |
| ブロック | 3 | 引数の分解後の仮引数がそれぞれ 1 個 |
| `OpenURI.open_uri` | 1 | ローカル変数 `options` の初期値 `nil` |

`open_uri(name, *rest)` では `options = rest.shift if ...` のあとに `options ||= {}` があります。`options` は引数ではありません。引数表とローカル変数表の長さから、`*rest` への割り当て後に必ず `nil` で初期化するスロットだと分かります。[`Local.method_nil`](../tool/flow_check/BodyInitial.lean) は省略可能引数、可変長引数の有無を含め、対応する束縛が成功したときのこの性質を示します。`rest.shift` の結果や `Hash` のメソッド探索についての条件は残ります。

したがって呼び出し時の束縛を使うと、77 本中 **64 本**では入口の引数の値を個別に指定する必要がありません。残る **13 本**にはそれぞれ 1 個の条件があります。この数は現在の十分条件での集計です。もっと弱い条件での一致が不可能だと示すものではありません。`open_uri` にも任意に構成した VM 状態から直接入る場合は `options` の条件が必要です。

### 省略可能な引数と既定値

```ruby
def probe(flag, n = 0)
  if flag
    first
    n > 0
  else
    second
    n > 0
  end
end
```

`probe(true)` と `probe(true, nil)` は、メソッドに入った直後の `n` がどちらも `nil` です。違いは実行する命令の位置です。MRI 4.1.0preview2（`30054fe83a`、Prism、`specialized_instruction: false`）では引数を省くと位置 0 から定数 `0` を代入し、引数を渡すと位置 3 から始まります。明示した `nil` が自動で整数になることはありません。

[引数の束縛](../tool/flow_check/BodyInitial.lean)では、先頭の必須引数と省略可能引数について、引数列の位置と初期値の関係を `*rest` のある場合も含めて証明します。[値の由来](../tool/flow_check/BodyBindings.lean)は比較する地点から分岐と繰り返しをさかのぼり、どの代入が届き得るか、どの入口から代入なしで届き得るかを調べます。既定値がメソッド呼び出しなら、呼び出しが成功した場合の返り値に条件が残ります。計算中の例外や外部状態の変化は実行の比較に含まれます。

上の例では `entry_pcs: [3]` と `argument: 1` が第 2 引数を使う経路を示し、`assignments` に位置 0 の整数 `0` が残ります。[入口の証明](../tool/flow_check/BodyProjection.lean)では、呼び出し時の引数で前提を表す場合、実際に選んだ入口が引数表の該当位置と一致することも要求します。`n > 0` を `n.positive?` に変えつつ同じ末尾を一つにまとめたときは、[追加ジャンプの前提](forward-jumps.ja.md)も使います。

### 定数と前提が矛盾する場合

2026 年 12 月 27 日に RuboCop 1.93.0 の `-A` が提案した次の 2 組を MRI で確認しました。どちらも RuboCop で Unsafe に分類されている修正です。表の呼び出しでは引数を省略しました。

| 既定値 | 修正前 | 修正後 | 実行結果の差 |
| --- | --- | --- | --- |
| `n = nil` | `n > 0` | `n.positive?` | どちらも `NoMethodError`。例外の `name` は `:>` と `:positive?` |
| `n = false` | `n && n.to_s` | `n&.to_s` | 真偽値 `false` と文字列 `"false"`。元の分岐にだけ割り込み確認がある |

`numeric-predicates,number:n` や `non-false:local:n` を指定しても、上の 2 組は保留します。`n = nil; n = 2; n > 0` のように必ず上書きされる場合、最初の代入は比較に届きません。`n > 0 if n` では、`nil` と `false` は比較に進めないと証明できれば除きます。`n > 0 if flag` には同じ根拠はありません。

[前提の検査](../tool/flow_check/BodyCompatibility.lean)は数値判定、整数の比較順、ローカル変数を繰り返し読む修正について、定数から判定できる必要条件を調べます。`Compatibility.conflict` は、拒否時に該当箇所の入口条件を満たす実行環境や初期状態が存在しないことを示します。入口条件には実行しない経路も含み得るため、拒否だけで動作の差が分かるわけではありません。入口まで由来をたどれない場合も、各地点で前提が成り立つという従来の条件は残ります。引数として明示された値、外部の返り値、参照先の実行時の型を常に証明できるわけではありません。

[固定した 10 組](../tool/flow_check/mri/optional_inputs.rb)を 7 通りの呼び出しと、命令の特殊化と割り込み注入それぞれの有無で実行しました。前後を合わせて **560 回**です。採用した 7 組は、戻り値または例外、処理の順番、分岐時の割り込み確認が一致しました。残る 3 組では上の 2 例と、条件付きで `nil` を再代入する例で差が出ました。割り込み注入はメソッドのフレームを作るたびに回数を数え直します。

```sh
cd tool/flow_check
lake build flow-check
lake env lean BodyTests.lean
ruby mri/optional_inputs.rb "$MRI/miniruby"
```

`$MRI` は[計測用 MRI](../tool/flow_check/mri/instrument.rb)をビルドしたディレクトリです。

### 分岐で選ばれた値と繰り返し

`n > 0` を `n.positive?` に直すとき、`--lean --assume=numeric-predicates,number:n` で要求する数値の前提は、比較に使う時点の `n` にかかります。

```ruby
m = false
n = m || 1  # 1 が届く
n > 0
```

`||` を `&&` にすると `false` が届きます。どちらのプログラムにも `false` と `1` が現れるため、代入の一覧だけでは区別できません。

[値の経路](../tool/flow_check/BodyLineage.lean)は、命令位置とローカル変数のスロットまたはスタックの深さを組にして、代入、読み出し、複製と分岐をさかのぼります。分岐が[その値を検査したと示せたとき](../tool/flow_check/BodyPathValues.lean)に、後続の命令へ届く値を `nil`、`false`、それ以外の 3 種類で絞ります。`0` と空文字列も最後の種類です。

探索で見つけた表について、Lean が入口とすべての流入辺を検査します。ループを戻る辺にも同じ検査を行います。`Lineage.validated` はその検査から、何度目の訪問でも値が条件を満たすことを導きます。探索を打ち切ったときにも、必要な辺が欠けた表は通りません。未対応の再開地点をまたぐ場合など、値をたどれないときはこの証明を使えません。

- 追跡中のローカル変数を外部から書き換えないことを要求します。割り込み確認をまたいでスタック上に値が残る場合には、正常に再開するときにその位置の値が保たれることも要求します。報告の `private_slots` と `preserved_stack_at_polls` に現れます。
- `n = c && 2` では、`c` が `nil` か `false` のときにそのまま `n` になります。入口の第 1 引数に残る条件は `when: ["nil", "false"]` です。どちらも数値ではないため、実際には `c` が真として扱われる呼び出しに限る必要があります。呼び出し元を自動で検証する機能はありません。

[固定した 56 組](../tool/flow_check/mri/value_paths.rb)のうち、代入やループを含む 30 組は従来の 24 組から 5 組を保留し、新たに 3 組を採用しました。分岐による絞り込みを調べる追加の 26 組は、経路をたどるだけで 5 組、絞り込みを含めると 17 組を採用しました。計 **39 組**を `--commit=all` で変更し、`--verify=all` と入口条件の取得を確認しました。実際のプロジェクトでの採用率を推定するための標本ではありません。

```sh
cd tool/flow_check
ruby mri/value_paths.rb "$MRI/miniruby"
```

7 通りの呼び出しに対し、命令の特殊化の有無、割り込みなしと 1〜4 回目の分岐・ジャンプの確認地点での注入を組み合わせ、前後で **7,840 回**実行しました。両設定とも 1〜4 回目にそれぞれ 634、168、18、12 回の割り込みを観測しました。戻り値、例外、途中の呼び出し、`ensure`、確認地点でのスタックの記録を照合しました。

保留した 17 組にはそれぞれ `NoMethodError#name` が `:>` から `:positive?` に変わる入力がありました。採用した 39 組では、上の `n = c && 2` と `n = c ? x : user` で呼び出し側が数値の前提を破った場合だけ同じ差が出ました。これらは明示した前提の適用範囲を確かめる例です。

### 引数の束縛を実機と照合する

MRI 4.1.0preview2 の `compile.c` では、引数情報のビット 12 が `use_block`、ビット 6 が `has_block` です。前者は `yield` を使うときにも立ちます。前者を引数表のレイアウト判定から外し、後者の明示的な `&block` 引数は保留します。両側のフレーム比較ではこの二つのビットも保持します。

[計測用 MRI のテスト](../tool/flow_check/mri/bindings.rb)は、必須引数 0～2 個、省略可能引数 0～2 個、`*rest` の有無、`yield` を含むか、その他のローカル変数 0 個と 3 個を組み合わせます。この 72 通りに `open_uri` と同じ引数とローカル変数の個数の 1 通りを加えました。**294 回の呼び出し**について、初期化式の前の命令位置、各スロットの値、`*rest` の内容を、同じ IBF に対する [Lean の束縛処理](../tool/flow_check/BodyCalls.lean)と照合しました。参照は `object` と記録し、`*rest` の要素は別に比較しました。明示的なブロック引数、キーワード引数、可変長引数の後の必須引数、引数転送、無名の可変長引数の 5 種類は保留しました。ブロックに渡す値の分解はこの検査の対象外です。

```sh
jq '[.files[].file_entry.input_dependent[]? | .inputs] |
    group_by(.binding) | map({binding: .[0].binding, bodies: length,
                              arguments: (map(.arguments | length) | add)})' "$audit/sites.json"
jq '.files["lib/open-uri.rb"].file_entry.input_dependent' "$audit/sites.json"
```

`slots` は束縛前提を使わずに必要なスロット、`nil_slots` は対応する束縛で `nil` となるものです。`arguments` は必要な引数の 0 始まりの番号です。番号を求められないときは `null`、引数が不要なときは `[]` です。`binding` が `raw` の場合は位置引数の束縛についての保証を使えません。

## 多重代入で途中の配列を読む場合

[さらに 9 件を前提付きで採用した測定](repeated-reads.ja.md#標準ライブラリで強い前提を試す)では、`OptionParser#getopts` に次の処理があります。説明のために中間の行を省き、ブロック本体を `handle` で表しています。

```ruby
argv = Array === args.first ? args.shift : default_argv
single_options, *long_options = *args
single_options.scan(/(.)(:)?/) { |opt, val| handle(opt, val) } if single_options
```

`single_options` が真だと仮定して最後の呼び出しを `single_options&.scan(...)` に変えています。どの引数にその条件が必要でしょうか。`args.shift` が実行されると配列の先頭が変わります。引数の位置だけでは決まりません。

| MRI の命令位置 | 処理 | 検査で分かること |
| ---: | --- | --- |
| 25 | `getlocal_WC_0` | 直前の分岐と `shift` の後でスロット 8 の `args` を読む |
| 27 | `splatarray true` | 配列の内容を保ってコピーする |
| 29 | `expandarray 1, 1` | 先頭の 1 要素を取り出す。空なら `nil` になる。残りは別の配列に入る |
| 32 | `setlocal_WC_0` | 先頭の値をスロット 3 の `single_options` に入れる |
| 58 | `getlocal_WC_0` | 上の代入から来た値を条件に使う |

この場合、配列を読み出す位置 25 で先頭が `nil` でも `false` でもないことが十分条件です。`OptionParser.new.getopts([], false)` はこの条件を満たさず、[実行すると差が出ます](stdlib-observations.ja.md#false-と-nil-を区別する)。入力に対する条件を導けても、実際の利用者が常にそれを満たすことは分かりません。

### Lean の証明で使う条件

- [`Unpack.offers`](../tool/flow_check/BodyDestructure.lean) は、途中の代入が何個の値を取り除いたかを命令から求めます。通らない経路のある命令に依存できないよう、飛び込み、別の入口、例外からの再開も調べます。各回の実行で展開した配列にだけ条件を置きます。
- [`Unpack.Model.expands`](../tool/flow_check/BodyDestructureVM.lean) は、リストの切り出しと不足分の `nil` 補充、余りの配列の確保から、スタックの各位置にどんな値があるかを導きます。確保の失敗も許します。対象は配列を展開する場合で、独自の `to_ary` による変換は扱いません。
- [`Unpack.Model.provides`](../tool/flow_check/BodySelected.lean) は、配列を確保した直後に同じ内容を読み出せるモデルで、コピーと余りの配列を何段経由しても、元の変数を読んだ時点の条件に戻せることを証明します。`a, *b, c, d = *args` では、まず先頭の `a` を取り出し、残りの配列をさらに展開します。後ろに 1 要素しか残っていなければ `c` にその値、`d` に `nil` が入ります。`b` は空でも真です。`array_only` はこの性質に要素の値の制限が不要であることを示します。

[入力の依存関係](../tool/flow_check/BodyDependencies.lean)に `initial` を加えました。`contextual: true` のときは実行開始時の状態を保持し、`arguments: null` と報告します。`slots: []` でも引数の内容に依存し得ます。これは[`Dependencies.file`](../tool/flow_check/BodyProjection.lean) で、一致するローカル変数の参照だけを根拠に別の状態へ条件を移さないためです。CLI が選ぶ前提と採用件数は変わりません。

### 照合結果

測定用の追加前提を含む Git tree `318d9fe929287d5b190ef993daa74a06e2c080b4` で、前提付きの 12 ファイルの 1,535 本、1,656 組の入口を再集計しました。変更された 83 本の 125 箇所すべてに条件が付き、変更されたハンドラを持つ親を含めると 84 本です。うち 16 本は入口のスロットに依存し、さらに 1 本が `getopts` のように実行状態を必要としました。

[計測用 MRI での 62 通りの代入](../tool/flow_check/mri/unpack.rb)では、先頭・末尾の変数を 0〜3 個、余りの受け取りと `*` による展開の有無を変えました。空の配列から 8 要素まで、`nil` と `false` を含め、直前に `shift` する場合としない場合を試しました。[同じ IBF を読む Lean の予測](../tool/flow_check/experiments/UnpackCheck.lean)に対して **1,116 回の代入結果と 1,980 回の展開後のスタック**が一致しました。スタック上の配列参照は `object` と記録し、代入後には実際の要素も比較しています。

## 式の評価をまたいでリテラルが動く場合

`fullpath + '/.'` は、まず `fullpath` を読み、次に `'/.'` を積みます。`"#{fullpath}/."` では、空文字列を積んでから `fullpath` を読みます。`fullpath` の部分に呼び出しが来ると、途中で書き込みが起きたり例外が出たりします。

[`Moved.operand`](../tool/flow_check/BodyMoved.lean) は、式が使うスタックの段数を各命令から調べ、式より前に積んだ値を除いて同じ処理を実行できることを示します。成功時には評価結果を一つだけ残し、保存した値を戻せます。途中で止まれば、同じ終了理由と割り込みの履歴が残ります。モデルの外にある命令には、式より下のスタックを参照したり変更したりしないこと、最初の命令のイベント情報で処理を変えないことなどを要求します。式に副作用があっても、その作用を両方の実行に残します。

[`Trailing.established`](../tool/flow_check/BodyTrailing.lean) は、この性質と文字列の生成規則を使います。`fullpath` は `File.expand_path` の戻り値を代入したスロットまでたどれました。`Regexp.last_match(1) + ':'` は `last_match` の正常な戻り値に条件があります。文字列が同じバイト列とエンコーディングになる前提は依然として必要です。2 項の連結では最後の文字列の生成が例外で終わる場合も扱います。

```ruby
l.to_s.ljust(width) + ' ' + r
"#{l.to_s.ljust(width)} #{r}"
```

`OptionParser::Switch#summarize` のように 3 項の連結になると、最初の `+` で生成される一時文字列が外から観測されず、生成に失敗しないことが必要です。現在の `Text.Temporary` はすべての対象文字列の連結にこの強い条件を課します。さらに、先の式を評価している間に `r` の値が変わらないことを使います。[入口の検査](../tool/flow_check/BodyRequirements.lean)で、2 つのループの `r` をそれぞれ `right[0]` と `right.shift` の代入にたどれました。どちらも `r` が真の経路のみに文字列の条件を課します。

次はこの条件を外した実験です。

```ruby
def operand(frame)
  frame.local_variable_set(:r, false)
  'abc'
end

def probe(r)
  operand(binding) + '_' + r
end
```

`probe('end')` は `TypeError` を送出します。式を `"#{operand(binding)}_#{r}"` に変えると `"abc_false"` を返します。呼び出したときに `r` が文字列だったことだけでは不十分です。[計測用 MRI](../tool/flow_check/mri/moved.rb) では途中での例外、後続の例外、`+` が記録を追加する場合、分岐で割り込みを発生させる場合を含め、MRI の既定のコンパイル設定と `specialized_instruction: false` で変更前後を各 24 回実行しました。

### 標準ライブラリでの組み合わせ

[グローバル変数の別名までの測定](global-aliases.ja.md#再現手順)に、[文字列について試した 8 個の宣言](after-laws.ja.md)を加えました。

```sh
laws="$laws,utf8:first,utf8:fullpath,utf8:last_match,utf8:join,utf8:sub,utf8:ljust,utf8:r,utf8:f"
```

同じ 35 ファイルで `--lean --commit=all` を実行し、`--verify=all HEAD^..HEAD` で最終版を検証しました。`Style/StringConcatenation` の保留が 16 から 7 に減り、元の Unsafe 347 件のうち 254 件から **263 件**に増えました。ほかの修正と重なって消えた 2 件、残った 82 件、新たに出た 1 件を区別しています。出力の Git tree は `8e467ac074631fec6a4268b0e2a97760f3b263e2` です。

前提付きの 12 ファイルで、変更のある 97 本の ISeq に 146 箇所の変更区間がありました。`site_inventory.rb --require-entries` で、例外ハンドラに入る親を含め 1,535 本、1,656 組の入口について検査できました。うち 100 本に個別の条件が残ります。この測定は `first` や `join` などが該当する式で UTF-8 の文字列を返すと仮定した結果です。実際の引数やエンコーディングがその条件を常に満たすことは確認していません。
