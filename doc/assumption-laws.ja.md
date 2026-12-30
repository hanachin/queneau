# 例外生成、戻り値、数値判定、文字列連結の前提

[Queneau](../README.ja.md) · [`to_s` と前提の考え方](assumptions.ja.md) · [実装前の調査](held-assumptions.ja.md)

[標準ライブラリで保留した 229 件](validation.md#rubocop--a-後に取り込めた--a-の修正)のうち、4 種類の前提を指定すると **48 件**、さらに独自例外や変数、メソッドの名前を宣言すると **104 件** を採用できました。いずれも前提が成立する場合の結果です。

[残る 125 件の内訳](after-laws.ja.md) · [別名と切り出しで追加の 12 件](aliases-and-slices.ja.md) · [前提が成立せず実行結果が変わった例](stdlib-observations.ja.md)

```sh
queneau --assume='exception-construction,non-false:lstat!,numeric-predicates,string-concatenation' --diff
```

`--assume` を省略すると、これらの前提は使いません。カンマ区切りで複数指定でき、オプションを繰り返すと指定をまとめます。`--assume` は無効な Cop を有効にしません。

## どの前提を選ぶか

### 例外を生成する

```sh
queneau --assume=exception-construction --diff
queneau --assume=exception-construction,exception:App::Error --diff
```

`raise ArgumentError.new(msg)` から `raise ArgumentError, msg` への変更では、例外を作る呼び出し方が変わります。`exception-construction` は次の条件を仮定します。

- `raise` が通常の `Kernel#raise` と同じように動作する。
- クラスの `exception` と `new` は、同じ引数で同じ効果と結果を持つ。生成に失敗する場合の例外も含む。
- 生成した例外の引数なしの `exception` は副作用なく自身を返す。独自の `to_str` や呼び出し元の観測などで挙動が変わらない。

組み込みの対象名は `ArgumentError`、`StandardError`、`NotImplementedError`、`RuntimeError`、`TypeError`、`IndexError`、`RangeError`、`ZeroDivisionError`、`IOError`、`EOFError` です。先頭に `::` がある場合も含みます。ほかの名前は `exception:App::Error` などで、先頭の `::` を含めてコードと同じ表記を指定します。同名の定数を別のクラスに束縛できる点は前提に含まれます。

検査対象は引数 0 個または 1 個の `new` と暗黙のレシーバーへの `raise` です。クラスの取得と引数の評価を照合します。引数が変わった場合やブロックが付く場合は保留します。

### 呼び出しが正常に返した値を絞る

```sh
queneau --assume='non-false:lstat!' --diff
```

`s = lstat!` に続く `s && s.file?` と `s&.file?` は、`s` が `nil` なら両方とも `nil` です。`false` の場合、前者は `false` を返し、後者は `false.file?` を呼びます。このため `non-false:lstat!` で足ります。

| 指定 | `nil` を許す | `false` を許す |
| --- | --- | --- |
| `non-false:NAME` | はい | いいえ |
| `non-nil:NAME` | いいえ | はい |
| `truthy:NAME` | いいえ | いいえ |

引数、キーワード、ブロックのないメソッド呼び出しが対象です。呼び出しは両側に残り、正常に返ったときの値だけを絞ります。`non-nil:value` で `x.value&.strip` から `x.value.strip` に変更できます。`non-false:value` では `nil` を除外できないので、この変更は保留します。

### 数値をゼロと比較する

```sh
queneau --assume=numeric-predicates,number:n,number:@offset --diff
```

`numeric-predicates` は `x == 0`、`x > 0`、`x < 0` がそれぞれ `x.zero?`、`x.positive?`、`x.negative?` と同じ真偽値と効果を持つ、通常の数値比較を仮定します。モデルには `Float::NAN` のように大小や等値のどれも成立しない場合も含みます。ゼロを左に置いた `0 < n` で `number:n` を使う場合は現在のローカル変数を読み出す形に限ります。[呼び出しを含む `0 < args.length`](ordered-predicates.ja.md) では、別に `integer-order:length` が必要です。

`0 > sec` の `sec` を現在のローカル変数から読む場合は、[`integer-order:sec` の整数という前提を使う](timeout-comparison.ja.md)こともできます。`numeric-predicates` と組み合わせると `sec.negative?` まで検証できます。比較する式が `sec < 0` から始まる場合には、この組み合わせだけでは足りません。

数値リテラルと `size`、`length`、`bytesize`、`arity`、`to_i` の結果を対象にします。`number:NAME` でローカル変数、インスタンス変数、メソッドの結果を追加できます。[`"hello".each_line` の `size` が `nil` になる例](file-numbers.ja.md#ファイル指定が制限する範囲)は前提の範囲外です。`String#casecmp` は正常時にも `nil` を返せるため、自動では含めません。

`number:NAME` は同じ名前の別の場所にも及びます。たとえば [`number:%` を 4 ファイルで使った例](number-intervals.ja.md)には、整数の剰余と文字列の書式指定の両方がありました。

[`file-number:PATH:NAME`](standalone-numbers.ja.md) は単独で指定できます。この例では `lib/prime.rb` の `%` の結果にだけ通常の数値比較を仮定します。同じファイルの `size` については何も仮定しません。

```sh
queneau --assume=file-number:lib/prime.rb:% --diff
```

- `PATH` は通常のファイルでは実行ディレクトリ、Git のコミット・検証ではリポジトリのルートからの相対パスです。`--stdin PATH` では指定した名前をそのまま照合します。大文字と小文字を区別します。
- パスの各部分には半角英数字と `_`、`.`、`+`、`-` を使えます。区切りは `/` です。空の部分、`.` や `..` だけの部分、ワイルドカードは使えません。
- 同じファイル内で `NAME` が一致する場所すべてが対象です。たとえば `x` ならローカル変数 `x` と `obj.x` の両方に及びます。`@x` は別の名前です。
- 複数のファイルを指定するときは `file-number:` を個別に並べます。同名の `number:` や、同じファイルで同名の `block-number:` とは併用できません。

たとえば `xs.size == 0` は `file-number:lib/a.rb:size` で比較できます。同じファイルでも、`n = xs.size` の後の `n == 0` では読み出す名前は `n` です。`file-number:lib/a.rb:n` なら、そのファイルのすべての `n` に前提が及びます。

[`numeric-predicates` を併用](file-numbers.ja.md)すると、`size` などについて**全ファイル**で前提を置きます。このときは `n = xs.size` の後の `n > 0` など、[両版の命令から代入元を特定できる場合](number-stores.ja.md)は `number:n` を省けます。途中で呼び出しや割り込みなどを挟む場合、外部からその変数を書き換えないことも仮定します。`TracePoint` で実行中のローカル変数を書き換える場合は、代入の直後でもこのモデルの範囲外です。

```sh
queneau --assume=numeric-predicates,block-number:lib/a.rb:run:xs.each_with_index:2:i --diff
```

[`block-number:PATH:METHOD:LOCAL.CALL:POSITION:NAME`](number-scope.ja.md) を使うと、数値の前提をブロックの仮引数一つに限定できます。上の例では `lib/a.rb` の `run` にある `xs.each_with_index` に直接渡すブロックの第 2 引数 `i` です。引数を束縛した後に毎回数値が入っており、外部から書き換えられないことを仮定します。同じ名前への `number:i` との併用はできません。呼び出しを一つに絞れない場合や仮引数に再代入がある場合、この指定は使いません。

### 文字列の連結を補間にする

```sh
queneau --assume=string-concatenation,string:user --diff
queneau --assume=string-concatenation,utf8:path --diff
```

`string-concatenation` は各項が通常の文字列で、`+` と補間でバイト列、エンコーディング、結果の変更可能性、例外や副作用が変わらないことを仮定します。一時オブジェクトの生成回数やメソッドのトレースは観測対象外です。[補間する式が `ObjectSpace` を使って一時文字列を探す例](stdlib-observations.ja.md#補間の途中で一時オブジェクトを観測した場合)では、返り値も変わるため、この前提を使えません。

- `"name=" + user` のように UTF-8 リテラルから始まる場合、`to_s`、`join`、`sub`、`gsub`、`ljust`、`rjust`、`tr` の結果にこの前提を置きます。`string:user` などで対象を追加できます。
- `path + "/"` のように値の読み出しや呼び出しから始まる場合は、さらにその値が UTF-8 であるという宣言 `utf8:path` が必要です。`utf8:NAME` はリテラルから始まる場合にも使えます。

**文字列であることだけでは足りない例** が標準ライブラリの `IPAddr#reverse` にあります。`IPAddr.new("127.0.0.1")` で両方の式を実行すると、結果はいずれも `"1.0.0.127.in-addr.arpa"` で、エンコーディングが変わりました。

```ruby
_reverse + '.in-addr.arpa'  # US-ASCII
"#{_reverse}.in-addr.arpa"  # UTF-8
```

`IPAddr.new("::1")` の `ip6_arpa` と `ip6_int` でも同じ差が出ました。`utf8:_reverse` はこの例で成立しません。次の測定では 3 件とも保留しました。

## 標準ライブラリでの結果

MRI 4.1.0preview2（`30054fe83a`、Prism 2.1.0）、RuboCop 1.93.0、Lean 4.24.0 を使用しました。Ruby 配布物の `lib/*.rb` 35 ファイルのうち、US-ASCII 指定の 3 ファイルを除く 32 ファイルが集計対象です。

`rubocop -a` の後に Unsafe の修正候補が 347 件あり、既定の Queneau が 118 件を採用しました。残る 229 件の修正前後を 1 件ずつ比較しました。「基本指定」は冒頭の 4 指定、「名前を追加」は基本指定に[下記の名前](#再現手順)を足した条件です。2 列の結果は同じ入力に対する別々の測定です。

| Cop | 既定で保留 | 基本指定で追加 | 名前を追加した場合の追加 |
| --- | ---: | ---: | ---: |
| `Style/RaiseArgs` | 64 | 36 | 64 |
| `Style/SafeNavigation` | 21 | 7 | 7 |
| `Style/NumericPredicate` | 21 | 2 | 19 |
| `Style/StringConcatenation` | 30 | 3 | 14 |
| その他 22 Cop | 93 | 0 | 0 |
| 合計 | 229 | **48** | **104** |

これらの Cop 名は結果の集計に使っています。検査器は修正前後の命令列と指定された前提を調べます。

次に、既定の Queneau が収束したコピーを条件ごとに用意し、全 Cop で変更がなくなるまで `--commit -j3` で実行しました。作成したコミットを同じ条件の `--verify` で 1 つずつ再検査し、全件が通りました。

| 条件 | 元の候補からの累計採用 | 全 Cop の周回数 | 追加コミット | 再集計で残った Unsafe |
| --- | ---: | ---: | ---: | ---: |
| 既定まで | 118 / 347（34.0%） | — | — | 229 |
| 基本指定 | 166 / 347（47.8%） | 2 | 4 | 180 |
| 名前を追加 | 222 / 347（64.0%） | 3 | 5 | 123 |

`size > 0` の修正で `Style/ZeroLengthPredicate` の別提案が消えます。名前を追加すると `0 < off` に対する `Style/YodaCondition` の別提案も消えます。この 1 件と 2 件は採用数に含めていません。5 コミット目は `time.rb` で新たに直せた Safe の `Style/RedundantParentheses` です。

名前を追加しても元の 229 件のうち 125 件は個別検査で保留でした。11 件はコメントの違い、114 件は命令列などの違いを説明できなかったものです。`casecmp` や `Timeout` の数値判定、連結の先頭が動的な 15 件、クラス名が `nil` になり得る `PP` の 1 件などを含みます。[RuboCop 本体](safe-autocorrection.ja.md)と[拡張](extensions.ja.md)の反例と対照例 58 組では、どちらの条件でも既定から判定が変わった組はありませんでした。

## 証明の範囲

**実行時にどの型や実装が使われるかは利用者の前提です。** 名前だけを指定する宣言は選択した全ファイルの該当する名前に及びます。`number:s` と `string:s` を指定すれば、それぞれの検査で同じ綴りに対応する前提を使います。レシーバーのクラス、再定義、refinement は推論しません。下の指定は測定用で、個々の宣言の成立は証明していません。

- 通常の比較で保留したときに限り、選んだ種類ごとに Lean 4 が Prism の `ISeq#to_binary` を読み、復元できることを確かめます。コメントなどの必須条件は残ります。`--lean` との併用も可能です。`--compare=node-ids`、`--compare=trace-events` とは併用できません。
- [戻り値の検査](../tool/flow_check/ReturnLaw.lean)では `ReturnLaw.binary` が変更された各本体で宣言と呼び出しの対応を確認します。`ReturnLaw.implies` と [`Contracts.conditional`](../tool/flow_check/CallContracts.lean) により、宣言が成立すれば[分岐の実行モデル](guard-flow.ja.md)で必要な条件を満たします。単独の戻り値の検査では 1 本体につき 1 箇所の呼び出しを扱います。
- 例外生成、数値判定、文字列連結は、両側を `specialized_instruction: false` でコンパイルして `send` の形を揃えます。[命令と参照の対応](../tool/flow_check/SiteProgram.lean)を取り、[変更前後の命令パターン](../tool/flow_check/SiteLaws.lean)、変更外の命令、分岐先、例外処理の範囲、引数の入口などを照合します。途中に飛び込む経路や説明できない変更があれば保留します。
- [`Site.binary_windows`](../tool/flow_check/SiteMeaning.lean) は検査に通った各変更区間について、入口で `Ready` が成立すれば抽象状態の実行結果が等しいことと、区間をまとめた後の周囲の構造の一致を示します。同種の変更は 1 本体あたり最大 128 箇所まで扱えます。実際の MRI がすべての入口でこの前提を満たすことや、変更後のプログラム全体の実行が同じになることまでは証明していません。

複数の前提を指定した場合、種類ごとの検査で通らなかった差分について、[同じファイルで前提を組み合わせて検証](aliases-and-slices.ja.md#234-件を-1-コミットで検証)します。例外の引数の中にある文字列連結の変更や、戻り値の条件が必要な分岐にも対応します。変更前と最終版の直接比較で説明できない部分が残ると、個別の修正が通っていても一括検証は通りません。`--verify` はコミットの `Assumptions` 行を前提として読み込まず、実行時に渡した指定だけを使います。

## 再現手順

[保留 229 件の抽出](held-assumptions.ja.md#再現手順)と同じ `root`、`sample`、`out`、`real.jsonl` を使います。`sample` は `rubocop -a` と既定の Queneau が収束した入力です。測定中のコミットは新しい作業用ディレクトリにだけ作ります。`$out/named.path` に収束したコピーの絶対パスを残します。

```sh
cd "$root"
export BUNDLE_GEMFILE="$root/Gemfile"
basic='exception-construction,non-false:lstat!,numeric-predicates,string-concatenation'
classes='exception:ResolvError,exception:Config::NXDomain,exception:Config::OtherResolvError,exception:RequestError,exception:DecodeError,exception:EncodeError'
numbers='number:s,number:@addr,number:addr,number:prefixlen,number:i,number:priority,number:b,number:%,number:off,number:seconds,number:fraction_digits'
strings='string:pack,string:s,string:pretty_head,string:arg,string:line'
for profile in basic named; do
  laws=$basic
  if [ "$profile" = named ]; then laws="$basic,$classes,$numbers,$strings"; fi
  bundle exec ruby tool/cop_audit/assumptions.rb --assume="$laws" \
    "$out/real.jsonl" > "$out/$profile.jsonl"
  jq -r .after "$out/$profile.jsonl" | sort | uniq -c
  bundle exec ruby tool/cop_audit/assumptions.rb --assume="$laws" \
    test/fixtures/autocorrection/core.jsonl test/fixtures/autocorrection/extensions.jsonl \
    | jq -s 'map(select(.before != .after)) | length'
  (
    cd "$(mktemp -d)" || exit 1
    pwd > "$out/$profile.path"
    cp -R "$sample/lib" "$sample/.rubocop.yml" .
    git init -q -b main
    git config user.name 'Queneau audit'
    git config user.email 'audit@localhost'
    git add .
    git commit -qm input
    base=$(git rev-parse HEAD)
    bundle exec "$root/exe/queneau" --commit -j3 --assume="$laws" > "$out/$profile-run.jsonl"
    bundle exec "$root/exe/queneau" --verify "$base..HEAD" -j3 --assume="$laws"
    bundle exec rubocop --no-parallel --cache false --format json > "$out/$profile-lint.json" || test $? -eq 1
    jq '[.files[] | select(.path | test("/(erb|mkmf|securerandom)\\.rb$") | not)
        | .offenses[] | select(.correction.safe == false)] | length' "$out/$profile-lint.json"
  )
done
```
