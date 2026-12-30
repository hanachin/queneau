<p align="center">
  <img src="queneau.svg" alt="Queneau" width="156" height="156">
</p>

# Queneau

[English](README.md)

Queneau は MRI 4.1 で `rubocop -a` の代わりに使える自動修正ツールです。`rubocop -A` が提案する Unsafe な修正も、修正前後のコードを比較して取り込めます。

[判定の仕組み](#判定の仕組み) · [インストール](#インストール) · [RuboCop の設定](#rubocop-の設定) · [差分を見る](#差分を見る) · [ファイルを直す](#ファイルを直す) · [コミットを作る](#コミットを作る) · [コミットを検証する](#コミットを検証する) · [比較オプション](#比較オプション)

## 判定の仕組み

`rubocop -a` は RuboCop が Safe と分類した修正を適用します。Queneau は **同じ Cop の修正でも、箇所ごとに採用するかどうかを判断します。**

既定では、まず Prism で修正前後の構文木を比較し、違いがあれば Ruby の命令列を比較します。どちらかが一致し、[共通の条件](#既定の比較条件)も満たせば採用します。採用したコードが次の比較の基準になります。

<details>
<summary>修正を試す順序と判定例</summary>

```mermaid
flowchart TD
    A["1 ファイルで 1 Cop の<br/>修正をまとめて試す"] --> B{"比較結果は一致するか"}
    B -->|一致| C["修正後のファイルを<br/>次の比較の基準にする"]
    B -->|不一致| D["違反ごとに修正を試す"]
    D -->|一致| C
    D -->|不一致| G["同じ Cop に続きの修正案があれば<br/>最後に採用した版と比較"]
    G -->|一致| C
    G -->|一致する案がない| E["保留して理由を記録"]
    C --> F["修正後に再調査"]
```

1 ファイル内の同じ Cop の修正をまとめて試し、条件を満たさなければ先頭から一つずつ試します。1 件採用すると修正案を作り直します。個別の検査は前回採用した順番から再開し、末尾まで進むと先頭に戻って保留した候補も調べます。

RuboCop が一つの式を何回かに分けて直すことがあります。まとめた案も個別の案も一致しなければ、[続きの案](doc/repeated-reads.ja.md#途中案を採用できなくても完成案が通る例)を最後に採用した版と直接比較します。保留した途中案がファイルに書き込まれることはありません。

同じ Cop で直せる箇所がなくなると次の Cop に進み、全 Cop を 1 周して変更がなくなるまで繰り返します。

- 通常の整形で変わる位置情報は比較しません。たとえば、空行の削除で `__LINE__` の値が変わっても修正を採用できます。
- コードの振る舞いに影響しやすい情報は比較します。たとえば、文字列リテラルを凍結する `# frozen_string_literal: true` が消える修正は保留します。

[RuboCop 1.93.0 で検証した 62 例](doc/safe-autocorrection.ja.md)では、`rubocop -a` の前後で戻り値や例外、ツールの出力が変わった例を、Queneau が採用したものも含めて紹介しています。[RSpec と Rails の検証記録](doc/extensions.ja.md)では、両拡張の `-a` と `-A` の結果を比較しています。

</details>

## インストール

```sh
bundle add queneau --group=development --require=false
```

または

```sh
gem install queneau
```

## RuboCop の設定

**プロジェクトの `.rubocop.yml` をそのまま使えます。** Queneau 専用の設定ファイルは不要です。

サブディレクトリの設定や `.rubocop_todo.yml` から継承した除外も反映します。`--only` を指定した場合も、無効にした Cop や `AutoCorrect: false` を指定した Cop では修正しません。`Exclude` や `# rubocop:disable` も有効です。

- 通常の実行では、`--stdin` や `--diff` を含め、手元の設定を使います。
- `--head` は HEAD の設定を、`--commit` はコミット先のブランチの設定を使います。
- `--verify` は Git に保存されたコードを直接比較するので、RuboCop の設定を読みません。

## 差分を見る

`--diff` はファイルを変更せず、採用できる修正の差分を標準出力に、判定ログを標準エラーに出します。

```sh
queneau --diff
```

`queneau --head --diff` は、HEAD にあるコードに修正を適用した場合の差分を表示します。

差分が空でも、違反が残っていることがあります。RuboCop が Safe と分類した修正も、比較条件を満たさなければ保留になります。

### 採用や保留の理由を確認する

```sh
queneau --preview --explain
```

`--explain` は判定ログの `explanation` に、修正ごとに何が一致したか、どこで検査が止まったかを記録します。`--lean` では、分岐から分かったことや、指定した前提のうち採用に使ったものも確認できます。`--diff` や `--stdin` では説明は標準エラーに出ます。[出力例と読み方](doc/explain.ja.md)

<details>
<summary>判定ログ、終了コード、エラーの調べ方</summary>

`queneau --preview > decisions.jsonl` で、ファイルを直さずに判定結果を 1 行ずつ JSON で保存できます。`--dry-run` も同じ動作です。

- 最後の `complete` には対象ファイル数、スキップ数、修正をまとめた回数、コミット数が出ます。手元のファイルや標準入力では `changed` に変更ファイル数、Git を使う処理では `tree` に最終結果のツリー ID が入ります。
- `decision` はファイルと Cop ごとの判定です。`matched` は採用、`partial` は一部採用、`held` は保留を表します。`pending` は残った修正候補の数、`reason` は `ISeq`、`AST`、`comments`、`warnings` など、違いのあった項目です。`unsafe: true` は RuboCop が Unsafe と分類した修正が候補に含まれる印です。
- `matched_by` には、最後に採用した修正で最初に一致した組み合わせが `prism_ast`、`parsey_ast`、`prism_iseq`、`parsey_iseq` のいずれかで記録されます。`flow` を選んだ場合は `prism_flow`、`parsey_flow` もあります。`--verify` ではファイルごとに結果が出ます。
- 終了コード `0` は処理の完了を示します。保留やスキップがあっても `0` です。引数の誤り、処理エラー、再検証の失敗は `2` です。詳細は `QUENEAU_DEBUG=1` で表示されます。
- `skipped` には検査できなかった理由が出ます。対象は UTF-8、改行 LF、BOM・NUL・`__END__` を含まない Ruby ファイルです。シンボリックリンクや埋め込みテンプレートは対象外です。ハードリンクの書き換えは拒否します。書き込みエラーが起きると、それまでに更新したファイルだけ変更が残ることがあります。
- 修正の繰り返しで元の状態に戻ったり、上限を超えたりすると、新しいブランチを作る前に止まります。既定の上限は `--max-passes` が最終確認を含む 20 周、`--max-attempts` が 1 周につき 1 ファイル・1 Cop あたり 4096 案です。

RuboCop の設定やプラグイン、Git のフィルターやフックがコードを実行することがあります。

</details>

## ファイルを直す

`queneau` は既定でファイルを直接書き換えます。パスを省くと、現在のディレクトリ以下を調べます。未コミットの変更や未追跡ファイルも対象です。

```sh
queneau lib/user.rb
```

複数のファイルやディレクトリも指定できます。

```sh
queneau lib spec
```

`--only` で対象の Cop を絞れます。複数の Cop は正式名をカンマで区切って指定します。

```sh
queneau --only Style/AndOr,Style/StringLiterals
```

### 標準入力

`--stdin PATH` は標準入力からコードを読み、修正後のコードを標準出力に、判定ログを標準エラーに出します。

```sh
printf '%s\n' 'p "hello"' | queneau --stdin lib/user.rb
```

パスは適用する設定と除外の判定に使います。ファイルは存在しなくてもよく、書き換えも行いません。対象外の入力はそのまま返します。`queneau -` ではパスを `stdin.rb` として扱います。

### 並列に実行する

既定の並列数は CPU 数です。`queneau -j4` または `queneau --jobs 4` で同時に処理するファイルを最大 4 件に制限できます。

## コミットを作る

`--commit` は、現在のブランチに **Cop ごとに 1 つずつ**コミットを作ります。

```sh
queneau --commit
```

リポジトリ全体のコミット済みのコードが対象です。ステージ済みの変更を含め、未コミットの変更や未追跡ファイルは入りません。

| 指定 | 動作 |
| --- | --- |
| `--commit` または `--commit=cop` | 同じ Cop で直した複数ファイルの修正を 1 コミットにまとめる |
| `--commit=all` | 全 Cop の修正を 1 コミットにまとめる |
| `--branch NAME` | どちらのモードでもコミット先を指定できる。新規ブランチは HEAD、既存ブランチはその先端から始める |

現在のブランチにコミットすると、検証後に手元のファイルも更新します。更新対象に未コミットの変更があると停止します。`queneau --commit --branch queneau/style` のように別のローカルブランチを指定すると、手元のファイルは変わりません。

コミットごとに、親からの差分全体も同じ設定で検証します。[個々の修正が通っても、まとめた差分が通らない場合](doc/number-validation.ja.md#65-宣言で履歴を作り直した場合)は、ブランチを更新せずに終了します。

別の Cop がコードを直した後で、同じ Cop がさらに修正できることがあります。`--commit=cop` では、追加の修正は別のコミットになります。

## コミットを検証する

`--verify` はコミット済みの変更を読み取り、ファイル、インデックス、ブランチを変更しません。`--commit` とは別に実行します。

| コマンド | 検証する差分 |
| --- | --- |
| `queneau --verify` | HEAD とその親 |
| `queneau --verify main` または `queneau --verify=cop main` | `main..HEAD` の各コミットとその親。新しい順に検証 |
| `queneau --verify=all main` | `main` と HEAD の差分全体 |
| `queneau --verify main..cleanup` | ブランチを切り替えずに、`main` 以降の `cleanup` の各コミットとその親 |

起点のコミット自体は対象外です。マージを含まない直線の履歴を指定できます。特定の 1 件だけを調べる場合は `queneau --verify REV^..REV`、直近の 1 件は `queneau --verify HEAD` でも検証できます。

たとえば、最初の修正で構文木が一致し、次の修正で命令列が一致すると、各コミットは検証に通っても差分全体では通らないことがあります。逆に、途中の変更を後で打ち消すと、差分全体だけが検証に通ることもあります。1 コミットにまとめた後は途中の版が残らないため、どちらのモードでも同じ 2 つの版を比較します。

検証に成功すると、比較したコミットの組ごとに、2 つのコミット ID とファイルごとの結果が 1 行の JSON で出ます。不一致があればその時点で停止し、終了コード `2` を返します。Lean を使うときは範囲全体の検証が終わってから成功のログをまとめて出します。`--explain` を付けると、履歴から再検査した根拠をファイルごとに確認できます。

## 比較オプション

`--verify` は検証時に指定した比較条件を使います。たとえば `flow` を加えて作ったコミットを同じ条件で検証するコマンドは `queneau --verify --sources=ast,iseq,flow` です。

### 既定の比較条件

| 比較対象 | 一致が必要な内容 | 無視する違い |
| --- | --- | --- |
| コメント（すべての比較に共通） | 空でないコメントの本文、件数、順序。マジックコメントのキーと値、ファイル先頭の `#!` 行 | 位置、空の `#` コメント、本文の前後の空白 |
| 構文木（AST） | 式や文の構造、変数名、リテラルの値（`0.0` と `-0.0` の区別を含む） | ソース上の位置、ノード ID |
| 命令列（ISeq） | メソッドやブロック内を含む命令とその引数、リテラルの値、例外処理、呼び出しフラグなど | `source_hash`、行と列の位置、ノード ID、行トレースイベント、ローカル変数表の名前 |

構文解析時の警告や `__LINE__` の値も既定では比較しません。

### `--compare` で比較項目を追加する

指定した項目に違いがあれば、通常なら採用する修正も保留します。

```console
$ echo 'p proc { |price| 0 }.parameters' | queneau -
p proc { |_price| 0 }.parameters

$ echo 'p proc { |price| 0 }.parameters' | queneau --compare=local-variable-names -
p proc { |price| 0 }.parameters
```

複数の項目は `--compare=warnings,line-numbers` のようにカンマで区切ります。

| 項目 | 一致が必要な内容 | 指定すると保留になる例 |
| --- | --- | --- |
| `warnings` | Prism の警告の種類、レベル、メッセージ、件数、順序。位置は問わない | `end` の位置を揃えてインデントの警告が消える |
| `empty-comments` | 空の `#` コメントを含む件数と順序 | `#` だけの行を削除する |
| `comment-whitespace` | コメント本文の前後の空白。空コメントも対象にするには `empty-comments` を併用 | `#hello` を `# hello` にする |
| `line-numbers` | ソースに現れる順に比較した `__LINE__` の値 | `puts __LINE__` の前の空行を削除する |
| `local-variable-names` | 仮引数や例外を受け取る変数を含むローカル変数名 | `def f(x) = 1` の未使用の引数を `_x` に改名する |
| `node-ids` | 命令列全体の `node_id` と各命令の `node_ids` | `p (1)` を `p 1` にしてノード ID が変わる |
| `trace-events` | 各命令で発生する行トレースイベント。行番号は問わない | 複数行の `if` を後置 `if` にして `TracePoint` の行イベントが 2 回から 1 回に減る |

`node-ids` と `trace-events` は命令列に付随する情報を比較します。どちらかを指定すると `iseq` だけを使います。`--sources` から `iseq` を外している場合はエラーになります。

### `--ignore` で命令列の比較から項目を外す

指定した項目だけが異なる場合は、通常なら保留する修正も採用します。

```console
$ echo 'price()' | queneau -
price()

$ echo 'price()' | queneau --ignore=vcall -
price
```

| 項目 | 比較から外す内容 | 指定すると採用できる例 |
| --- | --- | --- |
| `vcall` | 命令列の `VCALL` フラグのみ。メソッド名、引数、ほかのフラグ、構文木は引き続き同じ条件で比較する | `price()` を `price` にする。未定義の場合、例外が `NoMethodError` から `NameError` に変わる |

### 比較する情報源とパーサーを選ぶ

[parse.y と Prism で判定が分かれ、Prism でだけ実行結果が変わった例](doc/iseq-parsers.ja.md)があります。そのため、既定では MRI 4.1 の標準パーサーである Prism だけを使います。

| オプション | 選べる値 | 既定値 |
| --- | --- | --- |
| `--sources` | 構文木 `ast`、命令列 `iseq`、制御フロー `flow` | `ast,iseq` |
| `--parsers` | `prism`、`parse.y` | `prism` |

複数の値はカンマで区切ります。情報源を指定順に選び、それぞれの情報源でパーサーを指定順に試します。最初の一致で比較を終えます。たとえば `--sources=iseq,ast` では命令列を先に比較します。`--parsers=prism,parse.y` では、**どちらか一方のパーサーで一致すれば採用します。**

### 制御フローを比較する（実験的機能）

```sh
queneau --sources=ast,iseq,flow --diff
```

`flow` を最後に加えると、構文木と命令列のどちらも一致しなかった修正で、実行時にたどる命令を比較します。たとえばメソッド末尾の `return 42` を `42` に変えると、到達しない命令が消えることがあります。実行できるすべての経路で命令と引数が対応すれば、この修正を採用できます。

ジャンプ命令と条件分岐の向きも比較します。変更された命令列に例外処理表や未対応の命令がある場合は保留します。`--sources=flow` だけを指定すると、制御フローの一致が必須になります。[実験結果と制限](doc/control-flow.md#双模倣による比較)

### すべての修正を Lean 4 でも検査する

```sh
queneau --lean --diff
queneau --lean --verify
```

`--lean` は MRI の `ISeq#to_binary` が返す修正前後のバイナリをそのまま Lean 4 に渡します。Lean は読み取った内容から元のバイナリを復元できることを確かめ、位置情報などを除いて命令列を照合します。Prism の `iseq,flow` の順で比較し、ローカル変数名、`__LINE__` の値、`price` と `price()` の呼び出し方の違いも保ちます。`ast`、`parse.y`、`--ignore` は併用できません。

このモードは 64 ビットのリトルエンディアン環境に対応します。初回は [Lean 4.24.0](https://lean-lang.org/install/) の Lake で gem 同梱の検査器をビルドし、次回から再利用します。`--lean=PATH` でビルド済みの実行ファイルも指定できます。検査器に異常があれば、ファイルやブランチを更新する前に停止します。

証明の対象は、受理したバイナリの復元、正規化で保持する情報、命令列の実行経路です。自身のソースを読み直したり、位置情報を参照したりするコードの動作は変わることがあります。[証明の範囲と実測結果](doc/lean-flow.md)

### 値が分かる分岐も比較する（実験的機能）

```sh
queneau --lean --sources=iseq,flow,guards --diff
```

`guards` は、分岐を通った時点で分かる値の性質を使います。たとえば `if x` の直後の `x&.foo` は、同じローカル変数を読み直すだけなら `x.foo` に変えられます。[多重代入の分割や末尾の `return` の削除](doc/frame-moves.ja.md)も一部検査できます。未知のメソッドの戻り値は推測しません。行トレースから変数を変更する処理などは対象外です。[判定の条件と実測結果](doc/guard-flow.ja.md)

### 型情報を参照する（実験的機能）

```sh
queneau --lean --types=rbs --preview --explain
queneau --lean --trust=rbs:Session#current_user:non-nil --diff
```

`--types` は、命令列の検査で足りない条件を RBS、Spinel、TypeProf に問い合わせます。型情報を参照しただけでは修正を採用しません。

`--trust` は、出典、メソッド、戻り値の性質を指定して前提を許可します。2 行目では、`Session` 内で `self` に送る `current_user` が該当する実装を呼び、署名のとおり正常に戻るときは `nil` を返さないと仮定します。この許可は同じクラスの引数なしの呼び出しに限ります。`lookup(id)` のように必須の引数を 1 個そのまま渡す場合は `rbs:Session#lookup/1:non-nil` と指定します。[対応する版、署名の例、検査の範囲](doc/type-evidence.ja.md#使い方と適用範囲)

### Ruby の振る舞いに前提を置く（実験的機能）

`--assume` で前提を選ぶと、通常の比較で保留した修正を Lean 4 がその前提の下で再検査します。既定ではどの前提も使いません。

```sh
queneau --assume=exception-construction,numeric-predicates --diff
queneau --assume='non-false:lstat!' --diff
queneau --assume=string-concatenation,utf8:path --diff
```

| 指定 | 前提 | 採用できる修正の例 |
| --- | --- | --- |
| `exception-construction` | 対象の例外クラスと `raise` が標準の方法で例外を生成する | `raise ArgumentError.new(msg)` → `raise ArgumentError, msg` |
| `non-false:lstat!` | 引数なしの `lstat!` は `nil` を返すことがあっても `false` は返さない | `s = lstat!` の後の `s && s.file?` → `s&.file?` |
| [`non-nil:fetch/1`](doc/repeated-reads.ja.md#引数とブロックを区別する) | 位置引数が一つでブロックのない `fetch` は `nil` を返さない | `x.fetch(k)&.run` → `x.fetch(k).run` |
| [`non-nil:one/0/block`](doc/repeated-reads.ja.md#引数とブロックを区別する) | 位置引数がなくブロックを直接渡した `one` は `nil` を返さない | `x.one { work }&.run` → `x.one { work }.run` |
| [`non-nil:one/0/blockarg`](doc/repeated-reads.ja.md#先にある分岐の飛び先が変わる場合) | 位置引数がなく `&` で引数を渡した `one` は `&nil` の場合も `nil` を返さない | `x.one(&callback)&.run` → `x.one(&callback).run` |
| `sync-yield:map,yield-non-false:map:x` | `map` は同期的にブロックを呼び、引数 `x` は毎回 `false` 以外 | `x && x.foo` → `x&.foo` |
| `sync-yield:map,yield-truthy:map:x` | 同じ呼び出し方で、`x` は毎回 `nil` でも `false` でもない | `x.foo if x` → `x&.foo` |
| [`integer-order:mon`](doc/integer-order.ja.md) | `mon` は整数で、整数リテラルとの比較が通常の整数の順序に従う | `12 < mon` → `mon > 12` |
| [`numeric-predicates`](doc/number-stores.ja.md) | 全ファイルで `size` などの戻り値を数値として比較でき、代入先を外部から書き換えない | `n = xs.size` に続く `n > 0` → `n.positive?` |
| [`numeric-predicates,integer-order:sec`](doc/timeout-comparison.ja.md) | この比較で読むローカル変数 `sec` は整数で、比較と述語が通常の整数演算として動作する | `0 > sec` → `sec.negative?` |
| [`numeric-predicates,file-number:lib/prime.rb:%`](doc/file-numbers.ja.md) | `lib/prime.rb` に限り、比較に使う `%` の戻り値も数値として扱える | `n % 7 == 0` → `(n % 7).zero?` |
| [`numeric-predicates,block-number:lib/a.rb:run:xs.each_with_index:2:i`](doc/number-scope.ja.md) | 指定したブロックの第 2 引数 `i` に毎回数値が入り、外部から書き換えられない | `i == 0` → `i.zero?` |
| `string-concatenation,utf8:path` | `path` は UTF-8 の文字列で、連結と補間で値や副作用が変わらない | `path + "/"` → `"#{path}/"` |
| `program-name-alias` | `$0` と `$PROGRAM_NAME` は同じ変数を読み出す | `File.basename($0)` → `File.basename($PROGRAM_NAME)` |
| [`global-alias:$!:$ERROR_INFO`](doc/global-aliases.ja.md) | 読むたびに既に同じ保存先を参照する。`require 'English'` の追加は対象外 | `warn($!)` → `warn($ERROR_INFO)` |
| `hash-key-alias` | `has_key?` と `key?` は同じ Hash の実装を呼び、名前の違いは観測されない | `h.has_key?(k)` → `h.key?(k)` |
| [`method-alias:Integer:day:days`](doc/extensions.ja.md#メソッドの別名を指定する) | 整数リテラルでは両方の名前が同じ実装を呼び、呼び出した名前で動作が変わらない | `1.days.ago` → `1.day.ago` |
| [`identity:Integer:to_i`](doc/identity.ja.md) | 受け手がちょうど `Integer` なら `to_i` は副作用、例外、割り込み確認なしで自身を返す | `42.to_i` → `42` |
| [`returns:to_i:Integer,identity:Integer:to_i`](doc/identity.ja.md) | `to_i` が正常に返す値はちょうど `Integer` なので、2 回目の呼び出しに上の条件を使える | `x.to_i.to_i` → `x.to_i` |
| [`returns:Hash.new/1:Hash,identity:Hash:to_h`](doc/identity.ja.md#戻り値の宣言を絞る) | `Hash.new` に位置引数が一つなら結果はちょうど `Hash` で、`to_h` は何も変えずに自身を返す | `Hash.new(0).to_h` → `Hash.new(0)` |
| [`truthy:local:x`](doc/repeated-reads.ja.md) | 判定する位置でローカル変数 `x` が `nil` でも `false` でもない | `x.run if x` → `x&.run` |
| [`pure:source,non-false:source`](doc/repeated-reads.ja.md) | `source` を続けて呼んでも副作用がなく同じ値を返し、その値は `false` ではない。`nil` は許す | `source && source.run` → `source&.run` |
| [`pure:[]/1,truthy:[]/1`](doc/repeated-reads.ja.md#引数を含む呼び出しを読み直す場合) | 引数一つの `[]` に副作用がなく、何度読んでも同じ値を返し、`nil` と `false` を返さない | `x[k].run if x[k]` → `x[k]&.run` |
| [`preserved-stack`](doc/guard-flow.ja.md#合流点に届く値) | 割り込みから正常に復帰したとき、演算用スタック上の値が保たれる。ローカル変数は変わってもよい | `y = x ? false : 1` の後の `y&.name` → `y.name` |
| [`unobserved-branch-polls`](doc/branch-polls.ja.md#真偽の両方があり得る場合) | [検査が指定した分岐](doc/branch-polls.ja.md#複数の条件を短絡評価する場合)の割り込み確認は前後とも作用せず、対応づけた確認では値のコピーを観測しない。例の `x` はローカル変数 | `x ? x : fallback` → `x \|\| fallback` |
| [`non-false:local:x,unobserved-branch-polls`](doc/branch-polls.ja.md#条件を省いた呼び出しを元の版と比べる) | 変数 `x` は `nil` でもよいが `false` にならず、割り込み確認の違いが作用しない | `x.run if x` → `x&.run` |
| [`nil-result:respond_to?/sym/work:false,unobserved-branch-polls`](doc/branch-polls.ja.md#nil-への呼び出しが増える場合) | `nil.respond_to?(:work)` が観測できる作用を起こさず `false` を返し、省かれる分岐の割り込み確認も作用しない | `if x&.respond_to?(:work)` → `if x.respond_to?(:work)` |
| [`boolean:ready?,unobserved-branch-polls`](doc/branch-polls.ja.md#条件式から真偽値を取り出す場合) | `ready?` が正常に返す値は `true` か `false`。消える分岐の割り込み確認は状態を変えず、回数を観測しない | `ready? ? true : false` → `ready?` |
| [`truthy:to_s,unobserved-branch-polls`](doc/branch-polls.ja.md) | `to_s` が正常に返す値は真で、消える分岐の割り込み確認は状態を変えず、回数を観測しない | `x.to_s or fallback` → `x.to_s` |
| [`stable-read:@sum,unobserved-branch-polls,unobserved-forward-jumps`](doc/stable-reads.ja.md) | `@sum` の読み取りは副作用も例外もなく、条件式の前後で同じ値を返す。 | `if ready?` の各分岐で `@sum +=` → `@sum += if ready? … end` |
| [`closed-captures,unobserved-forward-jumps`](doc/forward-jumps.ja.md#ローカル変数に代入する場合) | Proc の共有時に再代入情報を参照できるのはファイル内で捕捉された変数だけ。片側の前方ジャンプで割り込みが届かず、回数を観測しない | `if c then x = 1 else x = 2 end` → `x = if c then 1 else 2 end` |
| [`unobserved-forward-jumps`](doc/forward-jumps.ja.md) | 片側にだけある前方ジャンプの割り込み確認は状態を変えず、確認回数を観測しない | `if c then $x = 1 else $x = 2 end` → `$x = if c then 1 else 2 end` |
| [`unobserved-repeat:fetch,non-false:fetch`](doc/repeated-reads.ja.md#最初の読み取りで状態が変わる場合) | 初回に状態が変わっても、真と扱われる値が返れば 2 回目も同じ値を返し、追加の作用や内部の割り込み確認を観測しない | `fetch && fetch.succ` → `fetch&.succ` |
| [`nil-comparison,unobserved-branch-polls`](doc/repeated-reads.ja.md#false-も呼び出しの対象になる場合) | `nil?` が副作用なしで通常どおりに動き、割り込み確認の違いを観測しない。`false` ならどちらも `run` を呼ぶ | `x.run unless x.nil?` → `x&.run` |
| [`non-nil:local:x,nil-comparison,boolean-negation`](doc/repeated-reads.ja.md#条件にメソッド呼び出しがある場合) | ローカル変数 `x` は `false` でもよいが `nil` にはならず、二つの判定は通常どおりに動作する | `x.to_s if !x.nil?` → `x&.to_s` |
| `non-false:local:x` | 読み出したローカル変数 `x` は `false` ではない | `x && x.run` → `x&.run` |
| [`nil-comparison`](doc/predicate-observations.ja.md) | `nil?` と `nil` を右辺に置いた比較が、副作用なしで通常の真偽値を返す | `x == nil` → `x.nil?` |
| `boolean-negation` | `!` が副作用なしで真偽を反転する | `!work; done` → `work; done` |
| [`array-index`](doc/array-index.ja.md) | 通常の配列で長さが安定し、添字計算に観測できる副作用がない。どの配列長でも同じ位置を選ぶ場合に限る | `a[0...a.size - 2]` → `a[0...-2]` |
| `endless-slice` | 配列か文字列を整数位置から切り出し、範囲の生成に副作用がない | `a[i..-1]` → `a[i..]` |
| [`literal-interpolation`](doc/interpolation.ja.md) | 定数が通常の書式で文字列になり、途中の変換に観測できる副作用がなく、文字コードに互換性がある | `"#{name}/#{42}"` → `"#{name}/42"` |
| `string-conversion` | `to_s` は文字列を返し、通常の文字列では副作用なく自身を返す | `x.to_s&.strip` → `x.to_s.strip`、`'hello'.to_s` → `'hello'` |

`sync-yield:map` は、`map` がブロックを持ち出さず、前の呼び出しが終わってから次を呼び、脱出や例外をそのまま伝えるという前提です。メソッド名で指定するため、遅延評価する `xs.lazy.map` にも同じ前提が及びます。引数の条件は呼び出すたびに必要です。[通常のブロックと、`rescue`・`ensure` を含む場合の判定例](doc/repeated-yields.ja.md)

同じメソッドの中で複数の前提を組み合わせられます。[分岐の両側をまとめて直す例](doc/forward-jumps.ja.md#同じメソッド内で別の修正と組み合わせる場合)もあります。`--lean --sources=iseq,flow,guards` では、多重代入の分割と別のメソッドの修正をまとめて検証できます。[`optparse.rb` の例](doc/mixed-frames.ja.md#それぞれの変更に必要な前提)で `numeric-predicates` が必要なのは、`< 0` を `.negative?` に変える箇所だけです。

`--commit=all` と `--verify=all` は変更前と最終版を直接比較します。[標準ライブラリで 234 件を一括検証した記録](doc/aliases-and-slices.ja.md#234-件を-1-コミットで検証) · [複数の修正を含む命令列で Lean が証明すること](doc/whole-iseq.ja.md)

名前で指定した前提は、対象ファイル内でその名前に一致するすべての該当箇所に及びます。既定値が `false` なのに `non-false` を指定した場合など、[定数と前提の矛盾](doc/entry-conditions.ja.md#定数と前提が矛盾する場合)が分かる修正は保留します。Queneau は実行時の型や [refinement による再定義](doc/safe-autocorrection.ja.md#refinements-と-to_s)を確認しません。

`--lean` を付けずに使えます。初回のビルドには同じ Lake が必要です。`--verify` でも前提を明示します。[指定できる名前と標準ライブラリでの測定結果](doc/assumption-laws.ja.md) · [別名と切り出しの検証](doc/aliases-and-slices.ja.md) · [前提が成り立たない例](doc/stdlib-observations.ja.md) · [`to_s` の検証](doc/assumptions.ja.md#string-conversion)

## アーキテクチャ

```mermaid
flowchart TD
    CLI["CLI"] --> R["Runner<br/>Cop ごとに処理を繰り返す"]
    R --> S["Selector"]
    S --> I["Inspector<br/>RuboCop の修正案"]
    S --> V["VerificationPool と Verifier<br/>修正前後を比較"]
    R --> W["WorkingFiles<br/>ファイルと標準入力"]
    R --> G["GitRun と Repository<br/>HEAD とコミット"]
    W -->|各修正を再検証| V
    G -->|各修正とコミットする差分を検証| V
    V --> A["構文木の比較"]
    V --> B["ISeq の読み取り"]
    B --> E["命令列の比較"]
    B --> F["flow 指定時は命令の対応表を作成・検査"]
    V -->|--lean| L["MRI のバイナリを Lean が読み取り、正規化・比較"]
    V -->|--assume| L
    G --> T["CommitTarget<br/>ローカルブランチを更新"]
    CLI -->|--verify| H["CommitHistory と Repository"]
    H --> V
```

並列実行では複数の RuboCop プロセスを使い回して修正案を作り、MRI の Ractor で検証します。MRI 4.1 の Ractor API は実験段階です。並列でも判定ログとコミットの順序を保ちます。[35 ファイルでの比較](doc/validation.md)では、`-j1` と `-j4` で判定結果も最終的なファイル内容も一致しました。

[調査結果と検証の設計](doc/design.ja.md)

## 開発について

Queneau ではプルリクエストを受け付けていません。開発環境の構築、テスト、リリースの手順は [CONTRIBUTING.md](CONTRIBUTING.md) にまとめています。

[標準ライブラリでの検証結果](doc/validation.md) · [MIT License](LICENSE)
