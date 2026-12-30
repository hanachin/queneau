# 外部の型情報をどこまで信頼するか

[開発計画](plan.ja.md)の工程 3 と [工程 10](argument-evidence.ja.md)。**型情報を得ることと、それを仮定として採用することを分ける。** `--lean` を使う場合に限り、RBS、Spinel、TypeProf による照合を選べる。外部連携の既定は無効。[測定方法と結果](evidence-progress.ja.md#工程-3-呼び出しごとに外部の根拠を検査する)では、既存の入力と署名を加えた実験用の入力を別々に扱った。

## `--sources` との関係

現行の [`--sources`](../lib/queneau/comparison_options.rb) は、修正前後の何を比較するかを選ぶ。通常は Prism の `ast,iseq` を[順に試し、最初の一致で止まる](../lib/queneau/verifier.rb)。`--lean` では既定が `iseq,flow` になり、`guards` も選べる。順序は信頼度を表さない。AST の一致と命令列の一致で検査できる差は異なる。

[後述の例](#推論結果が一致しても例外が増える例)では TypeProf が出力した署名がすべて一致し、修正後だけ例外が発生した。そこで **`--sources` に型解析器を追加しない**。Lean が修正の検査に必要とした条件に限って、次のように使う。

| 根拠の使い方 | 例 | 正しさが何に依存するか |
| --- | --- | --- |
| 修正前後を直接比較する | 正規化した ISeq の一致 | MRI のコンパイル結果、選んだ観測と比較処理。Lean の定理が扱うのはモデル化した範囲。 |
| 証明の手掛かりを得る | 解析器が示した分岐を調べ、`x&.name if x` の呼び出し時に同じ値が非 nil と ISeq から導く | Lean が検査した命令と経路。手掛かりが誤っても、その主張だけでは採用できない。 |
| 外部の主張を仮定する | `current_user` が正常に戻れば非 nil と、署名や推論結果を信じる | 利用者が許した範囲での主張の正しさ、出力の変換、対象との対応。Lean はその前提のもとで等価性を示す。 |

同じ解析器でも使い方によって依存先が変わる。手掛かりを使って証明できた場合は、外部の主張を取り除いても証明を再検査できる。仮定した場合は、どの版のどの呼び出しで何を仮定したかを残す。RBS に人が書いた宣言と、TypeProf が RBS 形式で出力した推論も区別する。

外部の型情報は既定で使わない。解析を有効にしただけなら手掛かりに限る。主張を仮定する場合は、出典・適用先・性質を利用者が許可した範囲に限る。現行の [`--assume`](../lib/queneau/lean/assumptions.rb) で利用者が宣言した条件と、外部の解析から補った条件は別に記録する。

## 証明器との境界

各ツールの起動と出力の読み取りは [Ruby 側](../lib/queneau/types/providers.rb)で行う。現在使うのは RBS のパーサーと、Spinel、TypeProf の CLI。言語サーバーは[更新費用の実験](#起動と更新の費用)で使った。Lean には [MRI のバイナリ（IBF）](../lib/queneau/lean/candidate.rb) と、許可や両版の回答を[共通の形式](../tool/flow_check/Evidence.lean)で渡す。対象は検査した呼び出しが正常に戻ったときの `non-nil`、`non-false`、`truthy`。

1. **Lean が不足している条件を指定する。** 修正前後の入力、どちらの版か、ISeq、命令位置、対象の値、呼び出し形式、経路、必要な性質を結び付ける。例えば「修正前の `Session#label` 内のこの送信が正常に戻ったとき、スタック上の結果が非 nil」。同じ名前の全呼び出しに広げない。
2. **Ruby が適用先を特定する。** 両版のノード ID から呼び出しを探し、受け手と実装の候補、プロジェクトの識別子、利用者の許可を解析器に問い合わせる前に Lean に渡す。解析器の出力から必要な性質を読み取り、同じ行にある別の送信や別クラスの定義と区別する。
3. **Lean が回答を検査する。** 自分で読み取った IBF と問いを突き合わせ、両版の識別子、命令位置、許可、必要な性質を照合する。Ruby が型の出力を正しく読み、対象に対応付けたことは前提になる。命令列から導く経路の検査で、ループや例外から再開した後の値を確認できなければ、その経路を根拠に使わない。
4. **残った前提を明示する。** 署名に実装が従うか、実行時の呼び出し先を網羅したか、変換が忠実かを独立に確かめられなければ、その依存を記録する。許可は利用者の設定からだけ受け付ける。解析器自身が信頼範囲を広げることはできない。

例えば新しい解析器が `current_user` の戻り値を独自の構文で表しても、Ruby 側の変換だけを追加する。Lean 側に新しい規則が必要になるのは、従来の条件では表せない性質を検査するとき。値の型からは、正常終了、返す参照の同一性、副作用の有無、例外や割り込みの順序は分からない。`current_user && current_user.name` から呼び出しを一つ減らすには、[別の条件](plan.ja.md#4-型で表せない条件を分ける)が要る。

### 一つのファイルで異なる根拠を使う

`--sources` に `guards` を含めると、[Lean が全 ISeq を同じ番号で対にして](../tool/flow_check/ScopeProof.lean)、変化のないもの、命令から証明できるもの、呼び出し結果に条件が必要なものを分ける。[最後の組だけを型解析に問い合わせる](../lib/queneau/types/session.rb)。一つでも分類できない変更があれば、その組み合わせは採用できない。修正時は [別の組み合わせを試す](../lib/queneau/selector.rb)。

例えば [4 メソッドが変わる修正案](mixed-evidence.ja.md)では、2 メソッドを命令から証明し、残りにそれぞれ RBS と TypeProf の許可を使った。`proof.internal` と `proof.conditions` で[対応をたどれる](explain.ja.md#同じファイルで複数の根拠を使う場合)。型解析に渡すプロジェクトの範囲は変わらない。解析結果に依存する条件が減っても、別ファイルに呼び出しを足せば推論が変わることがある。

### 不十分な根拠

- 修正後に必要な条件を修正前の推論結果だけで満たさない。対象を特定できないときや、未対応の文法・形式、古い応答、タイムアウトでは、その回答を使わない。独立に成立した検査は有効。Lean 本体の通信異常は従来どおりエラーにする。
- 可能な呼び出し先とオーバーロードをすべて考慮する。一つでも `nil` を許す、`untyped` である、候補を絞り込めない場合は、その集合から非 nil を導かない。`false` は非 nil。型名だけから厳密なクラス一致を導かない。
- 同じ対象について根拠が矛盾したら、その根拠による採用は保留する。複数のツールが同じ RBS を参照している場合もある。賛成数や応答順で採否を決めない。

[同じハッシュから別の種類の値を読み出す例](guarded-numbers.ja.md#time-の場合)では、RBS 4.2.0 で `Hash[Symbol, Integer]` と書かれた `Date._strptime` の結果に、`Rational` と `String` が入っていた。型の回答が同じでも、どのキーをいつ読むかで使える前提は異なる。

## どのツールから何を受け取るか

| 候補 | 最初に試す情報 | 接続と制約 |
| --- | --- | --- |
| [RBS](https://github.com/ruby/rbs) | 受け手と引数に適用できる署名の戻り値 | Ruby 側で宣言を読む。同梱、プロジェクト、生成した署名を分ける。実行時にどの定義が呼ばれるかは別に確かめる。 |
| [Spinel `--emit-types`](https://github.com/matz/spinel/blob/master/docs/emit-types.md) | 式の範囲、`owner`、`nullable`、メソッドの `return_nullable` | JSON で式と命令の対応を試す。同一範囲の全候補を扱う。項目の欠落を `false` と読まない。終了状態と診断を確認する。コード生成まで走る費用も測る。 |
| [TypeProf](https://github.com/ruby/typeprof) | 定義位置付きの推論結果と、呼び出し元を変えたときの差 | CLI の RBS を比較の基準にする。言語サーバーの Hover は更新費用を調べるために使う。表示文の解析に採否を依存させない。 |
| [Steep](https://github.com/soutaro/steep) | プロジェクトの RBS と式の型、呼び出し先の候補 | 既存の設定を使えるプロジェクトで試す。診断がないことだけで特定の式の型を決めない。 |
| [Sorbet](https://sorbet.org/docs/lsp) | `sig`、RBI と式の型、定義の対応 | 導入済みのプロジェクトで試す。[`T.untyped`](https://sorbet.org/docs/untyped) や解析対象外を区別する。内部表現の読み取りは版に依存する。 |
| [mmc](https://qiita.com/miura1729/items/9b932933c673a0b4f34e) | 抽象解釈で値を追う方法 | 作者が解説した実装の入力は mruby のバイトコード。MRI の命令への直接接続は見送り、経路に沿って値を追う設計の参考にする。 |

Steep と Sorbet は既存の設定があるプロジェクトで追加の条件を解消できるかを見て優先順位を決める。両者と mmc はまだ実行しない。

## 使い方と適用範囲

次の指定では、`Session` のインスタンスメソッド内で `self` に送る `current_user` だけが許可の対象になる。`sig/session.rbs` の宣言を例にする。

```rbs
class Session
  def current_user: () -> User
end
```

```sh
queneau --lean --types=rbs --preview --explain
queneau --lean --trust=rbs:Session#current_user:non-nil --diff
```

1 行目は署名の参照のみ。2 行目は、両版でその呼び出しが該当する実装に解決され、正常に戻れば非 `nil` になるという、署名に基づく前提を許す。`--trust` に書いた情報源は自動的に有効になる。`--types` と `--trust` はカンマ区切りで複数指定できる。`--compare=node-ids,trace-events` のどちらかを指定した場合は、これらの条件付き検査は併用できない。

| 性質 | `nil` | `false` | 真となる値 |
| --- | --- | --- | --- |
| `non-nil` | 除外 | 許す | 許す |
| `non-false` | 許す | 除外 | 許す |
| `truthy` | 除外 | 除外 | 許す |

式が例外を送出した場合には戻り値の制約はない。値の参照先やクラスの同一性、終了、無作用はこの指定からは導かない。`--trust=rbs:Session#current_user:non-nil` だけでは、戻り値が真であることを必要とする修正には使えない。解析器がより強い性質を示しても、許可された性質だけを使う。

[`--explain` の出力例](explain.ja.md#署名を参照した場合と信頼した場合)では、保留時の `considered` と採用時の `grant` を区別できる。たとえば対象外の `other.rb` の 2 行目にクラス外の定義があれば、対象を `session.rb` に絞っても `other.rb:2: non-member definition` として保留する。

引数のない `Session#lookup` と位置引数が 1 個の `Session#lookup/1` の許可は別々に指定する。後者の例は `queneau --lean --trust=rbs:Session#lookup/1:non-nil --diff`。署名の入力型を満たさない呼び出しも含め、この形で正常に戻るたびに非 `nil` だと仮定する。[検査する引数と残る前提](argument-evidence.ja.md)

キーワードを渡すときは `lookup(id: id)` に `rbs:Session#lookup/0/kw/id:non-nil` を使う。`0` は位置引数がないことを表す。`lookup(id)` と `lookup(id: id)` は別の許可になる。[キーワードとオーバーロードの選び方](argument-evidence.ja.md#10b-キーワードとオーバーロード)

`lookup(id) { :missing }` には `rbs:Session#lookup/1/block:non-nil`、`lookup(id: id) { :missing }` には `rbs:Session#lookup/0/block/kw/id:non-nil` を使う。`/block` はブロックを渡す呼び出しだけに適用する。正常に戻った場合の戻り値についての許可で、ブロックの実行回数や副作用を仮定しない。[ブロックの有無で戻り値が変わる例](argument-evidence.ja.md#10c-ブロック)

### どの情報を使うか

- `rbs` は `sig/**/*.rbs` のクラス宣言。省略可能な引数を含め、実際の渡し方に当てはまる候補をすべて調べる。位置引数の数と渡すキーで絞っても、個々の値が仮引数の型を満たすことまでは示さない。`untyped`、未知の型、未対応の署名、複数定義からは結論を出さない。たとえば `User?` は非 `nil` の根拠にならない。単純なクラス名は組み込みの一部と対象ソースに現れるクラスに絞った。`Object` からは非 `nil` を導かない。
- `typeprof` はプロジェクトの `.rb` 群を別のディレクトリに複製し、`--no-collection --show-source-locations --show-errors` で解析する。手書きの署名を混ぜず、出力の定義位置を Prism と照合する。診断、版の相違、位置の欠落があれば使わない。
- `spinel` は同じ `.rb` 群をパス順に `require_relative` する解析用の入口を用意し、`--emit-types` の出力を読む。生成プログラムは実行しない。開始・終了行とバイト列位置が合う式と定義の両方を求める。診断、同一箇所の複数候補、`nullable` や `return_nullable` の欠落は保留する。この解析用の順序が実際のロード順を表す保証はない。

照合した版は RBS 4.2.0、TypeProf 0.33.2、[Spinel a04a6953](https://github.com/matz/spinel/commit/a04a69532e31c782655255b6f0ddb2e03ca7bdad)。RBS と TypeProf は Queneau と同じ Ruby からプロジェクトの Bundler 設定を外して使う。Spinel は絶対パスで指定された `PATH` のディレクトリから探す。いずれも任意の依存で、利用する版が見つからない場合、その回答は得られない。

```sh
gem install rbs:4.2.0
gem install typeprof:0.33.2
```

### どこで保留するか

現在の範囲はトップレベルで一度だけ定義したクラスと、その直下の通常のインスタンスメソッド。`current_user`、`current_user()`、`self.current_user` のほか、[必須の引数を順に渡す呼び出し](argument-evidence.ja.md)を扱う。引数を 1 個以上渡すときは、呼び出しに直接書いた、仮引数もローカル変数の捕捉もない同じブロックを一つ扱える。`&callback` での受け渡し、`break`、非局所の `return` は保留する。

`other.current_user`、任意の式を引数にする場合、再定義、refinement、継承で対象が変わり得る場合などは対象外。モジュール、動的定義、`require` のように、同じ解析範囲内にあるだけで保留する構文もある。実行時に別の実装へ差し替えられないことまでは証明できない。

RBS の `def self.current_user` はクラスメソッドだけを表す。`def self?.current_user` はインスタンス側も含む。この形式だけからは根拠を得ず、同名の `def current_user` もある場合は[どの署名を使うか決められないため保留する](evidence-progress.ja.md#インスタンスメソッドにも当てはまる宣言)。

複数の出典を指定したときは、各出典から得た候補が両版で必要な性質を満たし、互いに矛盾しないことが必要。未対応、異常終了、15 秒を超える実行、8 MiB を超える出力ではその検査を通さない。Lean の通信エラーは処理自体を止める。

解析範囲は通常は現在のディレクトリ以下。`.git` を除き、未追跡の `.rb` も含める。標準入力や修正案の内容をそのファイルの代わりに使う。Git での比較では各ツリーの blob を読み、チェックアウト中のコードや署名を混ぜない。対象の `.rb`、`.rbs` と依存設定等は合計 512 ファイル、8 MiB まで。シンボリックリンクやサブモジュールを含む場合など、入力を固定できなければ保留する。対象外の拡張子、動的ロード、実行環境の差、ライブラリ利用者のコードは解析で網羅できない。

## TypeProf で呼び出し元を変えた実験

MRI 4.1.0preview2（`30054fe83a`、Linux x86_64）、TypeProf 0.33.2、RBS 4.2.0。次の `session.rb` の `current_user&.name` を `current_user.name` に変える候補を調べた。

```ruby
class User
  def name = "Ada"
end

class Session
  def initialize(user)
    @user = user
  end

  def current_user = @user
  def label = current_user&.name
end

Session.new(User.new).label
```

```sh
printf '%s\n' 'Session.new(nil).label' > guest.rb
typeprof -q --no-collection --show-source-locations session.rb
typeprof -q --no-collection --show-source-locations session.rb guest.rb
```

| 解析対象 | `Session#current_user` | `Session#label` |
| --- | --- | --- |
| `session.rb` | `User` | `String` |
| `session.rb` と `guest.rb` | `User?` | `String?` |

Queneau [2729e51](https://github.com/hanachin/queneau/commit/2729e51310d704a574d5649951ce653a07dd96b8) の検査器に `session.rb` の修正前後を直接渡した。既定と `--lean --sources=iseq,flow,guards` はともに保留。後者に `--assume=non-nil:current_user` を加えると `prism_return_guards` で採用した。別に MRI で `Session.new(nil).label` を実行すると、修正前は `nil`、修正後は `NoMethodError` になった。

この呼び出しでは仮定が成立しない。対象ファイルだけを解析して得た `User` をそのまま仮定に昇格すると、同じ差を見逃す。**全ファイルを解析しても、ライブラリの外部利用者まで含めた保証にはならない。**

### 推論結果が一致しても例外が増える例

同じ例の `label` に既定値を加え、両方のファイルを含めて修正前後を解析した。比較のために用意した修正で、特定の Cop が提案したものではない。

```diff
-  def label = current_user&.name || "guest"
+  def label = current_user.name || "guest"
```

| 観測 | 修正前 | 修正後 |
| --- | --- | --- |
| TypeProf の `current_user` | `User?` | `User?` |
| TypeProf の `label` | `String` | `String` |
| MRI で `Session.new(nil).label` を実行 | `"guest"` | `NoMethodError` |

次の `cmp` は終了状態 0 で、出力全体が一致した。修正後も、正常に戻る場合の値は文字列になる。`nil` に対して `name` を呼ぶと `||` の右辺に進む前に例外が出る。この変更で確かめたいのは **`name` を送る相手が非 nil か**。両版とも `current_user` の推論結果はその条件を満たさない。Queneau の採否は先ほどと同じだった。

```sh
mkdir before after
cp guest.rb before/
cp guest.rb after/
sed 's/\.name$/.name || "guest"/' session.rb > before/session.rb
sed 's/current_user&\.name/current_user.name/' before/session.rb > after/session.rb
for version in before after; do
  (cd "$version" && typeprof -q --no-collection --show-source-locations session.rb guest.rb > sig.rbs)
done
cmp before/sig.rbs after/sig.rbs
ruby -r ./before/session.rb -e 'p Session.new(nil).label'
ruby -r ./after/session.rb -e 'p Session.new(nil).label'
```

同じ版で `--show-errors` を加えると、修正後だけに `undefined method: nil#name` の診断が加わった。どちらも終了状態は 0 だった。以前の比較は診断を表示しない設定で出力した署名の一致を調べたもの。Queneau の TypeProf 連携では診断も確認する。

### 起動と更新の費用

同じ 2 ファイルで `typeprof --no-collection --lsp --stdio` を 5 回起動した。プロジェクト直下の `typeprof.conf.jsonc` は以下の内容で、追加の署名は置かなかった。

```json
{"typeprof_version":"experimental","analysis_unit_dirs":["."],"rbs_dir":"sig/"}
```

| 区間 | 回数 | 実時間の中央値 |
| --- | ---: | ---: |
| プロセス起動から初期化、両ファイルを開き最初の Hover 応答を受けるまで | 5 | 1,097 ms |
| 起動済みのプロセスに変更を通知して同じ位置の Hover 応答を受けるまで | 100 | 2.64 ms |

最初の例の `session.rb` を使い、`guest.rb` は改行のみで開始した。各起動で 20 回、`textDocument/didChange` で先頭行の呼び出しを交互に追加・削除し、毎回 `session.rb` の 0 始まりの行 10、列 17 で `textDocument/hover` を要求した。追加時は 50 回すべて `User?`、削除時は 50 回すべて `User` に変わった。小さな入力への往復時間であり、[Queneau で実測した起動時間や全体の処理時間](evidence-progress.ja.md#型解析の費用)とは測定範囲が異なる。

## 費用と採用効果の測り方

- **通常の実行**では追加の依存やプロセス起動を避ける。利用を有効にしても、比較と内部の導出で足りる場合は問い合わせない。残った問いを同じ解析対象ごとにまとめ、修正案や Ractor の数だけ解析器を起動しない。
- **結果の再利用**では、解析対象のファイル集合と内容、標準入力や未保存の修正案、署名、依存関係、設定、MRI・解析器・変換処理の版を識別する。変更後の状態を確認できない場合は再解析する。Git の検証では各対象ツリーを使い、作業中のファイルを混ぜない。
- **効果の比較**では `-a` と `-A` ごとに同じ保留例を使う。位置を特定できた数、内部で証明できた数、外部の仮定を使って採用した数、なお保留した理由を記録する。単独の実績と、ほかの方法で既に通る組を除いた増分を分け、起動時・更新時の時間、総時間、最大メモリも測る。古い結果や別の呼び出しを誤って使う例があれば採用範囲を広げない。
