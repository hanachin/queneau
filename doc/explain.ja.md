# 採用と保留の理由を読む

[使い方](../README.ja.md#採用や保留の理由を確認する) · [型情報の適用範囲](type-evidence.ja.md#どこで保留するか) · [前提ごとの意味](assumption-laws.ja.md) · [English](explain.md)

```sh
queneau --preview --explain > decisions.jsonl
jq 'select(.event == "decision") | {cop, path, status, explanation}' decisions.jsonl
```

`--preview` でファイルを変えずに試せる。`--explain` は判定ログに情報を追加する。単独で付けた場合は通常どおりファイルを書き換える。`--stdin` ではソース、`--diff` では差分が標準出力に残り、ログは標準エラーに出る。

## どの変更を比較したか

`decision` の `explanation` は、1 ファイルに 1 Cop を適用したときの比較を順に並べた配列。`before` と `after` はソースのバイト列の SHA-256。採用した `after` が次の `before` になる。`partial` の場合、最後の `held` は残った候補をまとめた案と最後に採用した版を比べた結果。候補を絞る途中で試した個別の案は省く。`attempts` と配列の長さは異なることがある。

| `proof.kind` | 読み方 |
| --- | --- |
| `input` | コメント、ローカル変数名などの条件、または入力形式で検査が止まった。`reason` が理由を示す。 |
| `comparison` | 通常の比較や Lean の命令列比較。採用時は `engine`、`parser`、`source` に実際の比較方法が出る。 |
| `internal` | Lean が制御フローや分岐から導いた。`paths` があれば PC、通った辺、値の性質を経路ごとに追える。 |
| `scoped` | `--trust` で許可した特定の呼び出しについて、両版で型情報を照合した。 |
| `conditional` | `--assume` の前提を使った。`assume` に再検査に成功した組、`contracts` にその内訳が出る。 |
| `unresolved` | Lean の検査で保留した。`conditions`、`hypothesis`、`difference` などで分かった範囲を確認できる。 |
| `unavailable` | 補足の説明を取得できなかった。採否は元の `status`、`matched_by`、`reason` に残る。 |

`matched_by` は選ばれた検査の名前。たとえば `--lean --sources=flow` では、命令列がすでに一致していても `prism_flow` になる。このとき `proof.source` は `iseq` と表示する。通常の比較で採用した場合、`--assume` を指定していてもその宣言を使ったことにはならない。

## 署名を参照した場合と信頼した場合

次の `session.rb` と `sig/session.rbs` だけの小さなプロジェクトを考える。RuboCop の修正案は 13 行目の `current_user&.respond_to?` を `current_user.respond_to?` に変える。

```ruby
class User
  def name = "Ada"
end

class Session
  def initialize(user)
    @user = user
  end

  def current_user = @user
  def run = 42
  def label
    run if current_user&.respond_to?(:name)
  end
end

Session.new(User.new).label
```

```rbs
class Session
  def current_user: () -> User
end
```

```sh
queneau --preview --explain --lean --types=rbs --only Lint/RedundantSafeNavigation session.rb
queneau --preview --explain --lean --trust=rbs:Session#current_user:non-nil --only Lint/RedundantSafeNavigation session.rb
```

1 行目では `held` になる。`proof.conditions[0].required` は `non-nil`。`considered.rbs` には両版の回答があるが、`reason` は `no applicable grant`。2 行目は正常に戻れば `nil` にならないという約束を、この呼び出しに使うことを許している。実測した `conditions[0]` の一部を抜き出す。

```json
{
  "source": "signature",
  "version": "4.2.0",
  "owner": "Session",
  "caller": "label",
  "required": "non-nil",
  "site": { "record": 7, "pc": 1, "method": "current_user", "route": [0, 1] },
  "grant": { "origin": "rbs", "owner": "Session", "method": "current_user", "property": "non-nil" }
}
```

`record` は IBF の ISeq 番号、`pc` はその中の命令位置で、どちらも 0 始まり。`before.span` と `after.span` は呼び出しの開始行・開始列・終了行・終了列。行は 1 始まり、列は 0 始まりのバイト位置。`definition` は候補のメソッド定義、`file` はその定義のファイル。`contexts` は両版の解析入力と設定の識別子。TypeProf と Spinel の場合は `source` が `inference` になる。許可していない回答だけで採用することはない。

引数のない `lookup` と `lookup(id)` では許可が異なる。後者では `grant.method` に `lookup/1` が入り、`site.forwarded` に呼び出し元の仮引数、渡す順に並べたローカル変数の位置、呼び先の仮引数を記録する。`lookup(id: id)` なら `grant.method` は `lookup/0/kw/id` で、`0` は位置引数の個数、`site.keywords` は渡した順のキーを表す。実際に渡した値で戻り値の契約が成り立つことは[前提として残る](argument-evidence.ja.md)。

`lookup(id) { :missing }` の許可は `lookup/1/block`、`lookup(id: id) { :missing }` なら `lookup/0/block/kw/id` になる。`site.block` は子 ISeq の番号を、`site.forwarded` の `blockBefore` と `blockAfter` は両版のブロックのノード番号を表す。[ブロックを何回実行しても、許可の対象はメソッドが正常に戻ったときの値](argument-evidence.ja.md#10c-ブロック)。

呼び出しの解決は解析対象の他のファイルにも依存する。たとえば別ファイル `other.rb` の 2 行目に `def utility = 1` があると、この例は `other.rb:2: non-member definition` で保留になる。解析対象にクラス外のメソッド定義が含まれるため、型を問い合わせる前に止まる。

## 同じファイルで複数の根拠を使う場合

`--sources=iseq,flow,guards` を指定すると、一部のメソッドは命令から証明し、残りのメソッドで必要な条件だけを型解析に問い合わせられる。たとえば、[一つのファイルで 4 か所の `&.` を外す例](../test/lean_mixed_check.rb)では、`proof.internal` が `[12, 14]` で、`proof.conditions` にあるのは ISeq 番号 9 の RBS と 11 の TypeProf の 2 件。12 と 14 には外部の許可を使っていない。

`proof.internal` はこの組み合わせがあるときだけ表示する。保留の説明にも現れる。一つでも条件が足りなければ、その組み合わせは通らない。通常の修正では、Queneau は次に個々の修正を試す。上の例で許可を両方外すと、12 と 14 だけを直し、最初の `decision` は `partial`、`pending` は 2 になる。`--verify=all` で 4 か所を変更した履歴を調べると、両端をそのまま比較するので、許可なしでは検証に失敗する。

## 戻り値の型だけでは足りない場合

```ruby
def label = current_user && current_user.name
```

```sh
queneau --lean --preview --explain --only Style/SafeNavigation repeat.rb
```

`current_user&.name` に変えると、最初に真として扱われる値が返った場合に 2 回目の `current_user` が省かれる。上のコマンドは保留する。`hypothesis.sites[0]` には、両版全体を比較して見つかった条件付きの説明が出る。

- `requires` はこの場合 `non-false:current_user` と `unobserved-repeat:current_user`。
- `omission` の `completes`、`reference`、`state`、`polls` は、2 回目が正常に戻る、同じ値を返す、状態を変えない、観測される割り込み確認を増やさない、という条件を表す。
- `hypothesis` は一つの十分条件で、宣言として使われない。実行時に条件が成り立つかは別の問題。[一つずつ条件を崩した例](evidence-progress.ja.md#実行時に条件を一つ変える)

現在、この仮説を探すのは `--lean` で同じ受け手 `self` に引数なしで再度送る呼び出しのうち、1 種類の名前で説明できる場合に限る。該当する条件を構成できないときは `unsupported`、比較設定で条件付きの検査を使えないときは `restricted` となる。`difference` は正規化した命令列の差であり、動作が変わるかどうかは示さない。

## どの前提に依存したか

```ruby
p x.has_key?(:id)
```

```sh
queneau --preview --explain --lean --assume=hash-key-alias,boolean-negation --only Style/PreferredHashMethods method.rb
```

この例の `proof.assume` には `hash-key-alias` だけが残る。`contracts[].origin` の `builtin` は標準的な組み込みの振る舞い、`user` は利用者の定める返り値や実行環境などの前提を表す。どちらも利用者の明示した宣言に依存する。`sites` の `before` と `after` は命令位置の半開区間。ブロックの `scope: "each-entry"` はブロックに入るたびに引数が条件を満たすことを求める。

[`block-number`](number-scope.ja.md) では `proof.sites[].block_number` にファイル、メソッド、受け手、呼び出し、仮引数が出る。`call_pc` と `read_pc` は修正前後の順。`argument` は JSON では 0 始まり、コマンドでは 1 始まり。`assumes` に残るのは、毎回数値が入ることと外部からそのスロットが書き換えられないことの二つ。

[ゼロとの比較で左右を入れ替えてから述語に直す場合](ordered-predicates.ja.md#一つの区間として検証する)、`proof.sites[].order_test` に両端をつないだ根拠が出る。`producer_pc` は共通の呼び出しの命令位置を修正前後の順で示す。`0 < xs.length` を `xs.length.positive?` に直すと、`comparison` が `<`、`intermediate` が `>`、`predicate` が `positive?` になる。`intermediate` は検査器が両端から組み立てた演算子で、Git にその中間版があるとは限らない。

[代入元を特定できたとき](number-stores.ja.md)は `proof.sites[].assigned_number` に `slot` と `read_pc` が出る。`stores` の各要素が値を作った命令の `producer_pc` と代入の `write_pc` を修正前後の順で示す。`assumes` の `numeric-result` は呼び出しが正常に戻れば数値を返すこと、`private-slot` は外部からそのスロットを書き換えないことを表す。`immediate: true` は代入の直後に読む場合で、モデル上は後者を使わない。通常の数値比較を仮定する `numeric-predicates` は残る。

[別々のメソッドで `return` の省略と数値比較をまとめた例](composed-methods.ja.md)では、`matched_by` は `prism_composed`。`proof.sites[]` の `record` はファイル内の ISeq 番号。[同じメソッドを 2 か所直す](composed-methods.ja.md#履歴の途中から検証した場合)ときは、同じ番号でそれぞれの命令区間が出る。`change` が `unreachable-tail` の箇所では、`saved` が割り込み処理に渡す PC、`resume` がその位置で有効な例外処理の継続先を修正前後の組で示す。ここには前提を使わないので `requires` は空になる。

[多重代入と別のメソッドの変更](mixed-frames.ja.md)も `prism_composed` で検証できる。`change` が `local-write` の箇所では、`producer` が値を用意する命令、`slot` が書き込むローカル変数の番号。`optparse.rb` の例では、子のスロット 0 に書き、親のスロット 0 から読む。`parent` が親の ISeq 番号、`readSlot` が親での読み出し元、`nextWrite` が直後の書き込み先とその命令位置を示す。代入自体の `requires` は空で、別のメソッドで数値の前提を使った場所は別の `record` に出る。

`prism_combined` で [分岐の割り込み確認と数値比較を別々のメソッドで扱う場合](composed-methods.ja.md#rubocop--a-後の-timerb)、`branch_polls.before` と `after` は観測から外す割り込み確認の PC を示す。`quiet_before` と `quiet_after` は、そのうち割り込みが起きないと仮定する必要がある位置。空でも `before` や `after` に位置があれば、その確認は観測から外れている。

ファイル全体の `proof.assume` と、各命令区間の `requires` は区別できる。[`optparse.rb` の一括修正](standalone-numbers.ja.md#pprb-と-optparserb-の修正で使う場合)では、`file-number:lib/optparse.rb:arity` が `cb.arity` の比較に現れ、別のメソッドの多重代入では `requires` は空だった。[同じ比較を二つの根拠で許可できる場合](standalone-numbers.ja.md#一つの比較に二つの根拠がある場合)は、選んだ方を表示する。

Queneau は実際に通った比較を、前提を減らして再実行する。[別の組でも同じ修正を採用できる場合](ordered-predicates.ja.md#宣言を一つずつ外す)がある。提示した組が唯一であることや、あらゆる検査方法の中で最小であることは主張しない。`__LINE__` を両方の行番号で比較した場合は同じ組で両方を通し、`projections` に分けて記録する。

行番号を変えた比較で保留したときは、`proof.status` が `projection` なら `lines` に失敗した方の行番号を示す。`before` は修正前、`after` は修正後。`different-rules` は両方で同じ規則を使えなかった場合を示す。

## コミットを再検査する

```sh
queneau --lean --verify=cop --explain main..HEAD
queneau --lean --verify=all --explain main..HEAD
```

`cop` は各コミットと親、`all` は範囲の始点と終点を直接比較する。`--sources`、`--assume`、`--trust` など検査に必要な指定は再検査時にも渡す。過去のログやコミットメッセージは採用の根拠として読み込まない。Git で比較するコードと署名はその時点のツリーから読み、作業中のファイルは混ぜない。

- `step.explanation` は変更をまとめて再検査した結果。`--commit=all` の `complete.explanation` はコミットした両端の比較。`verified.explanation` は指定した履歴で検査した結果。いずれもファイル名から比較の配列を引ける。
- 型情報を使う場合、`contexts` は解析した両版と設定の識別子。複数のファイルを同時に直す場合、1 ファイルの修正案を試した `decision` と、ほかのファイルの変更も入った `step` とで `contexts` が変わることがある。まとめた後の版でもう一度検査する。
- 比較したファイルが検査を通らない場合は標準エラーの `verification_failed` に理由を付け、終了コード `2` で停止する。履歴の範囲指定が無効など、比較に入る前のエラーでは説明が付かない場合がある。
- 説明は追加の処理時間を要する。Lean の補足の問い合わせは、本体の検査と別のプロセスで行う。経路情報の上限や補足の取得失敗で詳細を省いた場合も、採否を決めた検査は変わらない。

例の確認には MRI 4.1.0preview2、Prism 2.1.0、RuboCop 1.93.0 を使用した。
