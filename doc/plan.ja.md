# Queneau の開発計画 ― 自動修正の根拠をたどる

[開発サイクルと完了条件](development-cycle.ja.md) · [外部の型情報](type-evidence.ja.md) · [実行意味論](semantics.ja.md) · [入口の条件](entry-conditions.ja.md) · [測定記録](spec-entries.ja.md)

**修正を採用するために何が分かれば十分かを Lean が求める。** そのうち、命令列から導けることを先に証明する。外部の約束が必要なら、どの呼び出しにどんな約束を使ったかを残す。根拠が足りなければ、その修正を保留する。

目標は、利用者が広い範囲に `--assume` を指定しなくても、安全に取り込める修正を増やすこと。RuboCop の `-a` と `-A` に同じ基準を使う。Cop 名や Safe の指定から等価性を推論しない。

## 現在地と次の一手

**[`file-number:lib/prime.rb:%` だけで素数判定の 10 か所を直せる](standalone-numbers.ja.md)。** 同じファイルの `size` と `time.rb` の `%` には数値の前提を置かない。[多重代入を含む `pp.rb` と `optparse.rb`](standalone-numbers.ja.md#pprb-と-optparserb-の修正で使う場合)でも、数値に関する前提を `optparse.rb` の `arity` に限って一括検証できた。

[標準ライブラリ 35 ファイルと 30 gem の一括検証](standalone-histories.ja.md)では、宣言を付けない場合と比べて変わったのは、この 10 か所だけ。Cop 別の 156 コミットと一括の 1 コミットで同じツリーになり、変更した 252 ファイルすべてで両端の検証が通った。

[工程 29](#工程-29-の記録)で残った問題は、[同じファイルの同名の値](standalone-numbers.ja.md#matrix-の同じ名前に及んだ例)に前提が及ぶこと。[次の工程](#次の工程)では Matrix の `size` から始める。配列から得た要素数と、呼び出し元が渡した引数をどう区別できるかを調べる。

[Timeout](timeout-comparison.ja.md) と [GetoptLong](ordered-predicates.ja.md) では、比較の左右を入れ替えた後に述語に直しても、初版と最終版から検証できた。

**実行時に必要な前提を、比較まで進む場合に絞った。** [分岐を通る値](guarded-numbers.ja.md)、[受け手](guarded-receivers.ja.md)、[呼び出し元](guarded-calls.ja.md)をたどり、[比較までに値が変わる場合](guarded-slots.ja.md)を調べた。`FileUtils` と `Time` で外せた宣言は 2 個中 0 個。[Shellwords](match-offsets.ja.md)でも 1 個中 0 個。[残る 8 個の数値の宣言](number-intervals.ja.md)は 7 ファイルの 25 か所で使われた。

一つのファイルで[命令からの証明と型の回答を併用できる](mixed-evidence.ja.md)。`--trust` と `--assume` の合成は、実際の修正をまとめられない原因がそこにあると分かった時点で進める。[引き継ぎ](#引き継ぎ)に再開用の入力と判断基準がある。

通常の既定は Prism の AST または ISeq の一致。`--lean` は MRI のバイナリを直接比較する。`--sources=iseq,flow,guards` を併用すると、代入や分岐をたどって、必要な性質がどの命令から分かるかを示せる。

[`--explain`](explain.ja.md) で採用の根拠や保留した理由を修正ごとに読める。RBS、Spinel、TypeProf の回答は、出典と対象と性質を明示した呼び出しに限って前提にできる。[呼び出しを省く条件](evidence-progress.ja.md#工程-4-呼び出しを省ける条件を分ける)は戻り値の型とは別に検査した。これらの指定は既定の採用条件を変えない。

### 最初に比較する四つの例

`x` はメソッドの引数とする。最初の 3 行は `&.` を `.` に変える。現状の比較条件は `--lean --sources=iseq,flow,guards`。

| 修正前 | 確認したいこと |
| --- | --- |
| `x&.name if x` | 呼び出しに進む時点で `x` は真。今も追加の宣言なしで採用できる。 |
| `if x; audit; x&.name; end` | 現状は保留。`audit` をまたいでも同じスロットの値が保たれる根拠が要る。[引数を評価する前に受け手を読む場合](evidence-progress.ja.md#受け手をいつ読むかで採否が分かれる例)とは結果が異なる。 |
| `current_user&.name` | 追加の根拠がなければ保留。`--trust=rbs:Session#current_user:non-nil` で、両版でその実装への呼び出しと署名が確認できた箇所に前提を限定できる。 |
| `current_user && current_user.name` → `current_user&.name` | 最初の値が真なら呼び出しが 1 回減る。正常に戻るときの型が `User` でも、2 回目に別の人を返す、記録を残す、例外を投げる可能性がある。 |

## Ruby と Lean の分担

次の図は `--lean` の処理を示す。Ruby は RuboCop の修正案を受け取り、修正前後を同じ条件でコンパイルする。`--sources` は修正前後の比較方法を選ぶ。外部の型情報は、利用者が有効にし、Lean が必要な条件を導けなかった場合だけ集める。型の一致だけで採用する経路はない。

```mermaid
flowchart TD
    A["Ruby · 修正前後のソース"] --> B["MRI · ISeq#to_binary"]
    B --> C["Lean · 両方の IBF を読み、変更区間と必要な条件を求める"]
    C --> D["Lean · 入口から命令と分岐をたどる"]
    D -->|"未解決の条件があり、型の参照を指定"| E["Ruby · 両版の呼び出し先を調べ、署名や推論結果を共通形式に変換する"]
    D -->|"使える根拠がない"| I["保留と残った条件"]
    E --> F["Lean · 両版の命令位置、許可の範囲、条件の含意を検査する"]
    G["選択された組み込み契約と利用者の宣言"] --> F
    D -->|"内部で導出できた"| H["Lean · 各経路の証明を合成する"]
    F -->|"条件を満たす"| H
    F -->|"不明、矛盾、対象外"| I
    H -->|"検証成功"| J["採用と使用した根拠"]
    H -->|"証明がつながらない"| I
```

- **Ruby** は各ツールの出力を読み、ソース上の位置、受け手と呼び出し先の候補を調べる。根拠と出典を共通形式で渡す。この対応付けと変換は証明の外にある。
- **Lean** は両版の IBF を読み、対象の命令、各入口から届く値、規則が扱う例外・割り込み時の継続を照合する。型の根拠は両版の問い合わせと利用者の許可に結び付ける。片方の根拠だけで修正を通さない。
- **利用者** は信頼する外部の契約を選ぶ。RBS の宣言どおりに実装が動くことや、実行時にその実装が選ばれることを仮定した場合は、その依存を結果に残す。MRI と Lean の実行モデルの対応は[実機でも照合する](lean-flow.md#照合の再現)。

外部の情報を手掛かりにして ISeq から証明を再検査できれば、解析器の推論を信頼する必要はない。候補の網羅性や推論結果を仮定した場合は、その依存を残す。[TypeProf の実験](type-evidence.ja.md#typeprof-で呼び出し元を変えた実験)では、呼び出し元を 1 ファイル加えるだけで `current_user` の推論結果が `User` から `User?` に変わった。両ファイルを解析しても、[出力が修正前後で一致し、修正後だけ例外が発生する例](type-evidence.ja.md#推論結果が一致しても例外が増える例)がある。

## 工程と完了条件

工程ごとに[開発サイクル](development-cycle.ja.md)を繰り返す。下記は[工程 0〜5 の実装と検証記録](evidence-progress.ja.md)に対応する。計画時の範囲と実際に検証できた範囲を分けて残す。

### 0. 観測対象と反例を固定する

[本体の 62 例](safe-autocorrection.ja.md)を既定、上記の Lean 比較、該当する宣言を加えた比較で再検査する。既定で採用された 11 例は、名前への依存 5、行番号 1、構文木の参照 1、計測や表示・文書生成 4。型情報の追加では防げない差を先に把握する。

**完了条件**　各例に入力、設定、観測差、各モードの採否と理由があり、再実行できる。対象外や未対応も区別する。観測から外した情報、成立しない仮定、検査の欠陥を切り分け、約束した範囲で結果が変わる例は回帰テストで保留を確認する。

### 1. 必要な条件を取り出す

まず `current_user&.name` の比較で、宣言を与える前に「この呼び出しが正常に戻るなら非 nil」という十分条件を返す。既存の[入口解析](../tool/flow_check/BodyRequirements.lean)と[採用後の調査](../tool/cop_audit/entry_report.rb)を再利用する。

**完了条件**　修正前後の入力識別子、ISeq、命令位置、呼び出し形式、必要な性質と有効な経路、根拠、未解決の条件を機械的に読める。呼び出し先の違う同名メソッドを区別できる。条件の欠落、位置の改変、別の入力への流用は採用につながらない。検査できない形と、条件を一つ補えば通る形を区別する。

### 2. 命令列から導ける条件を解消する

リテラル、代入、分岐、合流をたどる。外部呼び出し、捕捉された変数の更新、例外後の再開を経ても事実を使えるかを調べる。

**完了条件**　最初の例とそのコピー・合流を含む例で、非 nil 性をどの命令から導いたかが分かる。`false` は非 nil として扱い、片方の経路や再試行時に `nil` が届くなら `&.` を残す。未知の呼び出しをまたぐ事実は保存の証明か明示した条件があるときだけ使う。

### 3. 外部の型情報を呼び出しごとに照合する

この工程では引数なしの呼び出しについて `non-nil`、`non-false`、`truthy` を扱う。固定した例で共通形式を検査し、RBS の宣言と Spinel、TypeProf の推論を別々に試す。Steep、Sorbet で得られる情報の違いと mmc の扱いは[比較と接続方針](type-evidence.ja.md#どのツールから何を受け取るか)にまとめた。[当初の計画](https://github.com/hanachin/queneau/blob/91a4cbc70c8b4910ef2dfc28c1068b3f082e63a0/doc/plan.ja.md)にあった仮引数、位置引数、キーワード、ブロック、オーバーロードへの拡張は[工程 10](#10-引数のある呼び出しに根拠を限定する)で追う。

**完了条件**　信頼を明示した署名 `def current_user: () -> User` と受け手の根拠がそろえば該当箇所だけ通る。`User?`、`untyped`、別クラス、適用可能な署名に `nil` が混じる場合、解決不能の再定義や refinement では、その根拠を使わない。型名だけから厳密なクラス一致を導かない。

RBS と少なくとも一つの推論ツールで共通形式を試し、個別の出力形式を Lean に持ち込まずに採否、残る仮定、追加の費用を比較できる。手掛かりだけで通った例の証明を外部の仮定なしで再検査できる。別の呼び出し元や古い解析結果を混ぜた対照例を拒否する。外部連携を無効にすると追加の起動なしで従来の判定が再現する。

### 4. 型で表せない条件を分ける

読み直し、変換の省略、割り込み確認を個別に扱う。返り値、参照の同一性、状態の変化、例外、割り込みのどれが必要かを区別する。

**完了条件**　4 番目の例を戻り値の型だけでは通さない。すべての前提を同時に満たし、実際に変更区間を通る実行モデルで採用を示す。別の参照、書き込み、例外、割り込みを一つずつ変えた対照例を MRI と照合する。必要な契約を外した結果と、実行時に契約が成立しないときの差を別々に記録する。

### 5. 採用理由と残る前提を表示して再検証する

`--explain` で、命令列の一致、内部で導いた事実、署名、外部の推論、組み込みの動作、利用者の `--assume` を区別する。複数の根拠を併用した場合も、採用に使ったものだけをたどれるようにする。

**完了条件**　採用・保留の両方を説明でき、表示の有無で採否や修正後のソースが変わらない。同じ入力と根拠から `--verify=cop` で各親子、`--verify=all` で両端を直接検査できる。署名や対象の版を変更した場合は再評価し、古い根拠を使い回さない。

## 工程 6 から 11 の計画

以下は工程 0〜5 の点検後に定めた工程 6〜11 の計画。`dev/lean` の [9a6fa56](https://github.com/hanachin/queneau/commit/9a6fa563511b99b897ef5f07d87d963e3273a011) を基準に、各工程で[共通の検査](development-cycle.ja.md#変更箇所に応じた検査)と下記の完了条件を確認した。[検証記録](proof-coverage.ja.md)に当初の目標と実測の差を残した。

| 成果 | 数え方 |
| --- | --- |
| 新たに採用できた | 同じ入力、同じ観測範囲と前提で、保留から採用へ変わった。逆向きの変化も個別に示す。 |
| 前提を減らせた | 同じ修正を、以前必要だった宣言を外して検証できた。代わりに型や別の前提を信頼した場合は「根拠の変更」に分ける。 |
| 保留の理由を特定できた | 反例、欠けた根拠、未対応の命令、検査の上限を区別する。実行差が見つからないだけでは採用しない。 |

### 6. 比較の基準を再現する

[追加点検の 28 組](progress-review.ja.md#追加点検で見つかった-28-組)を [guard_matrix.rb](../tool/cop_audit/guard_matrix.rb) の再現可能な試験に入れる。最初は番号 146 と 434。`audit` が初回だけ `nil`、毎回 `nil`、常に `:itself` の三通りで、呼び出し回数も記録する。

[公式 spec](../tool/cop_audit/README.md#説明に出た宣言だけで再検査する)と[標準ライブラリ](../tool/cop_audit/README.md#コミット時と履歴の説明を比べる)の既存ツールを使い、二つの版の結果を入力ごとに比較する。抽出元の版、モード、ID、Cop、パス、両版のハッシュ、設定、使用した根拠、判定を残す。比較相手の欠落、重複、入力の相違で集計を失敗させる。収束中に派生した修正を初期候補に足さない。

**完了条件**　空の作業先から[基準値](progress-review.ja.md#同じ入力での増減)を再生成でき、同じ版同士の差は 0。生成した条件式で `-a` の提案 0 組、`-A` の 576 組を 128 採用、72 条件付き追加、290 差あり保留、86 未解決に再現する。実コードについて、次に外したい前提と必要な命令位置を特定する。入力の版が違えば比較を分け、基準を黙って更新しない。

### 7. 代入の前後で同じ値を読むことを証明する

`if (y = x); return 42 if x&.respond_to?(audit); end` から始める。[Facts.lean](../tool/flow_check/Facts.lean) は `dup` の後の代入で残った値と代入先を結び付ける。代入元に事実を戻せる条件を調べる。片側への再代入、合流、捕捉した変数の更新、呼び出し、例外や割り込みからの再開で、関係が失効する場所も示す。

**完了条件**　番号 434 を追加の宣言なしで通し、どの読み取りと分岐から非 nil 性が分かるかを `--explain` と Lean の定理で追える。番号 146、片側だけ `nil` になる合流、2 回目の実行でだけ値が変わる例は保留する。290 組の実行差を一つも採用しない。86 組の増減を理由別に示す。採用済みの 72 組で `preserved-stack` が外せたかも別に測る。

### 8. 実コードで前提を一つずつ外す

[標準ライブラリの履歴](evidence-progress.ja.md#表示した宣言を一つずつ外す)を使う。まず [`optparse.rb` の `not_style` と `time.rb` の `now`](branch-polls.ja.md#条件を省いた呼び出しを元の版と比べる) を調べる。前者は初期化後にブロックを通り、後者は呼び出し元から値を受け取る。`nil` と `false` を別々に渡し、どの入口や再開点まで条件が戻るかを確認する。

**完了条件**　各例で宣言を外した失敗を再現し、両版の命令から導けた条件、呼び出し元の契約に残る条件、成り立たない条件に分ける。内部で導ける候補は修正前後の IBF から証明を再構成し、宣言を外して親子と両端を再検査する。両例とも外部に依存するなら、その証拠を残し、工程 6 で見つけた内部で完結する候補を次に試す。実コードでの成功は、元のファイル全体で新規採用か前提の削減を確認したときに限る。候補が尽きた場合は調査結果と未達の目標を分けて残す。

### 9. ブロックの前に読んだ受け手を追う

[二つの評価順](progress-review.ja.md#ブロックを実行する回数を変える)を使う。最初は同じブロック本体を渡す `send` 一つに絞る。両版の IBF から呼び出しデータ、子 ISeq、捕捉するスロット、継続先を対応付ける。[繰り返しの証明](repeated-yields.ja.md)を使い、既に積んだ値が保たれる条件と、呼び出し後に読み直す値の条件を分ける。

**完了条件**　`x&.respond_to?(audit { x = nil; :itself })` で先読みした例を通し、読み直す例は保留する。0 回と任意の有限回の呼び出しについて、各回の作用、例外と割り込み後の継続が対応することを示す。計測用 MRI で 0・1・2 回、2 回目だけの失敗、`ensure`、`break`、`retry`、`redo` を試す。未対応の脱出や保存されたブロックが証明に紛れ込まないようにする。同期呼び出しやスタックの保存が必要なら明示した契約に限定し、契約を外すと保留することを確認する。

### 10. 引数のある呼び出しに根拠を限定する

工程 3 で残った範囲を次の順で進める。実装、呼び出し元、署名がそろう入力で `return 42 if lookup(id)&.respond_to?(:name)` の `&.` を外す変更から試す。Ruby は[共通形式](type-evidence.ja.md)への変換を担い、Lean は両版の命令と要求、回答の対応を検査する。型情報を `--sources` に混ぜない。

| 順序 | 通すために示すこと | 一つ変えて保留を確かめる例 |
| --- | --- | --- |
| 10a. 仮引数と位置引数 | 定義の引数、呼び出し時の位置、読み取り時の値を結べる。`false` と `nil` を分ける。 | 引数順の入れ替え、途中の代入、省略値が `nil`。 |
| 10b. キーワードとオーバーロード | `lookup(id: id)` で適用可能な候補を特定し、すべてが要求を満たす。 | キーワード違い、`**` で未解決のキー、候補の一つが `User?`。 |
| 10c. ブロック | `lookup(id) { :missing }` でブロックの有無と正常復帰時の契約を照合できる。 | ブロック付きのときだけ `nil` が返り得る。呼び出し回数や無作用性を型からは導かない。 |

**各小工程の完了条件**　RBS と少なくとも一つの推論ツールで同じ入力を試し、対応可能な範囲を示す。明示した許可で通る例と、許可なし、古い版、別の呼び先、曖昧な候補で保留する例をそろえる。内部で証明できた場合は型連携を切って再検査する。出典ごとの追加採用、重複、処理時間、最大メモリを記録する。Steep、Sorbet、mmc の追加は、既存の情報源に足りない情報を具体的な入力で示せた場合に次の計画に載せる。

### 11. 履歴と配布物で確かめる

同じファイルで複数の根拠を使う例と、すべての隣接版が通っても両端は保留になる例を用意する。`--commit=cop` の各親子を `--verify=cop`、`--commit=all` の両端を `--verify=all` で比較する。説明や作業ツリーの型情報を再利用せず、履歴の版から検査する。

**完了条件**　工程 6 と同じ入力で最終版を測り、採用増、採用減、削減できた前提、別の根拠に移した箇所、保留を表に残す。`--explain` の有無と並列数で出力を照合する。本体と拡張の反例、関連する計測用 MRI、Lean の定理と公理、Ruby と結合テスト、配布用 gem でも確認する。実コードで増減が 0 件なら、どの前提や未対応の命令が残ったかを記録し、成果の判定を変えない。

## 工程 12 から 15 の計画

基準は `dev/lean` の [38476d9](https://github.com/hanachin/queneau/commit/38476d9fd05dc558116fe7d72898e860ee498796)。**同じ実コードで、観測と前提を変えずに新しく採用できた修正、または外部の前提を一つ外せた修正を 1 件以上示す**のが今回の目標。既定の採用条件は維持する。各工程で[開発サイクル](development-cycle.ja.md)に従う。調査が終わっても改善が 0 件なら目標は未達と記す。

### 12. 配布時のコードで採否を測る

#### 12a. 実行差のある版を固定する

[追加調査の手順](stdlib-observations.ja.md#追加調査の再現)を `tool/cop_audit` から再実行できるようにする。通常の Queneau の検査とは分け、検証用の MRI 配布物のコピーだけを実行する。

| 入力 | 再現すべき結果 |
| --- | --- |
| `pp.rb` 203 行の `Style/CaseEquality` | `-a` で `test_basic_object` が `NoMethodError`。元の版では成功 |
| `pp.rb` 665 行の `Style/ClassAndModuleChildren` | 1 段目で 36 テスト成功。2 段目で `require` が `TypeError`。同じ Cop の一括修正と両段適用のファイルが一致 |
| `optparse.rb` 1488 行と 1490 行の `Style/ParallelAssignment` | 個別に直すと別々のオプションの登録が `ArgumentError`。同じ Cop を `-a` で一括適用すると両方で再現 |

**完了条件**　配布時、個別修正、同一 Cop での一括修正を別プロセスで比較し、ロードしたファイル、終了状態、例外、テスト数を照合する。既定の Queneau と追加前提なしの Lean の判定も記録する。保持対象の実行差を採用した場合は、その原因の解消を優先する。

#### 12b. 初期候補と収束後の結果を分ける

1. [配布時の 35 ファイル](field-review.ja.md#配布時の候補)から `initial_offenses.rb` の `versions` を含む入力を保存し、別に照合用のハッシュを作る。3,177 指摘、3,175 組の両方を再現する。初期候補の判定は既定と `--lean --sources=iseq,flow,guards` で比較する。`--assume`、`--trust` は指定しない。
2. 同じ配布時の版を 4 部用意し、`rubocop -a`、`rubocop -A`、既定の Queneau、上の Lean 設定をそれぞれ直接実行する。`benchmark_convergence.rb` の `all` は有効な Cop を変更するため使わない。各コマンドを再実行して全ファイルのパスと内容が変わらないか確認する。差が残れば版を保存して収束、循環、実行エラーを区別する。
3. 配布時と各最終版で[同梱の 4 ライブラリのテスト](stdlib-observations.ja.md#ruby-同梱のテストでの確認)と 12a の登録例を照合する。読み込みに失敗した場合はファイルを分けて原因を調べる。分けた試験は補足として記録する。

**完了条件**　35 ファイル全体と共通の 32 ファイルを区別し、対象外、検査エラー、重複、採用、保留を追跡できる。初期指摘、収束中の追加修正、最終差分の数を別々に示す。コマンド間で元の版が異なる修正を行番号だけで対応付けない。

#### 12c. 実装する対象を選ぶ

12b の保留分と、別標本の [Navigation の 405 件](field-review.ja.md#型の回答を使うまで)で、命令・分岐の未対応、条件の抽出、プロジェクトの読み取り、両版での呼び出しの特定、型の回答、許可、Lean の再検査のどこで止まるかを調べる。型が不要なもの、問い合わせ前に止まったもの、回答が足りないものを分ける。

**完了条件**　保留理由、必要な証明、重複を除いた件数、実行差のある例を並べる。追加の前提なしに扱える見込みのある候補から、実コードでの効果が大きい順に最大 2 系統を選ぶ。工程 13 の多重代入は最初の候補。順位が変われば選定の根拠を残し、該当例がなければ未達の理由を記す。

### 13. 実コードの保留理由を一つ解消する

#### 13a. 同じフレームの読み書きを比較する

[多重代入の候補](field-review.ja.md#多重代入のどこまでを証明できるか)を選んだ場合、まず MRI の `tool/test-coverage.rb` 91 行の `a, b = base_dir, cur_dir` を使う。`getlocal_WC_0`、`swap`、`setlocal_WC_0` は既に [Lean のモデル](../tool/flow_check/Machine.lean)にある。Cop 名や変数名に依存せず、同じ入口状態から両方の命令列を進めて、出口のスタック、ローカル変数、外部状態を比較する。

**完了条件**　IBF 上の命令とスロットの範囲、途中への分岐や例外処理の入口、外部作用、割り込み確認を検査して、前後の証明とつなぐ。`a, b = x, a` を `a = x`、`b = a` に変えると以前の `a` を失う例、式の値を返す 12a の例、途中で呼び出す例を保留する。行イベントが変わる場合は `--compare=trace-events` でも保留する。通常の設定で採用できた場合も、35 ファイルの外の成果として数える。

#### 13b. 元のファイル全体で境界を確かめる

`optparse.rb` 1767 行の `has_arg, val = eq, rest` は外側のフレームを読み書きする。`WC_1` の参照先と書き戻し先を両版で特定でき、変更区間の途中の状態が観測されないことを証明できる場合に限って対象を広げる。証明できなければ保留する。

[`fileutils.rb` の 7 件](field-review.ja.md#fileutilsrb-の-7-件)は独立に、`lstat!` が正常に戻ったときに `false` にならない根拠を確認する。再定義で `false` が返る例、`nil`、例外、呼び出し回数が変わる `stat!` を区別する。別の型や呼び出し先を信頼した場合は根拠の変更として扱う。

**完了条件**　選んだ系統ごとに元のファイル全体で、採用できた例の証明と対照例、または保留が必要な反例・不足する根拠を残す。宣言は一つずつ外して再検査する。署名の補作、入力の切り出し、Cop 固有の許可で採用件数を増やさない。選んだ候補を調べ終えたら次へ進む。

### 14. 複数の根拠が必要な履歴を調べる

[親子は通り両端だけ保留する固定例](mixed-evidence.ja.md#親子と両端の違い)を対照に、工程 12〜13 の実コードで同一ファイルに異なる根拠が必要な変更を探す。一括コミットに失敗した試行も数える。許可を指定した件数、実際に両方を使った件数、各親子と両端の結果を分ける。

工程 12b は追加の前提がないので、この調査は別に実行する。工程 12c で元のプロジェクトのまま両版で取得できた型の回答と、既存の宣言で採用できる修正を組み合わせる。該当する入力がない場合と、両方の根拠を使っても合成に失敗しなかった場合を区別する。

**実装の着手条件**　実例が 1 件以上あり、`--trust` と `--assume` を片方ずつ外すと対応する変更が保留になる。`--verify=cop` で全親子が通り、`--verify=all` が失敗する原因を、別々の ISeq の証明を合成できないことまで絞り込める。コンパイル設定やリテラル表の違いも先に確認する。

**完了条件**　該当例が 0 件なら母数と再開条件を記録して工程 15 に進む。実装する場合は同じ設定で作った両端の IBF から全変更と根拠の対応を作り直す。中間版の成功を使わず、根拠の欠落・流用、変更の重なり、失敗時にブランチや作業ツリーが変わらないことを検査する。

### 15. 配布物と履歴で効果を確認する

工程 12 の入力に加え、[従来の公式 spec と `-a` 後の 347 件](proof-coverage.ja.md#工程-11-履歴と配布物での再検査)を同じ設定で再測定する。選択した修正と、`--commit=cop`・`--commit=all` で記録し、対応する `--verify` で再検証できた修正を分ける。`--explain` と並列数による差、処理時間、型解析の起動数も残す。

**完了条件**　採用増・採用減・前提の削減・根拠の変更・未対応を入力別に集計し、検査器が読めるようになった件数を別記する。[変更に応じた検査](development-cycle.ja.md#変更箇所に応じた検査)と既知の反例を再確認する。実例の達成数、見送った実装と再開条件、次の入力を引き継ぐ。

### 工程 15 の結果から次の課題を決める

1. 保持対象の実行差がある修正を採用した場合は、再現した最小例と元のファイルの両方で原因を解消する。
2. 単独では採用できても収束後や履歴で失う場合は、候補選択、別の修正との干渉、両端の検査のどこで失ったかを特定する。
3. 採用が増えた場合は、規則を選ぶ際に使わなかった配布物で別の実例と反例を探す。増減がなく前提も外せなかった場合は、工程 12c の未着手の候補から次の入力を選ぶ。

## 工程 16 から 19 の計画

基準は `dev/lean` の [`c64c466`](https://github.com/hanachin/queneau/commit/c64c4668ae90827325c2bbed52cfbc3b0a4487b1)。検査器は[工程 15](delivery-results.ja.md)と同じ。既定の比較条件を維持し、`--lean --sources=iseq,flow,guards` で調べる。Cop 名、Safe 区分、対象のファイル名を採用の根拠にしない。

| 目標 | 実コードで達成と数える条件 |
| --- | --- |
| 前提の適用先を限定する | 意図した場所の修正を残し、同じ名前の別の場所にその許可が及ばない。前提そのものは残る |
| 前提を外す | 同じ修正が以前使った宣言を外しても通り、残る仮定が以前の真部分集合になる |
| 前提なしで追加採用する | 以前は保留した修正が `--assume`、`--trust`、型解析なしで通る |

別の宣言や署名に依存するようになった場合は根拠の変更として記録する。表の項目は重なり得る。各項目について個別比較での達成と、履歴まで検証できた達成を分ける。

### 16. 名前だけでは区別できない修正を探す

**完了。** [評価した 85 件と gem での 26 件](named-evidence.ja.md)で表示した前提を使って再検証し、両版の IBF にある読み出しまで照合した。標準ライブラリの 7 件は前提を外すと別の前提に切り替わった。[実行差を観測した入力](../tool/cop_audit/pristine_names.rb)も CI に追加した。

1. [配布時の 349 件](unsafe-baseline.ja.md#再現手順)で宣言を 0、7、60、66 個と変え、採用 119、172、257、272 件を再現する。`open3.rb` と `pp.rb` の `i == 0` および [`ipaddr.rb` の文字コード](stdlib-observations.ja.md#ipaddr-が-ipv6-アドレスを解析するときの文字コード)を回帰テストにする。入力が前提に反する場合と、許可が別の場所に及ぶ場合を分ける。
2. 7 個から 60 個に増やして通った **85 件**で、各宣言を使う命令と値の出所を両版でたどる。名前付きの宣言が 1 個の 83 件はその 1 個を外し、2 個の 2 件は片方ずつと両方を外して再検査する。証明に表示される宣言だけで再現できるか、ほかの根拠に切り替わるかも調べる。
3. [30 個の gem](../tool/cop_audit/frame-gems.txt) の `lib` で、前回の 3 Cop 限定を外して RuboCop 本体の Unsafe 初期指摘を抽出する。`TargetRubyVersion: 4.1`、`NewCops: disable` で配布時のファイル全体を比べる。規則を選ぶ前に一覧の 2、5、8、…、29 行目の 10 個を工程 19 の検証用に分け、残る 20 個で調べる。同じ修正前後の組は独立の実例として数えない。

**完了条件**　指摘 ID、両版のハッシュ、実際に使った前提、ISeq と命令位置、値の出所、判断できなかった理由を再生成できる。名前の重複と実際に前提が崩れた件数を別々に示す。配布物ごとに対象、除外、重複、測定時間を記録する。工程 17 には二つの `i`、工程 18 には条件を命令から導けそうな実例と対照例を渡す。

### 17. 一つのブロック引数にだけ前提を許す

**完了。** [`block-number` の照合と再検査](number-scope.ja.md)。Open3 の第 2 引数に限定し、PP の 1 件だけを保留に戻せた。Lean で両版の適用先の一意性を示した。値が毎回数値であることと外部から書き換えられないことは仮定として残る。

`open3.rb` の `cmds.each_with_index` が渡す第 2 引数にだけ数値の前提を許したとき、`pp.rb` の `q.seplist` が渡す第 1 引数には使えないようにする。両ファイルを同じ実行に含める。`each_with_index` が実行時にどんな値を渡すかは、許可した範囲でも利用者の仮定として残る。

| `numeric-predicates` と併用する指定 | `open3.rb` | `pp.rb` |
| --- | --- | --- |
| 追加なし | 保留 | 保留 |
| 既存の `number:i` | 採用 | 採用 |
| 前者だけに限定した許可 | 採用 | 保留 |

**実装の着手条件**　両版の IBF から、ブロックを渡す呼び出し、ブロック ISeq、引数の位置、実際に読んだスロットを一意に照合できること。Ruby が集める位置情報と Lean が照合する事実を分ける。行番号やメソッド名だけでは許可しない。既存の指定で区別できるかを先に試し、必要なら明示指定で範囲を限定する方法を一つだけ加える。広い許可への自動切り替えは行わない。

**完了条件**　上表を CLI で再現し、`--explain` で適用先と残る仮定を示す。同じ名前の別のブロック、引数の入れ替え、再代入、2 回目の呼び出し、片側だけの変更、古い証拠の流用を試す。照合が成功したときに許可が当該の値だけに届くことを Lean で示す。一意に照合できない場合は最小例と不足する情報を記録し、実装は保留して工程 18 へ進む。

### 18. 命令から導ける前提を一つ外す

**完了。** [数値を代入した後の 3 件](number-stores.ja.md)で変数名への宣言を外した。105 件中、`numeric-predicates` だけで 8 件から 11 件になった。外部の前提なしの増加は 0 件。内側のブロックからも値を書き換える対照例は保留した。

目標は、実際の Unsafe 修正を少なくとも 1 組、外部の前提なしで新たに採用するか、以前より少ない前提で検証すること。工程 17 の実装が保留でも進める。

1. 工程 16 の 85 件と 20 個の gem から、値の出所と使用箇所を結べる候補を選ぶ。追加の前提が不要になりそうなもの、名前付きの宣言を一つ外せそうなものの順に調べる。同じ条件なら、複数の配布物で見つかった形を優先する。割り込み確認を無視して通った 15 件は分ける。
2. 候補を二系統まで選び、各系統で実例と条件を一つ崩した対照例を固定する。例えば `number:i` のうち `i` が整数であることを示せても、数値メソッドに関する `numeric-predicates` が残る場合がある。`each_with_index` という名前だけから引数の型を導かない。
3. 正常経路、合流、再代入、呼び出し、例外後の再開、割り込みについて、値を使う時点まで条件が保たれることを検査する。両版の IBF と証明を結び、ファイル全体の定理に接続できた範囲だけを実装する。

**完了条件**　宣言を実際に外し、元のファイル全体で変更前後の検査器と両方の設定を比較する。最初の系統で目標を達成したら工程 19 へ進む。反例や不足する根拠があれば記録して次の系統に移る。該当なしの場合も調べた範囲と理由を残し、目標を未達として工程 19 へ進む。

### 19. 別の配布物と Git 履歴で確かめる

**完了。** [検証用の 10 gem](number-validation.ja.md#検証用の-10-個で見つかった例)で、BigDecimal の 1 件からも変数名への宣言を外せた。合計 4 件と Open3 の 1 件は [4 Cop の履歴](number-validation.ja.md#複数の-cop-を一緒に使う)で一括検証できた。外部の前提なしで新たに通った Unsafe の修正は 0 件。[全 Cop の履歴](number-validation.ja.md#全-cop-を使うと何が残るか)では 59 宣言で親子の検証はすべて通り、両端では 7 ファイルと 4 ファイルを保留した。[新しく通る修正が増えたことで一括コミットが止まる例](number-validation.ja.md#数値比較の宣言だけで一括コミットが止まる例)も残した。

規則を固定してから、工程 16 で分けた 10 個の gem で検査する。実例がない場合も母数を残す。[工程 15 の入力](delivery-results.ja.md)の配布時 3,177 件、`-a` 後 347 件、公式 spec 延べ 20,225 組、30 個の gem の従来の 3 Cop と、新しい Unsafe 調査を別々に集計する。

- 初期指摘、収束中に採用した版、履歴に残った実例を分ける。`--commit=cop` と `--commit=all` を同じ初版から実行し、最終ツリーを照合する。親子は `--verify=cop`、両端は `--verify=all` で根拠を取り直す。許可を外す、許可先を変える、別の場所に同名の変数を足す試験も行う。
- [開発サイクルの検査](development-cycle.ja.md#変更箇所に応じた検査)に従い、既知の反例、計測用 MRI、Lean の公理、並列数と説明の有無、インストールした gem で確認する。実装を見送った場合は変更した調査手順を再検査する。

**完了条件**　同じ設定での採用増減、前提の削減、適用先の限定、根拠の変更を指摘ごとに示す。適用先を絞って意図どおり保留した件数も示す。前提が成立しているのに保持対象の実行差を見逃した場合は、先に回帰テストと修正に戻る。未達の目標と未実行の検査を区別し、再開用の入力を残す。

### 今回は見送る実装

- **`lstat!` の型解析**　[33 組の質問](mixed-evidence.ja.md#型の質問が指すソース上の位置)は索引で止まり、解析器の起動は 0 回だった。RBS 同梱の署名にも `Entry_#lstat!` はない。`FileUtils` と `Bundler::FileUtils` の各 7 組は同名の別定義を区別する試験に使う。両版で呼び出し先と必要な性質を特定できる実例を得たら再開する。[型と宣言を合成する条件](#14-複数の根拠が必要な履歴を調べる)も維持する。
- **`optparse.rb` 485 行の三つの代入**　[外側の変数に書き込む実験](frame-moves.ja.md#外側の変数への書き込みをどこまで証明できるか)で、読み出しと書き込みの間に介入がなければ、任意の個数で順序と結果が一致することを示した。[行フックが途中の値を変更する例](stdlib-observations.ja.md#optparserb-の補完中に代入の途中を観測する)では差が出る。現在の観測範囲では保留を維持する。

## 工程 20 の記録

**別々のメソッドで使った証明の合成が完了した。** [最小例](#二つのメソッドで一括検証を再現する)と [`time.rb`、Matrix、BigDecimal、`resolv.rb` の実測](composed-methods.ja.md)で、[判定の仕組み](composed-methods.ja.md#lean-が確かめること)と境界を検査した。

| 当初の完了条件 | 確認したこと |
| --- | --- |
| 片方ずつ直した 2 版と最終版を同じ初版から検査する | [2 Cop の両順序](../tool/cop_audit/check_composed.sh)で親子と両端が通り、生成した一括コミットの証明と一致した。別メソッドの根拠を流用する例や命令を壊した例は保留された。 |
| 中間コミットの採否に頼らず、ファイル全体の実行を照合する | [`Composed.binary`](../tool/flow_check/Composed.lean) に両版の命令、親子の参照、例外処理表、復帰時の割り込み確認を接続した。 |
| 工程 19 の入力と宣言を固定して再検査する | 59 宣言で保留だった 11 ファイル中 8 ファイルが通った。最後まで変更した ISeq が重ならない 6 件のうち 5 件を含む。[同じ履歴の途中と最終版](composed-methods.ja.md#工程-19-の履歴を再検査した結果)で確認した。 |
| `rubocop -a` 後の `time.rb` で前提を戻さずに組み合わせる | [`ScopedPolls.full_step`](../tool/flow_check/ScopedPolls.lean) で数値比較のあるメソッドの割り込み確認をすべて保持した。[履歴を作り直した場合も検証できた](composed-methods.ja.md#rubocop--a-後の-timerb)。 |
| 履歴の部分区間で一つの ISeq だけに変更が残る場合を調べる | [`Time.apply_offset` の比較と復帰命令](composed-methods.ja.md#履歴の途中から検証した場合)で、`Composed.disjoint` が二つの変更区間に重なりがないことを示した。 |

## 工程 21 の記録

**[多重代入と別のメソッドの修正](mixed-frames.ja.md)を、一つの証明にまとめた。** `pp.rb` と `optparse.rb` の両方で、`--commit=all` と `--verify=all` が同じ根拠を返した。Cop ごとの採否を両端の判定には使わない。

| 完了条件 | 確認したこと |
| --- | --- |
| 同じフレーム内の変更と、親を参照する変更の両方を扱う | [`Mixed.at_store`](../tool/flow_check/FrameComposition.lean) が代入直後の状態を示す。`Mixed.addresses` と `Mixed.next_write` が両版の親と次の書き込み先を照合する。[数値比較の 717 組](../test/lean_numbers_check.rb)でも代入を二つ加えて採否と根拠が変わらないことを確認した。 |
| 入口、作用、例外、割り込みを保つ | [`Trace.agreement`](../tool/flow_check/FrameTrace.lean) で実行を比較した。任意引数や例外処理表を変える対照例を拒否し、[計測用 MRI](../tool/flow_check/mri/mixed_frames.rb) でコールバックが親の値を変える場合や再試行を含む 64 組を照合した。 |
| 前提を増やさずに親子と両端を検証する | [`Mixed.of_existing`](../tool/flow_check/FrameEntry.lean) で両モデルが扱う入力の実行条件を比較した。[3 Cop の検査](../tool/cop_audit/check_composed.sh)に加え、全 Cop・59 宣言で 69 コミット相当を一括検証できた。2 ファイルで使った 11 宣言は親子の検証で使ったものと一致した。 |
| 実行時の前提を点検する | [`English` が読み込まれていない例](stdlib-observations.ja.md#一括で検証した版と-english-の読み込み)と [`arity` の結果を変えた例](stdlib-observations.ja.md#コールバックの-arity-が整数を返さない場合)で、修正後だけ例外が出た。必要な宣言を省くと保留した。 |
| 工程 20 と同じ入力で比較する | [同じ履歴の比較](mixed-frames.ja.md#標準ライブラリと-30-gem)で標準ライブラリの保留が解消した。30 gem の判定は同じで、59 宣言では GetoptLong が残った。 |

## 工程 22 の記録

**[同じ比較に対する二つの書き換え](ordered-predicates.ja.md)を一括で検証した。** [工程 21](https://github.com/hanachin/queneau/commit/44b98f253487535bf4cc10fabf540f95b77d4660)が比較の基準。検査器は [`18d7f7d`](https://github.com/hanachin/queneau/commit/18d7f7d155b8800131716bbde7b5c79ef2ed1fce)。

| 完了条件 | 確認したこと |
| --- | --- |
| 最初と最後の IBF から同じ呼び出しと中間の演算を特定する | [最小例](#一つの比較を二度直す最小例)と GetoptLong の 9 か所で成功。`OrderTest.same` で等式をつなぎ、`Context.orderTests_requires` で[条件の同値性](ordered-predicates.ja.md#一つの区間として検証する)を示した。 |
| 評価順、作用、例外、割り込み時の条件を維持する | [計測用 MRI の 108 組と配布時のコードの 10,848 入力](ordered-predicates.ja.md#計測用-mri-と配布時のコード)で照合。呼び出し元のスタックに残る一時値を観測しないという従来の条件が要る。 |
| 宣言を増やさず、壊れる例も確かめる | `integer-order:length` と `numeric-predicates` の片方を外すと保留。[2 回目の結果が整数でない例](stdlib-observations.ja.md#2-回目の-length-が整数を返さない場合)では実行結果が変わった。 |
| 個別の採否と最終版を分けて比べる | 59 宣言では [20 gem の Unsafe](ordered-predicates.ja.md#個別の修正案を再検査する)が 678 件中 66 件から 75 件に増えた。最終版は従来と同じ。[30 gem の両端](ordered-predicates.ja.md#配布時から全-cop-で修正を繰り返す)は 219 から 220 ファイルに増え、標準ライブラリは 32 のまま。公式 spec、反例と対照例も再検査した。 |

[途中の区間を調べる検査](https://github.com/hanachin/queneau/commit/67810436d5a3075841f6680165aeb8a8ccabf2b3)で、一つにまとめた履歴の 13,530 区間すべてを検証した。[文字列末尾のコピー](entry-conditions.ja.md#末尾の文字列をコピーする場合)は [`220a7af`](https://github.com/hanachin/queneau/commit/220a7af0eb734dddd33a39b98e6516cce19e4dcd) で入口の条件を取り出せるようにした。宣言を使って検証した 27 ファイルすべてで、入口の条件を得た。

## 工程 23 と 24 の記録

**`s` や `seconds` という名前への前提を、実際の値を作った処理の条件に分解した。** 以下は実験用の定理。どちらの変数についても、実行時にその条件が成立することまでは示せず、CLI の判定には加えていない。

| 工程 | 確かめたこと | 残った条件 |
| --- | --- | --- |
| 23　[分岐](guarded-numbers.ja.md)と[受け手](guarded-receivers.ja.md) | [`c9adfa8`](https://github.com/hanachin/queneau/commit/c9adfa8b11fe1e6a9cf8bdcbef19db8e5e939e94) と [`cf441a4`](https://github.com/hanachin/queneau/commit/cf441a485ebb357e8520c2fdad2b72d13d0be91a)。`Time.strptime` で `:seconds` を読む呼び出し、`fu_blksize` で先頭の引数を使う呼び出しを特定した。49 組の IBF と計測用 MRI の 232 回の実行を検査した。 | 戻り値の性質、途中の割り込みから復帰した状態、`raise` の経路から通常復帰しないことなど。 |
| 24　[呼び出し元からの引数の受け渡し](guarded-calls.ja.md) | [`455e6d1`](https://github.com/hanachin/queneau/commit/455e6d1d89ab34d40324a3bfbe30031a30ea94c8)。`GuardedNumbers.Forward.whole` に接続できたのは 27 組中 8 組。計測用 MRI の 56 回と `FileUtils.compare_stream` の 48 回を検査した。 | 各回の呼び出し先、実際の引数についての `blksize` の戻り値など。`each` の実装は外部操作。メソッド入口で処理が挟まる場合は別の定理で条件を調べた。 |

## 工程 25 の記録

[比較まで進むときの条件](guarded-slots.ja.md)を、[工程 24 後の版](https://github.com/hanachin/queneau/commit/7f3bd63dfb8253e123da9b28d95d80466a09cd3e)と比べた。途中の処理が変数の値を替えても、読み直した値が数値であることを導ける条件を Lean で示した。実際の呼び出し先が異なる回、比較を通らない分岐、例外で抜けた回を区別した。

- `Time.strptime` 132 回、`FileUtils.compare_stream` 84 回で、代入元の呼び出しが戻ってから比較まで進んだか、どんな値を読んだかを照合した。命令とキーや呼び出し先を取り違えた例は実験の検査で拒否した。実際の戻り値や分岐後の変数が条件を満たさない場合には、同じ場所でも結果が変わった。
- `number:seconds` と `number:s` のうち外せた宣言は **0 個**。追加採用、採用減とも 0 件。CLI への組み込みは保留。再開には、その回の受け手と戻り値、比較までの外部操作について根拠が要る。既存の `--trust` は数値の性質を扱わない。

## 工程 26 の記録

[工程 25](https://github.com/hanachin/queneau/commit/1dbe4317a087946a82526c864231730875be0f82)に続き、[Shellwords のマッチの開始位置](match-offsets.ja.md)を調べた。[Lean の実験](https://github.com/hanachin/queneau/commit/1f653d9a88d5c4a4d123d99cf8444f6210cd1fb0)では、全体一致の `begin(0)` が返す位置と、後で `$~[0]` が読む文字列を区別した。IBF の 32 組と 96 回の実行を照合した。最初のマッチの呼び出し先、実際の戻り値、比較までに書き換わる場合の根拠は残る。外せた `number:b` は **0 / 1**。誤った仮定の下で実行差があることを確認し、この推論の CLI への組み込みを見送った。

[37 宣言を使う履歴](ordered-predicates.ja.md#最終版を検証するのに必要だったもの)の `number:` 8 個に依存した 25 か所すべてで、[条件を一つずつ崩す例](number-intervals.ja.md)を作れた。たとえば `number:%` は整数の剰余と文字列の書式指定を区別できない。宣言を減らす場合は、どの入力でどの値が使われるかを確かめる必要がある。既定の比較や明示された宣言の解釈は変えていない。

[数値の 8 宣言を外した 29 宣言で最初から直す](number-intervals.ja.md#標準ライブラリと-30-gem-を一緒に直す)と、上の 25 か所は元のまま残った。変更した 252 ファイルすべてで両端の比較が通り、Cop 別の 164 コミットと一括の 1 コミットは同じ最終版になった。7 ファイル以外の判定は途中も含め 6,957 件すべてで一致した。

## 工程 27 の記録

### 27. 一つのローカル変数の読み出しに既存の整数の条件を使う

[結果と再現手順](timeout-comparison.ja.md) · [実装](https://github.com/hanachin/queneau/commit/8d8d980fa79a49e8a5bc7d52a57efc1e0da866f3) · [初版の指摘を追跡する集計](https://github.com/hanachin/queneau/commit/22948e0dd6bf61403fa821350e7b91121f77351b)

- **使った前提**　`Timeout.timeout` の同じ比較に使う整数の条件を再利用し、`number:sec` を加えずに済んだ。別のスロットや呼び出しには適用しない。親子の検証と一括検証で[必要な前提が違う履歴](timeout-comparison.ja.md#どこから検証するか)もある。
- **証明と実行**　[実際の命令と定理](timeout-comparison.ja.md#lean-で示した範囲)を照合した。計測用の MRI で 384 回、通常の MRI で各版 1,557 回実行した。[前提が崩れた例](timeout-comparison.ja.md#前提が崩れた例)も記録した。
- **実コードと回帰検査**　配布時の `timeout.rb` を全 Cop で直すと 18 コミットと 1 コミットで同じ最終版になった。両端、親子と 171 区間の検証がすべて通った。[標準ライブラリと 30 gem の測定](timeout-comparison.ja.md#採用数の変化)で採用が増えた式は 1 件。公式 spec と既知の反例では[判定に差がなかった](timeout-comparison.ja.md#回帰検査)。

## 工程 28 の記録

### 28. 同じ名前への前提をファイル単位で絞る

[比較結果と再現手順](file-numbers.ja.md) · [実装](https://github.com/hanachin/queneau/commit/a9b165c2c16478aca11b6003950f57187b78bbcd) · [使い方](assumption-laws.ja.md#数値をゼロと比較する)

- **どこに使えるか**　`number:%` を全体に指定すると整数の剰余にも文字列の書式指定にも及ぶ。`file-number:prime-0.1.4/lib/prime.rb:%` に絞ると、Prime の 10 か所が通り、`Time.parse` の 2 か所は保留になった。既定の判定は変えていない。
- **証明と対照**　[選ばれた命令区間ごとに両版の名前とパスを照合した](file-numbers.ja.md#lean-が確かめること)。探索中の名前を除き、代入元が分かる場合の証拠も再検査した。[同じ内容の別ファイル](file-numbers.ja.md#同じ内容を別のパスに置く)、同じファイルの別の名前、実行結果の変わる例を対照にした。
- **測定**　`%` と `x` を使う 8 組について、選び方 256 通りを[同じ 142 件](file-numbers.ja.md#どの修正を選べるか)で比較した。[7 ファイルの履歴](file-numbers.ja.md#同じ-7-ファイルを全-cop-で直す)と[1,808 ファイルの履歴](file-numbers.ja.md#標準ライブラリと-30-gem-を一緒に直す)で、Cop 別と一括の作成、親子と両端の検証、表示した宣言による再検査を実施した。[公式 spec と既知の反例](file-numbers.ja.md#回帰検査)では既存の判定が一致した。

## 工程 29 の記録

### 29. 指定した数値の前提だけを使う

[指定方法と対照例](standalone-numbers.ja.md) · [実装](https://github.com/hanachin/queneau/commit/e2f48c8b813c19a35b99f1f957555dd15a918008) · [一括検証の記録](standalone-histories.ja.md)

- **指定できる範囲**　`file-number:prime-0.1.4/lib/prime.rb:%` を単独で指定すると、[142 件のうち 10 件](standalone-numbers.ja.md#一つの-cop-でどこが直ったか)を採用した。全体の `numeric-predicates` が許す別の 12 件、`time.rb` の 2 件、同じファイルに置いた `Enumerator#size` の例はいずれも保留になった。既定の判定と全体への明示的な指定は維持した。
- **証明と限界**　全体に数値の前提を置かない場合、同じ規則で同じ命令区間を許すための[必要かつ十分な宣言が説明に含まれる](standalone-numbers.ja.md#説明に必要な宣言が残るか)。その名前の値が実行時に宣言を満たすかは利用者の前提。[別のメソッドで同じ名前を使う例](standalone-numbers.ja.md#matrix-の同じ名前に及んだ例)ではこの違いが現れた。
- **履歴と回帰検査**　[1,808 ファイルに全 Cop を適用](standalone-histories.ja.md)した。数値の前提なしと Prime の `%` を指定した場合で、最終版の差は同じ 10 か所だけだった。[`pp.rb` と `optparse.rb`](standalone-histories.ja.md#多重代入と別のメソッドの修正をまとめる)は宣言なしで 65 コミット、`arity` の 1 宣言で 66 コミットを一括検証できた。[公式 spec、既知の反例と計測用 MRI](standalone-histories.ja.md#比較の条件と回帰検査)も検査した。

## 次の工程

### 30. 代入された値と同名の仮引数を区別する

**問い**　[Matrix の `size`](standalone-numbers.ja.md#matrix-の同じ名前に及んだ例) で、`Matrix.diagonal` の `size = values.size` に続く比較を直し、`Vector.zero(size)` の比較を保留できるか。ほかのファイルの `size` に前提を置かず、同じファイルの別の代入や引数にも自動で適用しない。

1. **既存の根拠を再現する。** [元の 142 件のうち 48 件を選んだ条件](standalone-numbers.ja.md#以前の-48-件はどこまで同じか)を使う。[代入元をたどった 4 件の記録](standalone-numbers.ja.md#代入元と代入先の名前での違い)と、入力のハッシュ、ISeq 番号、値を作った命令から比較までの位置を照合する。`via` などの表示項目は集計に使い、許可する根拠は両版の命令から求める。
2. **代入の直後から始める。** Matrix の `size` と BigDecimal の `int_part` は、値を得た呼び出しから代入、読み出しまでが連続する。[既存の証拠](../tool/flow_check/NumberStores.lean)を使い、パス、呼び出した名前、代入先の組を指定したときに、選んだ読み出しで比較まで値を保てる条件を Lean で示す。仮引数、捕捉、別の代入元、書き換えた側だけの根拠、代入を飛び越す分岐を対照にする。別のメソッドに同じ名前の組がもう一つある場合も試す。戻り値と比較の振る舞いには依然として仮定が要る。
3. **途中の処理を分ける。** [Time と OpenStruct](number-stores.ja.md) では、比較までに制御が外に移る可能性がある。外部からスロットを書き換えられる場合の反例、割り込みと例外を調べる。直後と同じ条件で通せないときは保留し、必要な追加条件を明記する。
4. **実際の採否を比べる。** 読み出しと根拠を両版で特定できたら、全体への宣言を使わずに利用者が選べる形を試す。既存の `file-number:` は意味を変えない。複数の根拠を併用したとき、実際に要ったものだけで再検査する。[同じファイルの同名の値](standalone-numbers.ja.md#一つの名前がいくつの場所に及ぶか)のうち許可が及んだ範囲を集計する。

**完了条件**　少なくとも Matrix と BigDecimal の 2 件で、代入先を名前だけで許可せず検証し、`Vector.zero` と代入元の異なる対照を保留する。4 件それぞれについて通った命令経路か、足りない条件と反例を記録する。個別の採否、公式 spec と既知の反例、両形式の履歴、宣言を一つずつ外した結果、計測用 MRI と Lean の定理を[開発サイクル](development-cycle.ja.md)に沿って確認する。

## 引き継ぎ

検査器の基準は [`e2f48c8`](https://github.com/hanachin/queneau/commit/e2f48c8b813c19a35b99f1f957555dd15a918008)。工程 29 の測定と試験を含む `dev/lean` の先頭から作業する。[ファイル別の入力](../tool/cop_audit/README.md#ファイルごとに数値の前提を変える)と[37 宣言の結果](../tool/cop_audit/README.md#以前の数値比較の根拠をファイルごとの指定に移す)を用意する。`37.record` の `.declared.proof.sites[]?.assigned_number` がある 4 件を使う。[比較の開始位置とファイル指定での結果](standalone-numbers.ja.md#代入元と代入先の名前での違い)と、[履歴での証明](standalone-histories.ja.md)を参照。

[Timeout のゼロ比較](../tool/cop_audit/README.md#timeout-のゼロ比較を検査する)、[GetoptLong](#一つの比較を二度直す最小例)、[`pp.rb` と `optparse.rb`](../tool/cop_audit/README.md#pprb-と-optparserb-の一括検証)、[`time.rb` と Matrix](../tool/cop_audit/README.md#timerb-と-matrix-の一括検証)は回帰検査に使う。[持続モード用の依頼文](#持続モードに渡す依頼文)

### 工程 16〜19 の記録

- **16**　[名前付きの前提](named-evidence.ja.md)の適用箇所と読み出す値を調べた。実装は [`230ddc3`](https://github.com/hanachin/queneau/commit/230ddc3bc422c0b8c2c80b058b0c663d31d4631b)。
- **17**　[ブロック引数の許可](number-scope.ja.md)を両版の IBF に照合し、Open3 の修正を維持して PP の同名引数を除いた。実装は [`1867045`](https://github.com/hanachin/queneau/commit/1867045add58b5afe7c1624fe41731f6f56fe480)。
- **18**　[代入元から数値の条件を導く検査](number-stores.ja.md)で、実コード 3 件から `number:名前` を外した。実装は [`4b49282`](https://github.com/hanachin/queneau/commit/4b49282f6bab08167016a060e8111a1b8cc3411c)。
- **19**　[別の配布物と Git 履歴での検証](number-validation.ja.md)。検査器を固定した後、検証用 10 gem でもう 1 件から同じ種類の宣言を外せた。[4 Cop の履歴](number-validation.ja.md#複数の-cop-を一緒に使う)ではこの 4 件と Open3 の 1 件を両形式で再検証した。[前提の削減が両端まで届かない例](number-validation.ja.md#数値の前提を親子だけで外せた例)も記録した。

### 工程 12〜15 の記録

- **12**　[`pp.rb` と `optparse.rb` の実行差、配布時の 3,177 指摘と収束後の版](pristine-results.ja.md)を再現した。35 ファイル中、比較できたのは 32 ファイル。実行差があった対象は保留した。
- **13**　[末尾の命令と同じフレームの代入](frame-moves.ja.md)で 88 件、[親フレームを参照する代入](frame-moves.ja.md#工程-13b-外側のフレーム)で 1 件を新たに採用した。`lstat!` については宣言を外すと保留に戻った。
- **14**　[型の許可と宣言の両方を必要とする履歴](mixed-evidence.ja.md#工程-14-二つの根拠がそろった実例はあるか)は実コードで 0 件。調査を終え、合成規則の実装は見送った。対照例は親子の検査に通り、両端だけが保留になった。
- **15**　[`resolv.rb` の分岐先](frame-moves.ja.md#工程-15-分岐先に同じ命令が並ぶ場合)を照合し直した。新規採用の 89 件すべてを [114 コミットと一括の 1 コミット](delivery-results.ja.md#コミットを作って検証する)で再検証した。[別の配布物](frame-moves.ja.md#別の配布物での検証)でも 14 件増加した。`-a` 後の 347 件、公式 spec 延べ 20,225 組の増減は 0 件。

### 工程 6〜11 の記録

- **完了**　[工程 6 の基準値と再現手順](proof-coverage.ja.md)、[工程 7 の命令・定理・実測](proof-coverage.ja.md#工程-7-代入と分岐)。`dev/lean` の `861157e` と比べ、条件式 576 組中 32 組を新たに採用、8 組で宣言が不要になった。434 は採用、146 を含む実行差のある 344 組は保留。公式 spec と標準ライブラリでの採用増減は 0。
- **調査済み**　[工程 8](proof-coverage.ja.md#工程-8-実コードで前提を外す)。`ef9e34b` を基準に、`optparse.rb` と `time.rb` の宣言を一つずつ外した。どちらにも [`false` を受け取る反例](stdlib-observations.ja.md#ブロックの後とメソッドの入口で値を変える)があり、保留からの新規採用と前提削減は 0。別に RDoc の読み取りエラーを解消し、69 件を検査でき、57 件を採用した。
- **完了**　[工程 9](proof-coverage.ja.md#工程-9-ブロックの前に読んだ受け手)。`7c6d6c3` に比べ、`sync-yield:audit` で先読みの 6 件を新たに採用し、読み直しを含む 3 件を保留。1,764 組の MRI の記録が一致した。固定した公式 spec と標準ライブラリでの増減は 0。
- **完了**　[工程 10a](argument-evidence.ja.md#10a-位置引数)。`684711a` と比べ、位置引数の固定例 11 組で、追加採用は RBS 4 組、Spinel 4 組、TypeProf 5 組。実際に渡す値に戻り値の前提が当てはまることは許可した範囲で仮定する。
- **完了**　[工程 10b](argument-evidence.ja.md#10b-キーワードとオーバーロード)。`d8ff2e9` と比べ、キーワードの固定例 14 組で、追加採用は RBS 6 組、Spinel 9 組、TypeProf 9 組。手書きの署名も要求すると、推論だけで追加した 3 組は保留になった。
- **完了**　[工程 10c](argument-evidence.ja.md#10c-ブロック)。`ca5f97a` と比べ、19 組で新たに 1 組を外部の前提なしで採用。ブロック付きの許可で追加したのは RBS 8 組、Spinel 7 組、TypeProf 9 組。誤った署名を信頼すると `--verify=all` が実行差を見逃す例も確認した。
- **完了**　[工程 11](proof-coverage.ja.md#工程-11-履歴と配布物での再検査)の実装は [`4e8ee13`](https://github.com/hanachin/queneau/commit/4e8ee13e3c29a81ace6fe7afafdfa5ac9c5d5e92)。[同じファイルの 7 組](mixed-evidence.ja.md)で RBS と TypeProf を併用すると、`2cb7697` と比べて全対象をまとめて証明できる組は 1 から 5 に増えた。CLI は両版とも 19 か所中 17 か所を選択。選んだ修正をまとめてコミットし再検査できたのは 3 か所から 17 か所に増えた。工程 6 の入力での再集計、反例、計測用 MRI、配布物の検査まで終えた。

### 一つの比較を二度直す最小例

GetoptLong の 467 行目を 1 メソッドにした。最初は二つの Cop をまとめて指定し、次に同じ初版から左右の交換と述語への変更を別々にコミットする。工程 21 では 2 コミットの親子の検証だけが通った。工程 22 ではどちらも `--verify=all` で同じ証明を得る。リポジトリのルートから Bash で実行する。

```sh
(
  set -euo pipefail
  root=$PWD
  export BUNDLE_GEMFILE="$root/Gemfile"
  (cd tool/flow_check && lake build flow-check)
  cd "$(mktemp -d)"
  git init -q -b main
  git config user.name Fixture
  git config user.email fixture@example.invalid
  git config commit.gpgsign false
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n' > .rubocop.yml
  cat > length.rb <<'RUBY'
def given?(arguments)
  0 < arguments.length
end
RUBY
  git add .rubocop.yml length.rb
  git commit -qm distribution
  start=$(git rev-parse HEAD)
  q=(bundle exec ruby "$root/exe/queneau" "--lean=$root/tool/flow_check/.lake/build/bin/flow-check"
     --sources=iseq,flow,guards -j1 --explain --assume=numeric-predicates,integer-order:length)
  "${q[@]}" --only=Style/YodaCondition,Style/NumericPredicate --commit=all > .git/all.jsonl
  "${q[@]}" --verify=all "$start..HEAD" > .git/direct.jsonl
  git switch -qc separate "$start"
  for cop in Style/YodaCondition Style/NumericPredicate; do
    "${q[@]}" "--only=$cop" --commit=cop > ".git/${cop#*/}.jsonl"
  done
  test "$(git rev-list --count "$start..HEAD")" = 2
  git diff --exit-code main HEAD
  "${q[@]}" --verify=cop "$start..HEAD" | jq -c '.matched_by["length.rb"]'
  "${q[@]}" --verify=all "$start..HEAD" > .git/both.jsonl
  for file in all direct both; do
    jq -cS 'select(.event == "complete" or .event == "verified") | .explanation' \
      ".git/$file.jsonl" > ".git/$file.proof"
  done
  cmp .git/all.proof .git/both.proof
  cmp .git/direct.proof .git/both.proof
  jq -e '.["length.rb"][0].proof.sites[0].order_test' .git/both.proof
  cat length.rb
)
```

[GetoptLong のファイル全体で再現する手順](../tool/cop_audit/README.md#getoptlong-で一つの比較を二度直す)では、9 か所で同じ合成を使う。

### 多重代入の一括検証を再現する

`pp.rb` と `optparse.rb` の変更を一つのファイルに集めた[インストール後の検査](../tool/cop_audit/check_installed.sh)では、`n = xs.length` の後の `n == 0` を `n.zero?` に直す。`number:n` を渡さず、親を参照する代入と同時に証明する。別名が使えるように、最初から `require "English"` がある入力を使っている。

```sh
(cd tool/flow_check && lake build flow-check site-inventory)
bundle exec ruby test/lean_composed_check.rb -n '/move/'
bash tool/cop_audit/check_installed.sh
```

[配布時の 2 ファイルで一括検証を再現する手順](../tool/cop_audit/README.md#pprb-と-optparserb-の一括検証)には、全 Cop での測り方もある。

### 二つのメソッドで一括検証を再現する

工程 20 の例。初版から別々に作った両形式の履歴を検証する。`--commit=all` で 1 コミット、`--commit=cop` で 2 コミットを作れ、両端の証明が一致する。

```sh
(
  set -eu
  root=$PWD
  export BUNDLE_GEMFILE="$root/Gemfile"
  (cd tool/flow_check && lake build flow-check)
  work=$(mktemp -d)
  cd "$work"
  mkdir initial
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n' > initial/.rubocop.yml
  cat > initial/both.rb <<'RUBY'
def pair(a, b)
  a, b = b.divmod(a)
  return a, b
end

def empty(xs)
  n = xs.length
  n == 0
end
RUBY
  q=(bundle exec ruby "$root/exe/queneau" "--lean=$root/tool/flow_check/.lake/build/bin/flow-check"
     --sources=iseq,flow,guards -j1 --assume=numeric-predicates --explain)
  for mode in cop all
  do
    cp -R initial "$mode"
    (
      cd "$mode"
      git init -q -b main
      git config user.name Fixture
      git config user.email fixture@example.invalid
      git config commit.gpgsign false
      git add .rubocop.yml both.rb
      git commit -qm distribution
      start=$(git rev-parse HEAD)
      "${q[@]}" --only=Style/NumericPredicate,Style/RedundantReturn "--commit=$mode" > ../"$mode.create"
      "${q[@]}" --verify=cop "$start..HEAD"
      "${q[@]}" --verify=all "$start..HEAD" > ../"$mode.verified"
      git rev-parse 'HEAD^{tree}' > ../"$mode.tree"
    )
    jq -cS .explanation "$mode.verified" > "$mode.proof"
  done
  cmp all.tree cop.tree
  cmp all.proof cop.proof
  jq -cS 'select(.event == "complete") | .explanation' all.create > created.proof
  cmp created.proof all.proof
)
```

`a, b = b.divmod(a)` を省いた例では、`return` だけの検証が `guards` から `flow` に変わる。両方の例とも数値比較と一緒に検証できる。[配布時の `time.rb`、Matrix、BigDecimal の再現方法](../tool/cop_audit/README.md#timerb-と-matrix-の一括検証)もある。

### 工程 17 の二つの引数を再現する

`mri` は MRI 4.1.0preview2 のソースを展開した絶対パス。リポジトリのルートで実行する。

```sh
git status --short --branch
git log -1 --oneline
bundle check
(cd tool/flow_check && lake build flow-check)
tool="$PWD/tool/cop_audit"
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
out=$(mktemp -d)
bundle exec ruby "$tool/pristine_pairs.rb" extract "$mri" "$checker" "$out/pairs.jsonl.gz"
gzip -dc "$out/pairs.jsonl.gz" | jq -c '
  select(.id == "lib/open3.rb:Style/NumericPredicate:0" or
         .id == "lib/pp.rb:Style/NumericPredicate:0")' > "$out/examples.jsonl"
printf '%s\n' numeric-predicates number:i > "$out/laws"
bundle exec ruby "$tool/snapshot.rb" record mri-4.1.0-preview2@30054fe83a \
  "$checker" "$out/laws" "$out/examples.jsonl" |
  jq -c 'select(.id) | [.path,.plain.status,.declared.status,.declared.proof.assume]'
```

基準では両方とも宣言なしで `held`、2 宣言で `matched`。[プリンターを変えた例](stdlib-observations.ja.md#二つのブロックが同じ引数名を使う場合)と [349 件の集計](unsafe-baseline.ja.md#再現手順)に進む。同じ `pairs.jsonl.gz` を使える。

### 持続モードに渡す依頼文

Queneau の dev/lean で doc/plan.ja.md の「次の工程」「引き継ぎ」、doc/standalone-numbers.ja.md と doc/development-cycle.ja.md を読み、工程 30 を進めてください。Matrix.diagonal の size を直して Vector.zero の引数 size を保留できるように、ファイルと代入元を両版の命令から照合してください。BigDecimal、Time、OpenStruct も調べ、代入の直後と途中に呼び出しを挟む場合を分けてください。既定と既存の指定は維持し、実行差、証明、初期指摘と両形式の履歴を照合してください。
