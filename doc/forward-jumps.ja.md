# 分岐が合流する場所の割り込み確認

`queneau --diff --assume=unobserved-forward-jumps` は、分岐の末尾をまとめたときに増えたり、消えたり、代入の前後に移動したりする前方ジャンプを扱います。[真偽値の分岐を省く場合](branch-polls.ja.md#条件式から真偽値を取り出す場合)は、元の式だけにある前方ジャンプにも同じ前提を使います。**片方だけにある確認では割り込みが発生せず、実行状態に変化がなく、確認の回数自体も観測しない**という前提です。既定ではこの前提を置きません。短絡評価で消える `branchif` については、[別の前提で分岐の向きも検査します](branch-polls.ja.md)。

```ruby
# 修正前
if flag
  $choice = fetch(1)
else
  $choice = fetch(2)
end

# 修正後
$choice = if flag
            fetch(1)
          else
            fetch(2)
          end
```

メソッドの末尾に置くと、修正前の MRI はどちらの分岐にも代入と `leave` を出力しました。修正後は代入と `leave` を共用し、`flag` が真の経路で `fetch(1)` の後に `jump` が増えました。MRI は前方への `jump` でも割り込みを確認します。

## 割り込みを注入すると何が変わるか

[計測用 MRI](../tool/flow_check/mri/live.inc) で、呼び出し側が `Interrupt` を捕捉し、`ensure` も実行する[固定例](../tool/flow_check/mri/forward_jumps.rb)を使いました。表の注入位置は、実行した条件分岐とジャンプのうち割り込み確認を行った順です。メソッドから戻るときの確認は数えません。`$choice` の初期値は `0` です。

| 入力と注入位置 | 修正前 | 修正後 |
| --- | --- | --- |
| 真、注入なし | `fetch(1)` の後に `1` を代入 | 同じ |
| 真、1 回目 | 該当する確認がなく `1` を代入 | `fetch(1)` の後に `Interrupt`。代入前なので `0` のまま |
| 偽、1 回目 | `fetch(2)` の前に `Interrupt` | 同じ |
| 真、`fetch(1)` が失敗 | 代入前に `ArgumentError` | 同じ |

`rescue` 内で両方の分岐にある `finish` を一つにまとめた場合も確認しました。追加されたジャンプに割り込みを注入すると `finish` は呼ばれず、`ensure` の `cleanup` は実行されました。テスト用に決めた位置で例外を発生させています。通常の実行での発生頻度は測っていません。

また、各分岐で初めて同じローカル変数に代入する例では、[Proc を共有できるかどうかが変わりました](safe-autocorrection.ja.md#proc-を共有する場合)。この差は割り込みに依存しません。割り込みの前提だけではこの変更を採用できません。

## ローカル変数に代入する場合

`if flag then value = 1 else value = 2 end` を `value = if flag then 1 else 2 end` に直すと、実行する代入はどちらも 1 回です。MRI 4.1 はコンパイル時に代入箇所が一つか複数かを記録します。`Ractor.make_shareable(-> { value })` ではこの違いが見えます。

`--assume=closed-captures,unobserved-forward-jumps` では、**Proc の共有時に調べる名前は、比較するファイルの ISeq が捕捉する名前に限られる**と仮定します。`closed-captures` は `unobserved-branch-polls` とも組み合わせられます。分岐やジャンプで割り込みを確認する位置の違いはそれぞれの条件で別に検証します。

[Lean の検査](../tool/flow_check/LocalStates.lean)は元のバイト列を残したまま、次の点を調べます。

- 前後でローカル変数表と捕捉情報が同じ。変更する変数名は、どちらのファイルでも一つも捕捉されていない。別のメソッドで同じ名前の変数を捕捉する場合も保留する。
- 変わる 2 ビットは引数以外の変数の `lvar_initialized` と `lvar_reassigned` の間の変更に限る。各 ISeq 内でその変数に書き込む命令を数え、一方が 1 箇所、他方が 2 箇所以上であることを確かめる。外側の変数への代入は数えない。
- `binding` または `eval` を直接呼ぶファイルではこの差を許可しない。処理の順序、変数の位置、代入の内容、例外処理は従来どおり検査する。

MRI の [`env_copy`](https://github.com/ruby/ruby/blob/30054fe83a/vm.c#L1594-L1645) は、Proc が読む名前を環境内で探し、該当する変数の再代入情報を参照します。`Reassignment.visible` は、許された名前で各スロットを調べると、名前が一致するかどうかと、一致した場合のフラグが前後で等しいことを示します。`Reassignment.adaptive` は、それまでの応答で検索順や打ち切りを決める関数にも使えます。MRI の C 実装とこのモデルの対応は実機でも調べました。

### ファイルの外から変数を捕捉する例

次の観測側のコードを別のファイルに置くと、メソッドの定義に `binding` もブロックもなくても、前提は崩れます。`target` は上の条件付き代入の後に `value` を返すクラスメソッド `probe` を持つクラスです。

```ruby
env = nil
trace = TracePoint.new(:return) do |event|
  env = event.binding if event.method_id == :probe && event.self == target
end
trace.enable { target.probe(true) }
Ractor.make_shareable(eval("-> { value }", env)).call
```

MRI 4.1.0preview2（`30054fe83a`）でメソッドは両方とも `1` を返しました。最後の行は修正前に `Ractor::IsolationError`、修正後に `1` になりました。検査器は外部の観測者を検出できません。

[固定入力の実行検査](../tool/flow_check/mri/local_states.rb)では、対象より前の変数を 0 個から 64 個までの 19 通りにし、条件に `nil`、`false`、`true`、`0` を渡しました。値を返す場合、別の変数だけを捕捉する場合は各 76 組で結果が一致しました。対象を直接捕捉する場合、入れ子で捕捉する場合、上のように後から捕捉する場合は各 76 組すべてで共有可否が変わりました。

## インスタンス変数に代入する場合

`if flag; @choice = fetch(1); else; @choice = fetch(2); end` では、代入を実行するのは片方の分岐だけでも、MRI の命令列には書き込みが二つあります。`@choice = if flag; fetch(1); else; fetch(2); end` では書き込みが一つになります。MRI 4.1 は書き込みごとにインスタンス変数の位置を覚えるための枠を割り当てます。

[割り当ての検査](../tool/flow_check/SiteCaches.lean)では、読み取り、書き込み、`defined?` の各命令から元の枠番号と枠の総数を復元します。[`changed_counts`](../tool/flow_check/JumpGraph.lean) は、枠数の違う命令列が検査を通るなら、両側で総数を復元できることを示します。変数名、読み書きの種類、呼び出し順、例外処理表、捕捉したローカル変数の再代入情報は引き続き検査します。キャッシュ自体を観測しないことは VM モデルの前提です。

`case flag; when wanted?; @choice = fetch(1); else; @choice = fetch(2); end` では、MRI が `else` の処理を先に並べます。書き込みの枠番号は命令列を先頭から読むと `1, 0` で、合流後に一度だけ書く形では `0` です。各命令が専用の枠を持ち、連番の開始位置だけが異なる場合は、開始位置を命令列ごとに保存して各命令を比較します。保存した情報を使って両側の元の番号をすべて復元できることも検査します。

[計測用の MRI](../tool/flow_check/mri/forward_jumps.rb) で、8 形式、7 入力、変更前後、注入なしと 1〜2 回目の割り込み、特殊化の有無の計 **672 回**を照合しました。`self` を凍結した例では、`fetch(2)` を呼んでから代入で `FrozenError` になり、両側とも `@choice` の値は `0` のままでした。`if` の真の側や `case` の `else` 側で追加されたジャンプに割り込むと、修正後だけ代入に達しませんでした。

## Lean 4 で確認する範囲

- [対応表の生成と再検査](../tool/flow_check/JumpGraph.lean)は、両側のすべての命令、通常の入口、オプション引数の入口、例外処理表を対象にします。条件の両方の行き先をたどり、別々の命令が一つの共通の末尾に対応することを許します。Cop 名は使いません。
- [各行の検査](../tool/flow_check/JumpRows.lean)と[両側の照合](../tool/flow_check/BranchRows.lean)では、片側だけを進める場所がイベントを伴わない `jump` であり、行き先が現在の PC より大きく、命令列の範囲内であることを確認します。戻りやジャンプの途中で例外が起きた場合に参照するハンドラも比較します。
- [履歴の射影](../tool/flow_check/JumpHistory.lean)は通常の実行で発生した記録から、指定した PC の確認だけを除きます。実行自体には毎回の割り込み処理が残ります。前提に反して割り込みが届けば状態は変わり、履歴から記録を除いても例外は消えません。
- [実行の対応](../tool/flow_check/JumpSimulation.lean)は、両側で実行が進むことを証明します。前方にだけ進める追加ジャンプは命令列の長さで回数が制限されるため、片側だけが走り続けることはできません。結果、例外、停止しない実行、スタック、ローカル変数、外部状態、残る割り込み確認やハンドラの履歴が対象です。
- [ファイル全体の判定](../tool/flow_check/JumpDecision.lean)では、ほかの命令列の証明も同じ実行に組み込めます。修正をまとめたコミットも、元のファイルと最終版を直接比較します。

`Site.Exec.Jumps.binary` が必要とする割り込みの前提は、修正後に実際に通る追加ジャンプに限ります。[入口ごとの一覧](../tool/flow_check/JumpEntry.lean)では、実行経路に依存しない十分条件として、対象の命令列の割り込み処理がすべての状態で無作用と仮定します。`quiet_at_entry` はその対象と理由になった PC を、変更のない親から実行されるハンドラも含めて列挙します。`on_each_visit` には個々の追加ジャンプの位置と行き先があります。

両側を進める検査では [`Site.Exec.Elision.through`](../tool/flow_check/BranchSimulation.lean) が、左右の残り命令長の和を使って、片側しか進まない区間が必ず終わることを示します。[`forwardOnly`](../tool/flow_check/BranchPlans.lean) は、前方ジャンプだけの検査では条件分岐の確認を隠せないことを示します。`Site.Exec.Elision.file` の `quiet_at_entry` と `on_each_visit` には、どちら側のどの PC で割り込みを制限するかが残ります。

証明は Lean 上の実行モデルに対するものです。MRI の C 実装との一般的な一致、呼び出された Ruby コードがソース位置や PC を観測する場合、割り込みの前提が実際のプロジェクトで成立するかは保証しません。

### 同じメソッド内で別の修正と組み合わせる場合

```ruby
# 修正前
def check(flag, n)
  if flag
    first
    n > 0
  else
    second
    n > 0
  end
end

# 修正後
def check(flag, n)
  if flag
    first
  else
    second
  end
  n.positive?
end
```

`--assume=unobserved-forward-jumps,numeric-predicates,number:n` の例です。二つあった比較はどちらも同じ `n.positive?` に対応します。`first` と `second` は通った側で一度だけ実行し、例外で中断した場合は比較に進みません。`first` の後だけに増えるジャンプには割り込みの前提を使います。比較を置き換える前提は二つの経路で別々に検査します。片方だけを `n < 0` に変えると保留します。

[修正を組み合わせたテスト](../test/lean_laws_check.rb)では、条件式、片方の分岐、両方の分岐、共通の末尾に別の変更を含む 16 組を検査します。`really && really.good` が条件式のときに `really&.good` に移す例は、`pure:really` に加えて `truthy:really` を使います。`non-false:really` だと `nil` を返せるため、条件分岐の割り込み確認が一致しない可能性があります。追加された無条件ジャンプの宣言は、この差まで許しません。

### 代入と呼び出しがある場所でジャンプが動く場合

`if choose?; @choice = 1; else; @choice = 2; end` の後ろに処理が続くと、真の側では代入後に `jump` が出る場合があります。`@choice = if choose?; 1; else; 2; end` では代入の直前に出ます。どちらにも割り込み確認が一つありますが、同じ時点にあるとは限りません。元の側でその確認に割り込みを入れると `@choice` は `1`、修正後の側で入れると `nil` のままでした。

[計測用の MRI](../tool/flow_check/mri/shared_tail.rb) では、この代入の前に[共通の末尾を取り出す変更](branch-polls.ja.md#同じ末尾をまとめる場合)も入れました。`finish` の後のジャンプ一つと、代入後のジャンプ一つが消え、代入前に一つ増えます。`--assume=unobserved-branch-polls,unobserved-forward-jumps` が両方必要です。条件の評価や `prepare` と `finish` 自体は副作用があっても例外を起こしても構いません。`rescue`、`retry`、`ensure` も含め、3 形式、10 入力、変更前後、省略可能な引数の有無、特殊化の有無、注入なしと 1〜6 回目の割り込みで **1,680 回**を照合しました。

[CLI のテスト](../test/lean_body_check.rb)では、同じ入力に `Style/ConditionalAssignment` と `Style/IdenticalConditionalBranches` を適用しています。`--commit=cop` の 2 コミットを一つずつ、また最初から最後までまとめて検証し、`--commit=all` の 1 コミットと最終結果が同じことも確認しています。

## RuboCop 1.93.0 での計測

2026 年 12 月 27 日に MRI 4.1.0preview2（`30054fe83a`、Prism）、Lean 4.24.0 で測定しました。公式 spec の入力に対し `NewCops: enable` で一つずつ Cop を適用し、重複を除いた修正前後の組を数えました。

| Cop | モード | 修正案 | `--lean --sources=iseq,flow,guards` | 前提を追加 | 新たに通った組の追加ジャンプ数 |
| --- | --- | ---: | ---: | ---: | ---: |
| `Style/ConditionalAssignment` | `-a`、`-A` 各々 | 320 | 0 | 24 | 24 |
| `Style/IdenticalConditionalBranches` | `-A` | 29 | 2 | 11 | 13 |

二つの Cop で追加の 33 組をすべて再生成し、入口ごとの条件を取得しました。`-a` の 24 組は `-A` にも含みます。キャッシュ番号の復元を含める前は `Style/ConditionalAssignment` のうち 18 組が通りました。追加の 6 組は `if` が 4 組、`case` が 2 組です。前提を付けても、代入先の評価順序やローカル変数の再代入情報などが変わる例は残ります。

キャッシュ番号の復元を加える前に、同じ入力全体で[調査用の宣言](../tool/cop_audit/spec-assumptions.txt)に下記の 8 宣言を足した 71 宣言と併用した場合も測定しました。`-a` は 6,885 組中 3,732 → 3,750 組、`-A` は 10,231 組中 4,246 → 4,273 組です。宣言の妥当性はプロジェクトごとに異なります。

`closed-captures` を加えた別の試行では、`Style/ConditionalAssignment` は両モードで 320 組中 24 組から 43 組に増えました。新たに通った 19 組で共通の代入が 1 箇所にまとまりました。元の代入は 2 箇所が 11 組、3 箇所が 6 組、4 箇所が 2 組です。全組で使った宣言だけを残して候補の選択を再現しました。`frame_conditions` に変数名、スロット、前後のフラグと代入箇所の数が出ます。

## 再現方法

[公式 spec の抽出](../tool/cop_audit/README.md#公式-spec-の抽出)で得た `$out` を使います。抽出したコードは実行しません。

```sh
root=$PWD
out=$(cd "$out" && pwd)
tools="$root/tool/cop_audit"
(cd tool/flow_check && lake build flow-check)
ruby tool/flow_check/mri/local_states.rb
mkdir -p "$out/jumps"
(
  cd "$out/jumps" || exit 1
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n' > .rubocop.yml
  rows=("$out"/{parser,index-parser}_{prism,whitequark}.jsonl)
  law=unobserved-forward-jumps
  for cop in ConditionalAssignment IdenticalConditionalBranches; do
    jq -c --arg c "Style/$cop" 'select(.cop == $c)' "${rows[@]}" > "$cop.jsonl"
    BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
      "$law" example.rb "$cop.jsonl" > "$cop.json"
    jq '.summary, [.changes[].bodies[].on_each_visit[]] | if type == "array" then length else . end' "$cop.json"
  done
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
    "$law,closed-captures" example.rb ConditionalAssignment.jsonl > closed.json
  jq '.summary, [.changes[].bodies[].frame_conditions[].locals[].stores] | if type == "array" then group_by(.) | map([.[0],length]) else . end' closed.json
  base="$(paste -sd, "$tools/spec-assumptions.txt"),pure:baz,non-false:baz,non-nil:one/0/block"
  base="$base,pure:[]/1,truthy:[]/1,array-index,pure:arr,literal-interpolation"
  for flags in "$base" "$base,$law"; do
    BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tools/entry_report.rb" \
      "$flags" example.rb "${rows[@]}" | jq .summary
  done
)
```
