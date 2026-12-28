# 工程 0〜5 の自己点検

[次の計画](plan.ja.md#次の工程) · [検証記録](evidence-progress.ja.md) · [開発サイクル](development-cycle.ja.md)

**修正を通した根拠と、保留を解くための条件を追跡できるようになった。公式 spec では、同じ前提で新たに通った修正は 0 組だった。** [当初の計画](https://github.com/hanachin/queneau/blob/91a4cbc70c8b4910ef2dfc28c1068b3f082e63a0/doc/plan.ja.md)から [9a6fa56](https://github.com/hanachin/queneau/commit/9a6fa563511b99b897ef5f07d87d963e3273a011) までの 12 コミットを点検した。工程 0〜5 の完了条件は代表例で確認できた。工程 3 の当初の拡張範囲は一部残っている。

## 何ができ、何が残ったか

| 工程 | 確認できたこと | 限界と残作業 |
| --- | --- | --- |
| [0. 反例](evidence-progress.ja.md#工程-0-既知の差を再検査する) | `rubocop -a` による観測差を 62 例で再現。既定で 11 例、Lean で 5 例が通った。 | Lean で通った例にもソースの再解析、RDoc、行トレース、カバレッジ、エラー位置の差がある。観測の範囲は選んだ設定に依存する。 |
| [1. 条件の抽出](evidence-progress.ja.md#どれだけの保留に条件が付いたか) | 両版の命令位置を照合し、延べ 15 組で外部に尋ねる十分条件を取り出せた。 | 共通の一本道の先頭 32 命令以内、変更した ISeq ごとに通常の送信一つまで。工程 5 で読み直しの仮説を示せた別の 8 組も保留中。 |
| [2. 内部の根拠](evidence-progress.ja.md#工程-2-命令から値の性質を導く) | 代入や分岐から非 nil 性を導き、`false` も扱える。未知の呼び出し後の読み直しを区別した。 | 代入元と代入先の関係を使い切れていない。割り込みから再開した後のスタックの保存を仮定した採用は別に数える。 |
| [3. 型情報](evidence-progress.ja.md#工程-3-呼び出しごとに外部の根拠を検査する) | 引数のない呼び出しで RBS、Spinel、TypeProf を試し、明示した信頼を対象の呼び出しに限定した。 | 仮引数、位置引数、キーワード、ブロック、オーバーロードの一般的な解決は未完。実行時の呼び先と契約の成立、Ruby 側の対応付けは証明の外に残る。 |
| [4. 呼び出しの省略](evidence-progress.ja.md#工程-4-呼び出しを省ける条件を分ける) | 正常終了、同一の参照、作用、例外、割り込みを分けて、条件を崩した例を照合した。 | 戻り値の型から 2 回目を省けるとは言えない。実行時の契約が必要な例が残る。 |
| [5. 説明と履歴](evidence-progress.ja.md#工程-5-採用と保留を説明し履歴から再検査する) | 説明の有無で判定を照合し、Git の各親子と両端で根拠を取り直した。 | [部分採用の説明](explain.ja.md#どの変更を比較したか)は採用した版と最後の一括保留まで。表示した前提で再現できても最小とは限らない。 |

`--types` で情報を得ることと、`--trust` でそれに依存することを区別する。[型を手掛かりに検査順を選んだ実験](../test/lean_types_check.rb)はテスト側で順序を選んだ。公式 spec の 15 組はいずれも断片から呼び先を特定できず、型解析器の起動も追加採用も 0 件。呼び出し元のある例で測るまで、解析器を増やす効果は判断できない。

## 同じ入力での増減

[公式 spec の測定](evidence-progress.ja.md#公式-spec-で表示と採否を照合する)の保存結果を再集計した。本体 1.93.0、rubocop-rails 2.38.0、rubocop-rspec 3.11.0。抽出元、入力番号、モード、Cop をキーに、工程 0 と 5 の判定と規則を照合した。宣言なしは `--lean --sources=iseq,flow,guards`。測定用の宣言は本体 160 個、拡張 193 個。

| モード | 比較した組 | 宣言なしの採用 | 測定用の宣言で増える組 | うち宣言一つで再現 | 工程 0 から 5 で採否が変わった組 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `-a` | 7,938 | 3,483 | 1,027 | 401 | 0 |
| `-A` | 12,287 | 3,579 | 1,790 | 469 | 0 |
| 延べ | 20,225 | 7,062 | 2,817 | 870 | 0 |

両モードに現れる同じ修正を修正前後のハッシュでまとめると、宣言一つで再現したのは 469 組。例えば `literal-interpolation` は 57 組、`unobserved-branch-polls` は 41 組。前者には[文字列変換の動作](interpolation.ja.md)、後者には[割り込み確認を観測しない前提](branch-polls.ja.md)がある。件数から前提を外せるとは判断できない。

[説明に出た宣言の再検査](../tool/cop_audit/README.md#説明に出た宣言だけで再検査する)で得た 3 系列の `explained.jsonl` から、延べ数と重複を除いた組数を求めた。

```sh
jq -s '
  map(select(.explanation.after.proof.kind == "conditional" and
             (.explanation.after.proof.assume | length) == 1))
  | [length, (unique_by(.explanation.after | [.before,.after]) | length)]
' core/explained.jsonl rails/explained.jsonl rspec/explained.jsonl
```

[標準ライブラリ](validation.md#rubocop--a-後に取り込めた--a-の修正)の既存測定は `rubocop -a` 後の対象 32 ファイル、Unsafe 347 件。既定で 118 件、[Lean の測定](lean-flow.md#採用数と速度)で 117 件。[66 宣言の実験](evidence-progress.ja.md#標準ライブラリのコミットと履歴)で採用した 274 件には、[実際に崩れる仮定](stdlib-observations.ja.md)を置いた例も含む。今回この履歴は作り直していない。

## 追加点検で見つかった 28 組

[分岐と代入の試験](evidence-progress.ja.md#分岐と代入を組み合わせた検査)は、`audit` が正常に戻るとき常に `:itself` を返していた。戻り値を初回だけ `nil` にする場合と、毎回 `nil` にする場合を追加した。各設定で従来どおり 96 入力を使い、戻り値、例外のクラス、呼び出しの記録、最後のローカル変数を比較した。

`Lint/RedundantSafeNavigation` が条件式 1,728 組で提案した変更は `-a` で 0 組、`-A` で 576 組。後者の内訳は次の通り。

| 採否 | 組数 | いずれかの設定で実行差があった組 |
| --- | ---: | ---: |
| 宣言なしで採用 | 128 | 0 |
| `preserved-stack` の追加で採用 | 72 | 0 |
| 両方で保留 | 376 | 290 |

以前の 262 組に 28 組が加わった。**保留のうち差を観測していないのは 86 組**。追加した 28 組ではすべて途中に `x = audit` または `y = audit` があった。生成例の結果から実際のプロジェクトでの採用率は推定できない。ここでの `Interrupt` はメソッドが送出する例外で、MRI の分岐への割り込み注入は別の試験になる。

例えば番号 146 を次のように縮められる。`f(true)` で呼ぶたびに新しいインスタンスを使う。

```ruby
class Example
  def audit
    @calls = (@calls || 0) + 1
    @calls == 1 ? nil : :itself
  end

  def f(x)
    if x
      x = audit
      return 42 if x&.respond_to?(audit)
    end
    0
  end
end
```

修正前は初回の `nil` で引数の評価も飛ばし、呼び出し 1 回で 0 を返す。`&.` を `.` に変えると 2 回目も実行し、`nil.respond_to?(:itself)` が真なので 42 を返す。現在の検査は保留した。対になる候補は番号 434 の `if (y = x); return 42 if x&.respond_to?(audit); end`。代入の前後で `x` と `y` が同じ値を指していることを、どの命令まで使えるかが次の問いになる。

### ブロックを実行する回数を変える

以下は工程 6 の開始前の記録。[工程 9](proof-coverage.ja.md#工程-9-ブロックの前に読んだ受け手)で先読みを検査できるようになった。

[前回の引き継ぎ例](evidence-progress.ja.md#受け手をいつ読むかで採否が分かれる例)も確かめた。`audit` は与えたブロックを 0、1、2 回実行して `:itself` を返す。上の `f` の `if x` の中身をそれぞれ次のように置き換え、初期値 `true` で調べた。両方とも `-A` だけが `&.` を除去し、Lean では `unsupported` だった。

| `if x` の中の式 | 0 回の前後 | 1 回の前後 | 2 回の前後 |
| --- | --- | --- | --- |
| `return 42 if x&.respond_to?(audit { x = nil; :itself })` | 42 → 42 | 42 → 42 | 42 → 42 |
| `name = audit { x = nil; :itself }; return 42 if x&.respond_to?(name)` | 42 → 42 | 0 → 42 | 0 → 42 |

初期値が `false` と `nil` の場合はすべて 0。前者ではブロックの実行前に受け手がスタックに載る。後者では実行後にローカル変数を読み直す。両例とも `f` の例外処理表は空で、引数の評価にブロック付きの `send` がある。この時点の [命令の読み取り](../tool/flow_check/Linear.lean)は [分岐の比較](../tool/flow_check/GuardIBF.lean)にこの命令を渡せなかった。この 3 通りの実行だけでは繰り返しの証明にはならない。

## 再現手順

[工程 0 と同じ版](evidence-progress.ja.md#工程-0-既知の差を再検査する)で反例と関連する 6 本を再実行した。反例 62 例が記録と一致。結合テストは Spinel を含め 54 件、862 アサーションで失敗・エラー・スキップは 0。[全体の検査](evidence-progress.ja.md#完了時の確認)と [CI](https://github.com/hanachin/queneau/actions/runs/52254564483) は点検対象の版の記録を参照した。

```sh
(cd tool/flow_check && lake build flow-check)
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
bundle exec ruby tool/cop_audit/counterexamples.rb --observe --check-explanations "$checker"
for suite in conditions evidence guard_paths omission explanation types; do
  QUENEAU_TEST_SPINEL=1 bundle exec ruby "test/lean_${suite}_check.rb"
done
```

以下は [9a6fa56 の生成器](https://github.com/hanachin/queneau/blob/9a6fa563511b99b897ef5f07d87d963e3273a011/tool/cop_audit/guard_matrix.rb)を使った手順。`audit` で記録する呼び出しと変数更新、例外の処理を残し、正常時の返り値だけをプロセスごとに変えた。工程 6 以降は[同じ 3 通りを一度で試せる](../tool/cop_audit/README.md#分岐と代入を組み合わせて検査する)。

```sh
set -e
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
out=$(mktemp -d)
echo "$out"
for mode in original first always; do
  bundle exec ruby - "$mode" "$checker" > "$out/$mode" <<'RUBY'
require_relative "tool/cop_audit/guard_matrix"
$VERBOSE = nil
Queneau::Bytecode.check!(parsers: [:prism], flow: true)
mode, checker = ARGV
CopAudit::GuardMatrix::Probe.prepend(Module.new do
  define_method(:audit) do
    result = super()
    result unless mode == "always" || (mode == "first" && @calls.size == 1)
  end
end)
CopAudit::GuardMatrix.run(checker) do |r|
  next unless r[:use] == :condition && r[:all]
  puts JSON.generate(r.slice(:index, :matched_by, :with_preserved_stack, :differences, :first))
end
RUBY
done
jq -s '
  group_by(.index)
  | if length == 576 and all(.[];
      length == 3 and (map([.matched_by, .with_preserved_stack]) | unique | length) == 1)
    then . else error("inconsistent inputs") end
  | map(if .[0].matched_by then "plain"
        elif .[0].with_preserved_stack then "stack"
        elif .[0].differences > 0 then "old"
        elif any(.[]; .differences > 0) then "new"
        else "open" end)
  | group_by(.) | map([.[0], length])
' "$out/original" "$out/first" "$out/always"
jq 'select(.index == 146 or .index == 434)' "$out/first"
```

`plain` は宣言なしの採用、`stack` は追加採用、`old` は元の試験で差が出た保留、`new` は追加試験で初めて差が出た保留、`open` は差を観測していない保留を示す。
