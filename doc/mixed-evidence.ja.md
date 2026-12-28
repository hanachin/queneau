# 一つのファイルで複数の修正をまとめて検査する

[工程 11](plan.ja.md#11-履歴と配布物で確かめる) · [再現手順](../tool/cop_audit/README.md#一つのファイルにある複数の修正) · [説明の読み方](explain.ja.md#同じファイルで複数の根拠を使う場合)

**一つの Cop が四つのメソッドを直すとき、二つは命令から証明できて、残りの二つにだけ型の根拠があればよい。** 例えば [`mixed`](../tool/cop_audit/mixed_evidence.rb) では、`Lint/RedundantSafeNavigation` が次のすべての `&.` を `.` に変える。根拠が一つ足りなければ、4 か所をまとめた案は通らない。通常の修正では、Queneau はその後で個々の変更を試す。

| ISeq 番号 | 変更する式の一部 | この対に使った根拠 |
| ---: | --- | --- |
| 9 | `lookup(id) { :missing }&.respond_to?(:name)` | `Session#lookup/1/block` が正常に戻れば非 nil という RBS の宣言 |
| 11 | `find(key: id)&.respond_to?(:name)` | `Directory#find/0/kw/key` が正常に戻れば非 nil という TypeProf の推論 |
| 12 | `id && id&.respond_to?(:name)` | 左辺で真だった値を右辺の受け手にする |
| 14 | `if (who = lookup(id) { :missing })` の中の `who&.respond_to?(:name)` | ブロック付きの呼び出しから戻って値を検査し、真なら同じ値を読む |

`--explain` の `proof.conditions` に 9 と 11、`proof.internal` に 12 と 14 が入る。ISeq 番号はこのファイルの両版で対応するレコードの位置で、0 始まり。`Guarded#lookup` の結果は `nil` でもよい。14 で呼び出しに進むのは、それが真だった場合に限られる。

## 全箇所をまとめて比較したときに外せた前提

2026 年 12 月 28 日、MRI 4.1.0preview2、RuboCop 1.93.0、Lean 4.24.0、RBS 4.2.0、TypeProf 0.33.2 で、呼び出し元と署名を用意した 7 組を調べた。`-a` で変化したものは 0 組、`-A` は 7 組、計 19 か所。各組は元のファイル全体と実際の修正後のファイル全体。同じ修正箇所が複数の組に登場する。比較方法は `--lean --sources=iseq,flow,guards`。公式 spec や標準ライブラリの採用件数には足していない。

| 許可 | [工程 10c](https://github.com/hanachin/queneau/commit/2cb76978f42b2267f9f569be378535de666c314c) で採用 | 工程 11 で採用 | 採用増 | 採用減 | 両版で採用し前提が減った組 | 保留 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `none` 型連携なし | 0 | 1 | 1 | 0 | 0 | 6 |
| `pair` 上の 9、11 に対応する許可 | 1 | 5 | 4 | 0 | 0 | 2 |
| `extra` さらに `Guarded#lookup/1/block` を RBS で許可 | 2 | 5 | 3 | 0 | 1 | 2 |

- `external` は 9 と 11 に当たる二つの変更だけ。`pair` で既に通っていた。
- `local` は 9 と 12、`guarded` は 9 と 14、`mixed` は四つすべて。いずれも `pair` で新たに通った。
- `internal` は引数の検査とブロックから戻った直後の検査 2 件。命令だけで 3 か所の変更を証明できた。型の許可を指定した場合も、解析器を起動しなかった。
- `missing_test` では `id &&` を外し、`nullable` では別ファイルに `Directory.new.label(nil)` を追加した。前者は命令から必要な条件を導けず、後者は TypeProf の回答から非 nil が分からない。両版のどの設定でも保留した。

`guarded` は両方のクラスに署名を用意した。[同じ親子の再検査](../test/lean_mixed_check.rb)で `Guarded#lookup` の許可を外すと、工程 10c は `no applicable grant` で保留。工程 11 は `Session#lookup` の許可だけで通った。`--sources=iseq,flow` に限定すると工程 11 でも二つの許可が要る。`--trust` の指定が残っていても `guards` で導ける条件には使わない。別の外部情報源への置き換えは 0 組。

### 再現性と費用

[測定手順](../tool/cop_audit/README.md#一つのファイルにある複数の修正)で `id`、`modes`、`inputs` を連結した値の SHA-256 は全設定で `97bea0451032baf3a9d74c9f020b173022cf6fdb76962b0758ac300730c78b3c`。工程 10c ではその版の Lean の `Main.lean` を `lean --run` で実行した。時間は工程 11 のビルド済み検査器だけで測った。

| 設定 | 7 組の実時間の中央値 | 観測した最大 RSS | 型解析のためのプロセス起動数 | 採用した `&.` の数 |
| --- | ---: | ---: | ---: | ---: |
| `none` | 1.07 秒 | 130,948 KiB | 0 | 3 |
| `pair` | 30.95 秒 | 188,992 KiB | 16 | 13 |
| `extra` | 24.75 秒 | 188,144 KiB | 16 | 13 |

他の検査も並行して 3 回ずつ測り、入力、採否、必要な許可と回答は毎回一致した。最大 RSS は Ruby と実行中の直接の子プロセスの常駐メモリを合計した標本の最大値。共有ページの重複や短いピークの見落としがあり得る。`pair` と `extra` は解析を始めた回数も使った許可も同じ。この試験だけから許可を増やしたときの速度差は判断できない。

## 個別に修正した結果とコミットできた件数

**通常の書き換えで選んだ行は、工程 10c と 11 で同じだった。** 違いは、選んだ修正を重ねた最終版と元のファイルを直接比べたときに出た。工程 10c では途中の一歩ずつは通っても、まとめると検証が通らず、コミットできない場合があった。

[同じ 7 ファイル、延べ 19 か所](../tool/cop_audit/mixed_history.rb)で `--stdin` の出力を調べ、ファイルごとに `--commit=cop` と `--commit=all` を初版から別々に実行した。対象は 1 Cop。両方式で作成の成否と再検査の根拠が一致し、成功したファイルの内容は標準出力と同じだった。下の件数は 2 方式の片方だけを数えた。

| 許可 | `--stdin` で選んだ箇所 | 全部／一部／変更なしのファイル数 | コミットと再検査に成功したファイル数 10c → 11 | 同じく修正箇所数 10c → 11 |
| --- | ---: | ---: | ---: | ---: |
| `none` | 9 | 1／4／2 | 2 → 5 | 2 → 9 |
| `pair` | 17 | 5／2／0 | 2 → 7 | 3 → 17 |
| `extra` | 17 | 5／2／0 | 3 → 7 | 5 → 17 |

`pair` と `extra` で全箇所は通らなかった `missing_test` と `nullable` も、それぞれ 2 か所中 1 か所、4 か所中 3 か所を直せた。工程 10c は `pair` で `external` と `missing_test`、`extra` では加えて `guarded` をコミットできた。工程 11 では部分採用した変更も合わせて、選んだ 17 か所すべてを検証できた。

`mixed` だけを見ると、許可を両方外したときは命令から導けた 2 か所だけを直す。片方を許可すると 3 か所、両方で 4 か所になる。すでに 4 か所を変更した履歴を `--verify=all` で検査する場合は、片方の許可を外せば失敗する。

初期ツリーと行番号を 1 組ずつ照合した。工程 11 の 7 ファイルを 1 回ずつ実行した時間は `none` が 23.2 秒、`pair` が 118.6 秒、`extra` が 98.1 秒。標準入力、両コミット方式とそれぞれの履歴検査を含む。

## 同じ名前の呼び出しを区別できるか

[`c0bff9e`](https://github.com/hanachin/queneau/commit/c0bff9ed86b75d74793903a1707cc8ed41a7f16f) の検査器で、`Session` と `Twin` に同じ `lookup(id) { :missing }` を置き、`Directory` の呼び出しも `lookup(key: id)` にそろえた。`Local` と `Guarded` を含め、`-A` で 5 か所の修正があった。`-a` は 0 か所。

[総当たりの手順](../tool/cop_audit/README.md#同名メソッドの署名と許可を入れ替える)で、この 5 か所のうち一つ以上を直す 31 通りの版を作った。3 クラスの RBS の戻り値を `User` と `User?` の 8 通り、対応する許可の有無を 8 通りに変えた。どの試行にも、ブロックやキーワードが異なる呼び出しへの許可と、内部で証明できる `Guarded` への許可を混ぜた。実際の `-A` の提案は 1 ファイル。次の数字は同じ入力から作った検査の回数である。

| 結果 | 回数 | 確認したこと |
| --- | ---: | --- |
| 命令から採用 | 192 | `Local` と `Guarded` の片方または両方だけを修正した 3 通りが、署名と許可に依存せず通った。 |
| 外部の前提を使って採用 | 244 | 変更したクラスの署名と許可がすべてそろった。使ったクラス名、呼び出し形式、許可、内部と外部の ISeq 番号が期待と一致した。 |
| 保留 | 1,548 | 一つでも必要な戻り値の条件か許可が欠けた。別クラスや別の引数の許可があっても通らなかった。 |

全 1,984 通りで想定と採否が一致した。実時間は 64.8 秒。例えば `Session` の許可しかない場合は、同じブロックを渡す `Twin` の修正を加えた時点で保留する。各署名の約束がすべての実行で正しいかはこの検査からは分からない。

## 証明が届く範囲

1. [`ClosedGuards`](../tool/flow_check/ClosedGuards.lean) は両版のリテラル表とレコード数を照合する。変更したメソッドごとに制御フロー、分岐で得た事実、または一つのブロック付き送信を含む経路を検査する。ブロック付きの場合、送信命令が指す子 ISeq を両版の IBF で照合する。`Local.sound` と `binary_effects` は、検査した実行モデルで作用が一致することを示す。
2. [`Scoped.prepare`](../tool/flow_check/ScopeProof.lean) は `guards` を選んだ場合に同じ局所的な証明を使う。未解決の変更ごとに、検査できる呼び出し位置と必要な条件を求める。変更の一部だけを覆う問い合わせは作らない。
3. [`External.certified`](../tool/flow_check/Evidence.lean) は採用した回答の適用先と、条件付きで成り立つ各レコードの一致を結ぶ。`partition` は、変わったレコードが内部証明の一覧にあることと、そこに外部回答がないことが同値だと示す。`internal_record` と `external_record` はどちらも実際の変更を指し、外部回答を別の変更に流用できないことを示す。

対象はモデルが扱う操作、十分な実行ステップ、対応する初期状態と実行時の応答の下での一致。外部の許可を使った箇所は、[対象の解決と出力の変換](type-evidence.ja.md#証明器との境界)、実際の引数で正常復帰時の契約が成り立つことに依存する。[誤った署名を信頼すると実行差を見逃す例](argument-evidence.ja.md#10c-ブロック)がある。複数メソッドをまとめてもこの依存は残る。

## 戻り値は同じでも呼び出しが増える例

`mixed` に含まれる四つの `label` に、それぞれ `nil` を渡して MRI で実行した。戻り値はすべて修正前後とも `0`。ところが `Session` と `Directory` では、修正後だけ `nil.respond_to?(:name)` が 1 回呼ばれた。`Local` と `Guarded` ではどちらの版も 0 回だった。

前の二つでは `lookup` と `find` が `nil` を返し、許可に使った非 nil の前提が崩れている。`Session` では署名が想定した引数の範囲を外れ、`Directory` では推論時の呼び出し元にない入力を渡した。実際にこの呼び出し元を解析に含めたのが、上の `nullable` である。

以下は固定した例の再現専用。`TracePoint` で数えたのは `nil` への `respond_to?` の呼び出し。これはソースの位置を比較する検査とは独立している。

```sh
bundle exec ruby -r./tool/cop_audit/mixed_evidence - <<'RUBY'
source = CopAudit::MixedFiles::FULL
[source, source.gsub('&.', '.')].each do |text|
  scope = Module.new
  scope.module_eval(text, 'session.rb')
  %i[Session Directory Local Guarded].each do |name|
    receiver = scope.const_get(name).new
    calls = 0
    trace = TracePoint.new(:c_call) do |event|
      calls += 1 if event.path == 'session.rb' && event.self.nil? && event.method_id == :respond_to?
    end
    result = trace.enable { receiver.label(nil) }
    p [name, result, calls]
  end
end
RUBY
```

## 親子と両端の違い

[履歴の結合テスト](../test/lean_mixed_check.rb)では `mixed` に `Style/StringLiterals` も適用した。`--commit=cop` の 2 コミットと `--commit=all` の 1 コミットで最終ツリーが一致した。作業ツリーの署名を `User?` にし、呼び出し元に `nil` を加えたまま、履歴の親子と両端を再検査した。各親子の説明は元の修正順を逆にしたものと一致し、両端は 1 コミットの説明と一致した。反対に、履歴の型の根拠だけが足りなければ、作業ツリーで直してもコミットメッセージに許可を書いても保留した。

別のファイルに `Session` と `{ id: 1 }.has_key?(:id)` を置いた。`Session#lookup` に RBS の許可、`has_key?` に `--assume=hash-key-alias` を指定した。`--commit=cop` の各親子は `prism_scoped`、`prism_hash_key_alias`、`prism_iseq` で通り、`--verify=cop` でも再現した。両端には型の許可とメソッドの別名の宣言を同時に使う証明が必要で、今の検査器では合成できない。`--verify=all` は保留し、`--commit=all --branch combined` はブランチを作らず、元のファイルと HEAD を保った。

### 標準ライブラリの履歴で差が出たか

[標準ライブラリの 2 本の履歴](proof-coverage.ja.md#標準ライブラリで収束まで繰り返した結果)で、初版を含む任意の 2 版を選び、古い方から新しい方へ [`--verify=all` で再検査した](../tool/cop_audit/README.md#履歴の途中から途中までを検査する)。どちらも `--lean --sources=iseq,flow,guards`。各ファイルの両端を Git から読み出して直接比較した場合と、区間ごとの `matched_by` がすべて一致した。

| 追加の宣言 | コミット数 | 検証が通った区間 | 区間ごとの変更ファイル延べ数 | 同じファイルの同じ 2 版を 1 組とした比較数 |
| --- | ---: | ---: | ---: | ---: |
| なし | 4 | 10／10 | 96 | 46 |
| 測定用の 66 宣言 | 20 | 210／210 | 2,399 | 259 |

4 コミットの検査は 11.0 秒。20 コミットでは区間を 3 群に分けて並行し、最も長い群で 201.7 秒。各検査は `-j1` で実行した。この標本では `--trust` を使っていない。上のように型の許可と別名の宣言を両端で同時に要する履歴が、実際にどの程度あるかは未確認である。
