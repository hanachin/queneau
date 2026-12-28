# 一つのファイルで複数の修正をまとめて検査する

[工程 11](plan.ja.md#11-履歴と配布物で確かめる) · [再現手順](../tool/cop_audit/README.md#一つのファイルにある複数の修正) · [説明の読み方](explain.ja.md#同じファイルで複数の根拠を使う場合)

**一つの Cop が四つのメソッドを直すとき、二つは命令から証明できて、残りの二つにだけ型の根拠があればよい。** 例えば [`mixed`](../tool/cop_audit/mixed_evidence.rb) では、`Lint/RedundantSafeNavigation` が次のすべての `&.` を `.` に変える。どれか一つの根拠が足りなければファイルを保留する。

| ISeq 番号 | 変更する式の一部 | この対に使った根拠 |
| ---: | --- | --- |
| 9 | `lookup(id) { :missing }&.respond_to?(:name)` | `Session#lookup/1/block` が正常に戻れば非 nil という RBS の宣言 |
| 11 | `find(key: id)&.respond_to?(:name)` | `Directory#find/0/kw/key` が正常に戻れば非 nil という TypeProf の推論 |
| 12 | `id && id&.respond_to?(:name)` | 左辺で真だった値を右辺の受け手にする |
| 14 | `if (who = lookup(id) { :missing })` の中の `who&.respond_to?(:name)` | ブロック付きの呼び出しから戻って値を検査し、真なら同じ値を読む |

`--explain` の `proof.conditions` に 9 と 11、`proof.internal` に 12 と 14 が入る。ISeq 番号はこのファイルの両版で対応するレコードの位置で、0 始まり。`Guarded#lookup` の結果は `nil` でもよい。14 で呼び出しに進むのは、それが真だった場合に限られる。

## どの前提を外せたか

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

## 証明が届く範囲

1. [`ClosedGuards`](../tool/flow_check/ClosedGuards.lean) は両版のリテラル表とレコード数を照合する。変更したメソッドごとに制御フロー、分岐で得た事実、または一つのブロック付き送信を含む経路を検査する。ブロック付きの場合、送信命令が指す子 ISeq を両版の IBF で照合する。`Local.sound` と `binary_effects` は、検査した実行モデルで作用が一致することを示す。
2. [`Scoped.prepare`](../tool/flow_check/ScopeProof.lean) は `guards` を選んだ場合に同じ局所的な証明を使う。未解決の変更ごとに、検査できる呼び出し位置と必要な条件を求める。変更の一部だけを覆う問い合わせは作らない。
3. [`External.certified`](../tool/flow_check/Evidence.lean) は採用した回答の適用先と、条件付きで成り立つ各レコードの一致を結ぶ。`partition` は、変わったレコードが内部証明の一覧にあることと、そこに外部回答がないことが同値だと示す。`internal_record` と `external_record` はどちらも実際の変更を指し、外部回答を別の変更に流用できないことを示す。

対象はモデルが扱う操作、十分な実行ステップ、対応する初期状態と実行時の応答の下での一致。外部の許可を使った箇所は、[対象の解決と出力の変換](type-evidence.ja.md#証明器との境界)、実際の引数で正常復帰時の契約が成り立つことに依存する。[誤った署名を信頼すると実行差を見逃す例](argument-evidence.ja.md#10c-ブロック)がある。複数メソッドをまとめてもこの依存は残る。

## 親子と両端の違い

[履歴の結合テスト](../test/lean_mixed_check.rb)では `mixed` に `Style/StringLiterals` も適用した。`--commit=cop` の 2 コミットと `--commit=all` の 1 コミットで最終ツリーが一致した。作業ツリーの署名を `User?` にし、呼び出し元に `nil` を加えたまま、履歴の親子と両端を再検査した。各親子の説明は元の修正順を逆にしたものと一致し、両端は 1 コミットの説明と一致した。反対に、履歴の型の根拠だけが足りなければ、作業ツリーで直してもコミットメッセージに許可を書いても保留した。

別のファイルに `Session` と `{ id: 1 }.has_key?(:id)` を置いた。`Session#lookup` に RBS の許可、`has_key?` に `--assume=hash-key-alias` を指定した。`--commit=cop` の各親子は `prism_scoped`、`prism_hash_key_alias`、`prism_iseq` で通り、`--verify=cop` でも再現した。両端には型の許可とメソッドの別名の宣言を同時に使う証明が必要で、今の検査器では合成できない。`--verify=all` は保留し、`--commit=all --branch combined` はブランチを作らず、元のファイルと HEAD を保った。
