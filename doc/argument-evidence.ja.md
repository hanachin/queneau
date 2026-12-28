# 外部の戻り値の前提をどの呼び出しに使えるか

[工程 10](plan.ja.md#10-引数のある呼び出しに根拠を限定する) · [出典と許可](type-evidence.ja.md) · [測定手順](../tool/cop_audit/README.md#引数のある呼び出し)

`lookup` が正常に戻るときに `nil` を返さないと分かれば、`lookup(id)&.respond_to?(:name)` の `&.` を外せる。`lookup` に何を渡したかによって戻り値が変わるときは、同名の別の呼び出しで分かったことを流用できない。

```ruby
class User
  def name = "Ada"
end

class Session
  def lookup(id) = id

  def label(id)
    return 42 if lookup(id)&.respond_to?(:name)
    0
  end
end

Session.new.label(User.new)
```

```rbs
class Session
  def lookup: (User) -> User
end
```

```sh
queneau --lean --types=rbs --preview --explain
queneau --lean --trust=rbs:Session#lookup/1:non-nil --preview --explain
```

`--types` だけなら回答があっても保留する。2 行目は、同じクラスの `self` に対する位置引数 1 個の呼び出しで、該当する実装が選ばれ、**実際の引数で正常に戻った結果が非 `nil`** だと仮定する。`Session#lookup` は引数なしの許可で、`Session#lookup/2` は位置引数 2 個の許可になる。どちらでもこの修正は通らない。

**入力の型は証明していない。** 署名にある `User` を渡したことも、このファイル以外から `nil` が来ないことも結論には含まれない。呼び先を動的に差し替えられる場合や、宣言と実装が食い違う場合には、許可した前提が偽になり得る。宣言、推論、Ruby による出力の解釈は [Lean の証明の外](type-evidence.ja.md#証明器との境界)にある。

## 10a. 位置引数

基準は [`684711a`](https://github.com/hanachin/queneau/commit/684711a7671dfe56e91258f7dc1e11fce118df93)。変えるのは `--lean` で外部の回答を使う範囲。`--sources`、観測、`--assume` の意味、引数なしの許可範囲は同じにする。既存の比較だけで通った場合には型解析を呼ばない。

### 検査の順序

1. [Lean](../tool/flow_check/ScopeProof.lean) が両版の IBF から残る送信の位置、必要な戻り値の性質、呼び出し元と送信のノード ID を得る。`lookup(id, fallback)` なら最初の `putself` と 2 個の `getlocal_WC_0` を通ってこの送信に着くことを調べる。
2. [`Forward`](../tool/flow_check/FormalArguments.lean) が `defineclass` と `definemethod` から呼び出し元と同じクラスの実装候補を探す。仮引数の数、名前、ローカル変数表、両版での定義の一致を検査する。呼び出し元の必須引数を先頭からすべて順に読み、途中に代入や別の呼び出しがない形を扱う。ローカル変数が仮引数 2 個だけなら読む位置は `[1, 0]`。両メソッドの仮引数名が同じである必要はない。
3. Ruby が [Prism のノードと照合](../lib/queneau/types/arguments.rb)し、[両版のプロジェクト](../lib/queneau/types/project.rb)、呼び出し先、利用者の許可を先に固定する。RBS の候補は個数の範囲に当てはまるものをすべて残す。型名から実引数の型を推測して候補を減らさない。キャッシュに入れるのは宣言や推論結果で、呼び出しへの適用と許可は毎回判定する。
4. [`External.actuals`](../tool/flow_check/Evidence.lean) は、回答が受理された場合に、両版から得た定義、許可、位置、引数の対応がそろうことを示す。`Forward.actual` はモデルの各到達状態でスタックが、入口のローカル変数から読んだ値を逆順に積んだ列、`self`、入口のスタックの順になっていることを示す。基にした `Contracts.Reached` は単一の行き先を持つ命令を追う。一般の分岐や例外からの再開をこの証明で扱うことはできない。

[直接の応答試験](../test/lean_evidence_check.rb)で、宛先と許可を一緒に別のクラスへ変える、ローカル変数の位置、仮引数、片側の定義 ID を書き換える、別の回の応答を使う場合に拒否を確認した。[CLI の試験](../test/lean_arguments_check.rb)では、許可なし、別のメソッド、引数の順序変更、再代入、省略可能な引数、`nil` を返し得るオーバーロード、履歴の片側だけの署名変更を保留した。`false` は非 `nil` を満たし、`truthy` は満たさない。

### 計測用 MRI で値を照合する

[固定した 5 種類](../tool/flow_check/mri/argument_fixtures.rb)に `nil`、`false`、`true`、`17` を渡した。2 個目の引数には `73` を使った。[実行したバイナリを Lean に渡し](../tool/flow_check/mri/argument_frames.rb)、20 組の呼び出し元の入口、送信時のスタック、呼び先の入口の値を調べた。1 個と 2 個の順渡しの計 8 組で、検査した位置と実際の値が一致した。順序変更、再代入、省略値ありの計 12 組には引数の証拠が付かなかった。

この観測では `:name` の代わりに `:itself` を使った。`def lookup(key) = key` に `nil` を渡すと、`return 42 if lookup(input)&.respond_to?(:itself)` を通り過ぎて `0` を返す。`&.` を `.` に変えると `nil.respond_to?(:itself)` は真で、`42` を返す。`false` の場合は両版で `42` になる。引数が正しく渡ることだけで戻り値の前提を真と扱うとこの差を見逃す。

```sh
ruby tool/flow_check/mri/argument_frames.rb "$probe/miniruby"
bundle exec ruby test/lean_evidence_check.rb
bundle exec ruby test/lean_arguments_check.rb
```

最初のコマンドは[計測用 MRI](../tool/flow_check/mri/build.sh)を使う。最後のコマンドは RBS と TypeProf を使い、`QUENEAU_TEST_SPINEL=1` で Spinel も調べる。

### 11 組の内訳

[固定例](../tool/cop_audit/argument_evidence.rb)は [RuboCop 1.93.0 で両モードを再生](../tool/cop_audit/README.md#引数のある呼び出し)して作った。`Lint/SafeNavigationWithEmpty` の 1 組は `-a` と `-A` の両方、`Lint/RedundantSafeNavigation` の 10 組は `-A` のみ。基準版で引数なしの `lookup` に許可を出しても、どの出典でも外部の根拠による採用は 0 組だった。入力とモードの一覧の SHA-256 は `b74e0aecc11e56586315fabed5d918163a27798223ca339d525b4c32897b0b74`。

| 修正案 | RBS | Spinel | TypeProf |
| --- | --- | --- | --- |
| `single`、`double`、`empty` | 採用 | 採用 | 採用 |
| `falsy` | 採用 | 保留 | 採用 |
| `overloaded` | 保留 | 採用 | 採用 |
| `swapped`、`reassigned`、`optional` | 保留 | 保留 | 保留 |
| `absent`、`nullable` | 保留 | 保留 | 保留 |
| `internal` | 内部で採用 | 内部で採用 | 内部で採用 |

`falsy` の Spinel 出力では、呼び出しの `nullable` と定義の `return_nullable` が欠けた。`overloaded` の RBS は `(User) -> User | (User) -> User?`。同じ渡し方が両方に当てはまり、片方は `nil` を含む。推論ツールは手書きの署名を読まないため、推論だけを許可した場合は別の結果になった。`internal` は外部連携を無効にしても `prism_guards` で通った。追加採用の和集合は 5 組、3 出典に共通するのは 3 組。出典を同時に指定した場合は[相互に矛盾する回答を使わない](type-evidence.ja.md#どこで保留するか)。

Ruby 4.1.0preview2 (`30054fe83a`)、Lean 4.24.0、[固定した各ツール](type-evidence.ja.md#どの情報を使うか)を使用。以下は同一の入力で出典ごとに 3 回、新規プロセスで測った。検査器のビルドは含まない。時間は 11 組を処理した中央値、RSS は 3 回の最大観測値。各回で採否、理由、対応する根拠が一致した。

| 出典 | `-a` | `-A` | 外部の前提で追加 | 型解析用プロセス | 時間 | 最大 RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| なし | 0 / 1 | 1 / 11 | 0 | 0 | 1.10 秒 | 131524 KiB |
| RBS | 1 / 1 | 5 / 11 | 4 | 6 | 2.70 秒 | 154024 KiB |
| Spinel | 1 / 1 | 5 / 11 | 4 | 13 | 1.04 秒 | 169024 KiB |
| TypeProf | 1 / 1 | 6 / 11 | 5 | 28 | 29.27 秒 | 191140 KiB |

型解析を無効にした場合でも 0.56〜1.14 秒のばらつきがあった。短い測定の差から高速化は判断できない。この 11 組では、TypeProf が 1 組多く通し、解析器と署名の読み出しを合計 28 回起動した。小さな検査を繰り返す費用と、解析対象そのものの大きさは別に評価する。
