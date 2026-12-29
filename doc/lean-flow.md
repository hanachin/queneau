# Lean 4 による命令列と制御フローの検査

[検証の設計](design.ja.md) · [制御フローの実験](control-flow.md) · [実装](../tool/flow_check/Flow.lean) · [値に基づく分岐の検査](guard-flow.ja.md) · [初期実験](guard-laws.ja.md)

**`--lean` は、修正前後の `RubyVM::InstructionSequence#to_binary` の出力を直接 Lean 4 に渡します。** `flow` では、同じ分岐を選ぶ限り、入口から任意の長さでたどれる命令と引数が一致することを確かめます。ループも扱えます。IBF の読み取り、正規化、グラフの構築、対応表の探索と検査までを Lean で行います。

`--sources=iseq,flow,guards` では、[異なるメソッドで別々の根拠を使う](composed-methods.ja.md#lean-が確かめること)こともできます。たとえば一方で数値の代入元を調べ、もう一方で `return` を省いた結果を照合します。`--verify=all` では両端のバイナリからこれらの根拠を求め直します。

2026 年 12 月 26 日、Lean 4.24.0、MRI 4.1.0preview2（`30054fe83a`、Prism 2.1.0）、RuboCop 1.93.0 で確認しました。通常の `ast,iseq` と `--sources=flow` は Ruby だけで動きます。

## CLI での検査

```sh
queneau --lean --diff
queneau --lean --commit
queneau --lean --verify main..cleanup
```

`--lean` の既定では、Prism がコンパイルした命令列の一致、制御フローの一致の順に試します。どちらで一致しても Lean が受理する必要があります。`--sources=iseq`、`--sources=flow`、両方の順序指定も使えます。`--compare=node-ids` または `--compare=trace-events` を指定すると通常どおり `iseq` だけが対象になります。構文木だけの一致、parse.y だけの一致、VCALL の無視は認めません。ローカル変数名と `__LINE__` の値を保持するのは、実際に出力が変わった例があるためです。

`--lean --sources=iseq,flow,guards` は両方で一致しなかった場合に[別の定理を使って分岐を検査](guard-flow.ja.md)します。[`--assume=string-conversion`](assumptions.ja.md#string-conversion) は `to_s` の振る舞いを仮定した追加の検査です。以下の `flow` の証明は命令単位の比較を扱います。

初回は [Lake](https://lean-lang.org/install/) で gem 同梱のソースをビルドします。実行ファイルは `$XDG_CACHE_HOME/queneau` または `~/.cache/queneau` にプラットフォームとソースの内容ごとに保存します。`--lean=/path/to/flow-check` はその実行ファイルを直接起動します。`--verify` はコミットの文面を参照せず、指定した条件で Git 内の修正前後のファイルを読み直します。

```mermaid
flowchart TD
    subgraph ruby["Ruby と MRI"]
        S["コメント・警告・ローカル変数名・__LINE__ の検査"] --> C["Prism で修正前後をコンパイル"]
        C --> B["ISeq#to_binary と source_hash"]
    end
    subgraph lean["Lean 4"]
        B --> P["両側の IBF を解析"]
        P --> W["書き出して元のバイト列との一致を検査"]
        W --> N["位置情報と参照番号を正規化"]
        N --> E["オブジェクト表と各レコードを照合"]
        E -->|本体に差があり flow が有効| G["実行経路を復元して位置の対を探索"]
        G --> R["対応表を独立に検査"]
        R --> A["全レコードが一致すれば採用"]
        E -->|完全一致| A
    end
```

### どこまで Lean が担当するか

1. [Ruby](../lib/queneau/lean/candidate.rb) はソースに対する条件を確認し、MRI の `compile_prism` を呼び出します。Ractor で並列処理した場合も、[メイン Ractor](../lib/queneau/lean/checker.rb) が 1 つの検査器を使い回します。`ibf-v1` のヘッダーには要求番号、比較条件、両側のバイト数と `source_hash` が入り、続いて 2 つのバイナリがそのまま流れます。Ruby からグラフや対応表を渡す処理はありません。
2. [IBFReader.lean](../tool/flow_check/IBFReader.lean) は `YARB`、バージョン、サイズ、ソースハッシュ、ABI、各表の位置を調べます。対象は MRI 4.1.0preview2 の 64 ビット、リトルエンディアン形式です。起動時に [命令表](../tool/flow_check/Opcodes.lean) と MRI の命令名の並びを照合します。
3. [IBF.lean](../tool/flow_check/IBF.lean) は全 ISeq の本体、引数、ローカル変数、例外処理表、呼び出し情報、外側の変数への参照、定数パスを読みます。位置やアドレスは内容の比較から外します。ノード ID の差分列と行イベントは常に読み取り、指定された場合に限り比較に残します。`__LINE__` がコンパイルされた整数値は保持します。
4. [Literals.lean](../tool/flow_check/Literals.lean) はオブジェクトの型、凍結・内部フラグ、文字列のエンコーディングとバイト列、浮動小数点のビット列、ハッシュの順序などを保ちます。参照番号を初出順に付け直し、同じオブジェクトへの複数の参照を区別できるようにします。参照されないオブジェクトや範囲外の番号はエラーです。
5. [Roundtrip.lean](../tool/flow_check/Roundtrip.lean) は、[書き出し](../tool/flow_check/IBFWriter.lean)で元のバイト列を再現できた入力を正規化します。
6. [Linear.lean](../tool/flow_check/Linear.lean) は命令と呼び出し情報を結び付け、命令位置と遷移先を計算します。
7. [Images.lean](../tool/flow_check/Images.lean) はオブジェクト表の一致と全レコードの対応を確認します。命令列が変化した場合はフレームの一致を要求します。入口から対応する位置をたどって関係を探し、[別の検査処理](../tool/flow_check/Indexed.lean) がその結果を確認します。例外処理表や省略可能な位置引数がある本体などは完全一致だけで扱います。

通常の不一致は修正案を保留します。IBF の解析エラー、検査器の異常終了、不正な応答、入出力のタイムアウト（30 秒）は終了コード 2 で実行を中断します。検査器の正常終了を確認した後にファイルやブランチを更新し、`--verify` の結果を表示します。`lean_checks` は不一致や再検査を含むバイナリ対の照合回数です。`lean_changed_iseqs` は採用時に制御フローで一致したレコードの延べ数です。

### IBF の往復と正規化

`--lean` は受け取った 2 本の IBF を、それぞれ比較前に検査します。[読み取り](../tool/flow_check/IBF.lean)で得た `Raw` は、命令、オブジェクト、各種の表、位置情報を持ちます。[書き出し](../tool/flow_check/IBFWriter.lean)はこの値からヘッダー、表の位置、バイト数、アラインメントを計算し直します。元の IBF を保存してコピーする経路はありません。

たとえば `42` の先頭命令には行イベントの情報が付きます。その情報を「イベントなし」に書き換え、追加情報があるという印だけを残すと、命令と引数は読めます。書き出すと不要な 1 バイトが消えるため、この入力は**両側が同じでも** `roundtrip` エラーになります。[回帰テスト](../test/lean_flow_check.rb)がこのケースを含みます。

[往復の定理](../tool/flow_check/Roundtrip.lean)は、検査を通る領域での双方向の保証です。`read` と `emit` はそれぞれ読み取りと書き出し、`decode` と `encode` は逆方向の検査を含む関数です。

| 定理 | 保証 |
| --- | --- |
| `Compact.roundtrip`、`Native.roundtrip` | [整数の符号化](../tool/flow_check/Compact.lean)は可変長なら全 64 ビット値、固定長なら指定の幅に収まる全値で逆変換できる。後続バイトも保存する。再出力との一致を仮定しない |
| `byte_roundtrip` | `decode x = .ok r` なら `emit r = .ok x` かつ `encode r = .ok x` |
| `record_roundtrip` | `encode r = .ok x` なら `read x = .ok r` かつ `decode x = .ok r` |
| `read_orders` | オブジェクトの番号と各 ISeq が捕捉する外側の変数の並びは、それぞれ重複も欠落もない置換。予約されたオブジェクト番号 0 は固定 |
| `normalize_iff` | 正規化結果が等しいことと、下記の除外項目以外がすべて等しいことが同値 |
| `restore_normalize`、`restore_bytes` | どの `Raw` も保持した情報と除いた情報から復元できる。読み取り検査を通った入力なら元のバイト列まで復元できる |
| `no_other_loss` | 正規化結果と除外情報がそれぞれ等しい 2 入力は同じバイト列である |
| `exact_preserves` | CLI で完全一致した場合、修正前の正規化結果と修正後の除外情報から修正後のバイト列を復元できる。逆方向も成り立つ |

正規化から外れるのは次の情報です。

- ソースハッシュ、先頭行、開始・終了の行と列、各命令の行番号の差分。ハッシュは各入力で MRI の `source_hash` と照合してから除きます。命令の引数に入った `__LINE__` の値は残ります。
- オブジェクトの元の番号と外側の変数表の元の並び。参照先の内容や参照の共有関係、変数名とフラグは残ります。
- `--compare=node-ids` がなければ各 ISeq のルートのノード ID と命令ごとの ID 差分列。
- `--compare=trace-events` がなければ命令ごとの `RUBY_EVENT_LINE` ビット。他のイベントは常に残ります。

`normalize_iff` と `restore_normalize` はすべての `Raw` と 4 通りの設定について成立します。IBF 全体では読み書きの失敗を許すため、**MRI が生成し得る全 IBF を必ず受理するという完全性は未証明です**。形式の変更や未対応の値は修正の採用に使えません。`flow` で命令が異なる場合は、各入力を個別に復元できることに加えて、後述の経路の条件を検査します。修正前の命令列から修正後の命令列を復元できるという主張はしません。

### MRI 内部の ISeq との照合

読み取りと書き出しが同じフィールドを同じように誤解しても、往復は成功し得ます。そこで開発時には [計測用の C コード](../tool/flow_check/mri/probe.inc)を MRI の使い捨てビルドに組み込みます。通常の gem の実行にこのビルドは不要です。

1. `compile_prism` が作った ISeq について、MRI が各本体やオブジェクトを書き出す直前に、その値を記録します。命令は `rb_iseq_original_iseq`、行とイベントは `rb_iseq_insn_info_at`、引数や各表は `rb_iseq_constant_body` から取得します。記録中は GC を停止し、書き出しの最後に MRI の管理表でポインタを番号に対応付けます。C 側は IBF のバイト列を読みません。
2. 同じ ISeq を計測なしでもう一度書き出し、バイト列の一致を確認します。[Lean 側](../tool/flow_check/Audit.lean)は `decode` と `encode` の両方向を実行し、読み取った値から命令位置、行番号、呼び出し表のスロットなどを組み立てます。オブジェクト番号と捕捉した変数の並びを物理順に戻します。
3. [照合プログラム](../tool/flow_check/mri/check.rb)が、順序と件数を含めて出力を 1 行ずつ比較します。命令と引数、イベント、位置、ノード ID の差分列、親子関係、スタック上限、引数フラグ、キーワード、ローカル変数と状態、例外処理表、呼び出し情報、定数パス、リテラルの型・フラグ・値を含みます。

たとえば `Range` は [MRI 内部](https://github.com/ruby/ruby/blob/v4_1_0_preview2/range.c) で始点と終点を持ち、終点を除くかをフラグで表します。内部スロット数は 2 ですが、[IBF の `range.len`](https://github.com/ruby/ruby/blob/v4_1_0_preview2/compile.c#L14946-L14962) は定数 3 です。長さ欄は形式として検査し、始点・終点・除外フラグの 3 値を照合します。

| 入力 | ファイル | ISeq 本体 | 命令 | オブジェクト表の項目 | 不一致 |
| --- | ---: | ---: | ---: | ---: | ---: |
| MRI 配布物の `lib/*.rb` | 35 | 2,316 | 51,626 | 8,934 | 0 |
| MRI の `lib` と `test`、RuboCop の `lib` 以下の UTF-8 として読める Ruby ファイル | 2,466 | 92,751 | 1,846,730 | 363,837 | 0 |

上の 35 ファイルは下の集計にも含まれます。別の確認では、MRI が書き出した後で文字列リテラルの凍結ビットだけを反転させました。変更後の IBF は往復検査を通り、MRI の記録との照合ではそのリテラルの凍結状態に差が出ました。

計測は MRI 4.1.0preview2、x86-64 Linux、Prism で行いました。**これは実測です。** ポインタと番号の対応や一部のアクセサーは MRI と共有します。JIT の状態、GC の管理情報、実行時のキャッシュなど IBF に保存されない情報は比較しません。

#### 照合の再現

`tool/flow_check` で以下を実行すると、CI と同様に配布アーカイブの SHA-256 を確認してから新しいディレクトリに展開し、計測用の `miniruby` をビルドします。

```sh
lake build flow-check ibf-view vm-trace
tmp=$(mktemp -d)
curl -fsSL -o "$tmp/ruby.tar.xz" https://cache.ruby-lang.org/pub/ruby/4.1/ruby-4.1.0-preview2.tar.xz
sh mri/build.sh "$tmp/ruby.tar.xz" "$tmp/ruby"
ruby mri/check.rb "$tmp/ruby/miniruby"
ruby mri/live.rb "$tmp/ruby/miniruby"
ruby mri/check.rb "$tmp/ruby/miniruby" "$tmp/ruby"/lib/*.rb
```

広い範囲の計測では EUC-JP などのエンコーディングを読み込めるよう、同じソースで通常の `ruby` とエンコーディング拡張もビルドしました。対象ファイルはコンパイルするだけです。

```sh
make -C "$tmp/ruby" -j3 ruby enc
bundle exec ruby mri/check.rb "$tmp/ruby/ruby" --corpus
```

### 命令列から実行経路まで

グラフ同士が一致していても、同じ規則で分岐先を 1 語ずつ間違えたら、違う処理を見落とすかもしれません。[Linear.lean](../tool/flow_check/Linear.lean) は、正規化後の命令列と呼び出し表を入力に、グラフを使う検査と命令列を直接読む実行モデルの対応を証明します。

例えば 5 語目のジャンプに `-7` というオペランドがあれば、移動先は `5 + 2 - 7 = 0` です。基準はオペランドの次の位置です。IBF はこの値を符号なしの `2^64 - 7` として保持します。実装は自然数で桁あふれと引き過ぎを検査し、仕様は符号付きの整数で移動先を定義します。

| 定理 | 保証 |
| --- | --- |
| `decode_sound` | 読み取った全命令から命令列と呼び出し表を順に再構成できる。命令の幅の総和も本体の語数に一致する。到達しない命令も対象 |
| `target_iff`、`node_correct` | 実装が返す分岐先は符号付きの計算結果と一致する。負の移動先や範囲外の符号化は拒否する。条件分岐の順序は分岐先、次の命令の順 |
| `graph_sound`、`program` | グラフに並ぶ位置は全命令の開始位置に一致する。採用したグラフでは到達しない辺も含め、移動先に命令が存在する |
| `simulation`、`direct` | どの命令位置からでも、グラフと命令列の直接実行の結果が一致する。対応表の検査に通った前後では、入口からの直接実行が任意のステップ数まで一致する |

[Machine.lean](../tool/flow_check/Machine.lean) では、スタック、ローカル変数、`self`、外部状態を使います。例えば `branchunless` は `nil` と `false` で分岐し、`branchnil` は `nil` のときだけ分岐します。`0` はどちらでも分岐しません。[MRI の条件分岐](https://github.com/ruby/ruby/blob/v4_1_0_preview2/insns.def#L1263-L1319)に合わせ、分岐を選んだ場合、無条件ジャンプ、[フレームから戻るとき](https://github.com/ruby/ruby/blob/v4_1_0_preview2/vm_insnhelper.c#L469-L479)に割り込み確認を記録します。

`binary_machine` の前提は CLI が実際に呼ぶ `decideIBF` の成功です。命令列が変わった本体は両方とも解析でき、同じ初期状態で同じ外部操作を使うと、任意の有限ステップ数まで発生するイベントと結果が等しくなります。結果には戻り値、例外、上限到達時の状態、モデル上の不正な操作も含みます。両方で同じ例外が発生することも一致です。完全一致した本体は、モデル未対応の命令を含んでいても比較できます。

メソッド探索、動的呼び出し、オブジェクトの生成などは、同じ入力と外部状態で同じ結果を返す共通の関数に任せます。割り込み処理も同じ前提です。PC やソース位置、呼び出し箇所ごとの識別情報をこれらの関数に渡しません。実際の MRI があらゆる状況でこの前提を満たすことや、プログラムが終了することは証明していません。

### MRI との二つの照合

**静的な照合。** [C 側](../tool/flow_check/mri/probe.inc)は `insn_len`、`OFFSET`、命令から直接参照した呼び出し情報を使って、命令位置、ラベル、オペランド、順序付きの遷移先を記録します。[Lean 側](../tool/flow_check/Audit.lean)は実際の `flow` 判定で作るグラフを出力します。変更されたときにグラフを作れる本体について、到達不能な命令も照合しました。対象ファイルのコードは実行しません。

| 入力 | 対象の本体 | 命令 | 遷移先 | 不一致 |
| --- | ---: | ---: | ---: | ---: |
| 標準ライブラリ 35 ファイル | 733 | 7,576 | 7,005 | 0 |
| 上記を含む 2,466 ファイル | 40,771 | 507,583 | 474,302 | 0 |

**実行時の照合。** [テスト用に作った 160 メソッド](../tool/flow_check/mri/fixtures.rb)だけを [計測用 MRI](../tool/flow_check/mri/live.inc) と [Lean の実行モデル](../tool/flow_check/Live.lean)で実行しました。各メソッドに `nil`、`false`、`true`、`0`、`1`、`-7`、`42` の全 49 組を渡しました。短絡評価、安全呼び出し、ローカル変数への代入、後方分岐、パターンマッチ、早期リターンを含みます。テストでは再定義のない `nil?` と `!` の動作を与え、割り込みは発生させていません。

- 7,840 回の戻り値、44,144 回の命令位置・命令名・実行直前のスタック、12,552 回の割り込み確認がすべて順番どおりに一致しました。
- この照合では MRI と同じバイナリの実行を追うので PC も比較します。修正前後を比較する定理では PC の値が変わっても、対応する命令を同じ順にたどれます。
- [境界テスト](../tool/flow_check/LinearTests.lean)では、オペランドの途中を指すジャンプ、到達不能な命令の不正な分岐、キーワードの欠落、呼び出し件数の過不足、割り込みでの停止も確認します。

### バイナリを入力とする定理

| 定理 | 受理した場合に分かること |
| --- | --- |
| `binary_sound` | 前後のバイナリの解析は両方成功する。オブジェクト表と ISeq の件数が一致し、各位置で完全一致かフレームの一致と強い双模倣が成立する |
| `exact_sound` | 完全一致だけを許した場合、または制御フローの比較で補った件数が 0 なら、両方から同一の正規化結果が得られる |
| `binary_runs` | 全位置でフレームが一致する。各本体は完全一致するか、同じ初期状態とラベル解釈関数の下で任意のステップ上限まで実行したトレースが一致する |
| `binary_programs` | 変更された本体を直接実行した結果は、共通の命令解釈の下で任意のステップ数まで一致する |
| `binary_machine` | スタック、条件分岐、割り込み確認を含む実行モデルで、共通の外部操作の下でトレースが一致する |
| `Indexed.check_eq` | 索引を使った対応表の検査は、重複や不正な辺がある入力も含めてリストによる検査と同じ結果を返す |
| [`Composed.binary`](../tool/flow_check/Composed.lean) | メソッドごとに異なる変更を対応付け、各訪問時の条件の下で、通常の入口と対応する任意引数の入口からの実行が一致する |
| [`Mixed.binary`](../tool/flow_check/FrameComposition.lean) | [多重代入と別のメソッド](mixed-frames.ja.md)を同じフレームの実行モデルで検証する。前提を使う区間の外では、呼び出しや親への書き込みに渡す入力も比較する |
| [`Mixed.Numbers.binary`](../tool/flow_check/FrameNumbers.lean) | 多重代入と数値比較が別々の ISeq にある場合に、明示されていない数値の変数名を両版の代入元までたどって検証する |
| [`ScopedPolls.binary`](../tool/flow_check/ScopedPolls.lean) | [分岐で除外する割り込み確認](composed-methods.ja.md#rubocop--a-後の-timerb)に関する条件も満たせば、指定した観測範囲で実行が一致する。代入元を使って数値を確かめるメソッドでは割り込み確認を除外しない |

`binary_runs` と `exact_sound` の出発点は [実行ファイル](../tool/flow_check/Main.lean) が呼ぶ `decideIBF` の判定です。**Lean に記述した読み取り・正規化の仕様と MRI の C 実装の一致は未証明です。** たとえば、同じビットを読み取りと書き出しで同じように誤解した場合や、MRI が IBF に出力しない情報の変化は、往復の定理だけでは検出できません。ソースとコンパイル結果の対応、プロセス間の受け渡し、実際の各命令の意味、観測対象の選び方も前提です。CLI はコンパイル済みの検査器を使います。後述のカーネルによる個別の再検査はグラフ単位の実験です。具体的な IBF を丸ごと `decide +kernel` で計算する試行では、Lean 4.24.0 の範囲ループ内で簡約が止まりました。個々の IBF の照合にはコンパイルした検査器を使っています。

### 採用数と速度

[公式 spec の抽出結果](control-flow.md#比較順と採用数)を同じ順で読み、最初と最後のソースを比較しました。[compare.rb](../tool/flow_check/compare.rb) を `JOBS=2` で 1 回実行した参考値です。検査器はビルド済みで、修正案の生成時間は含みません。`--lean` の時間には両側の往復検査を含みます。

| 条件 | 採用 / 12,657 組 | Safe | Unsafe | 秒 |
| --- | ---: | ---: | ---: | ---: |
| 既定の `ast,iseq` | 4,496 | 4,325 | 171 | 2.82 |
| 変数名と行番号を保つ `iseq` | 4,389 | 4,218 | 171 | 3.10 |
| 同条件の `iseq,flow` を Ruby で検査 | 4,456 | 4,283 | 173 | 3.64 |
| `--lean` | 4,456 | 4,283 | 173 | 4.51 |

`--lean` ではソースに対する条件を通過した 11,190 組が IBF の比較に進みました。同条件の Ruby と Lean で採否の差は 0 組です。既定と比べると 67 組が新たに通り、107 組が保留になりました。追加の 67 組では 69 本の命令列が制御フローで一致しました。

`branchnil`、`adjuststack`、`duparray`、`duphash` の対応前と同一入力で比較すると、4,451 組から 4,456 組に増えました。追加の 5 組はすべて Safe です。`Style/NestedModifier` が 1 組、`Style/SoleNestedConditional` が 2 組で、いずれも `&.` を含みます。残る `Style/RedundantReturn` の 2 組はパターンマッチとハッシュリテラルです。Unsafe の件数に変化はありません。

`--sources=iseq` に限定し、`compare.rb --matrix` でも同じ入力を 4 通り照合しました。どの条件でも Ruby と Lean の採否は全組で一致しました。

| 追加する `--compare` | 採用 / 12,657 組 |
| --- | ---: |
| なし | 4,389 |
| `node-ids` | 3,284 |
| `trace-events` | 3,993 |
| `node-ids,trace-events` | 3,096 |

別途、MRI の `lib` と `test`、RuboCop の `lib` 配下から UTF-8 でコンパイルできた 2,466 ファイルを両側に同じバイナリを渡して検査しました。ノード ID と行イベントの両方を保持したまま全件読み取れました。[テスト](../test/lean_flow_check.rb)には、凍結ビットだけの変更、切り詰め、ヘッダー破損、異なるキーワード、後方分岐なども含めました。

以下の収束時間と採用数は往復検査を導入する前の記録です。導入後も同じコミットに対して `--verify` と `--verify=all` の結果が一致しました。

[標準ライブラリ 35 ファイル](validation.md#入力と手順)では 3 ファイルが対象外です。以下は残り 32 ファイルでの実測です。

- `rubocop -a` 後に `queneau --lean -j2` を実行すると、Unsafe の指摘は 347 件から 230 件になりました。減った 117 件（33.7%）は `Style/AndOr` 79 件、`Lint/AssignmentInCondition` 31 件、`Style/CommentedKeyword` 7 件です。全て命令列の完全一致で通りました。3 周で収束し、コメントの字下げも含む 4 コミットは `--lean --verify` で全て一致しました。IBF を直接渡す版で 757 回比較し、変更した 15 ファイルは従来の実験と同じ内容でした。
- `-a` を先に実行せず、全 Cop を `queneau --lean --commit=all -j2` で実行すると、約 357 秒で 6 周、112 ステップ、再検査込み 6,808 回の照合で収束しました。制御フローで一致した命令列は延べ 186 本です。同じ条件の Ruby 版と最終 Git ツリーは一致しました。
- `--lean --verify=all HEAD~1` で同じコミットの両端を直接比較し、28 ファイルは `iseq`、`ipaddr.rb`、`open-uri.rb`、`resolv.rb`、`shellwords.rb` の 4 ファイルは `flow` で一致しました。変更後のファイルを使った MRI 同梱テストは 1,516 件、15,847 アサーション、失敗・エラー 0、スキップ 2 件です。読み込まれた対象ファイルは 22 個でした。

[本体の観測例](safe-autocorrection.ja.md) 40 組のうち `--lean` でも通った 5 組は、カバレッジ、エラー表示、ソースの再解析、RDoc、行トレースの違いです。[拡張の観測例](extensions.ja.md) 16 組では RSpec の行番号が変わる 1 組が通りました。すべて完全一致の経路です。`--compare=trace-events` を追加すると計 4 組、`--compare=node-ids,trace-events` ではソースの再解析と RSpec の 2 組が残りました。いずれも観測できる違いを集めた入力で、一般の修正における発生率は表しません。

## グラフ単位の検査とカーネルでの再検査

`flow` は修正前後の命令位置の対を集めます。同じ命令が複数の分岐から合流先へ移ると、修正前の何か所かが修正後の 1 か所に対応します。1 対 1 の対応は要求しません。

```mermaid
flowchart TD
    A["MRI がコンパイルした前後の ISeq"] --> B["Ruby が IBF を読み取り、指定条件で正規化"]
    B --> I["各レコードの比較から変更された ISeq の番号を列挙"]
    B --> G["オブジェクト表とフレームを照合しグラフを作成"]
    G --> R["Ruby が命令位置の対応表を探索・検査"]
    I --> L["Lean の検査器"]
    G --> L
    R --> L
    L -->|受理した入力を保存| K["Lean カーネルが具体的な入力ごとに再検査"]
```

- [Ruby 側](../tool/flow_check/checker.rb)は ISeq 総数、変更のある番号の一覧、各番号の左右のグラフ、対応表を渡します。番号の一覧は探索結果を参照せず、正規化したレコードから求めます。
- Lean はその一覧が空でなく、重複や範囲外の番号がなく、左右のグラフの組と対応表が過不足なく同じ順で存在することを検査します。グラフ内の命令位置も一意で、到達しない部分を含めて全ての辺が実在する位置を指す必要があります。
- 各対応表に入口の `(0, 0)` が必要です。全ての対で、命令名、イベント、オペランド、後続の数が一致し、同じ順番の後続も全て対応表に含まれることを確認します。分岐先と次の命令を交換しただけでも、対応が崩れれば拒否します。
- [入力形式](../tool/flow_check/Wire.lean)は JSON Lines です。呼び出しのオペランドにはメソッド参照、フラグ、引数の数、キーワード参照の列を含めます。これらは Ruby が正規化した数値で、参照先の実体を確認するのは Ruby 側です。ラベル全体をハッシュ値に置き換える処理はありません。

## 証明したこと

| `Flow.lean` の定理 | 内容 |
| --- | --- |
| `manifest`、`sound` | 入力を受理したら、申告された変更のある各 ISeq についてグラフが整形式で、与えられた関係は強い双模倣である |
| `graph_complete` | 整形式のグラフ上で、与えられた関係が強い双模倣なら、グラフ単位の検査は必ず通る。Ruby の探索が必ず関係を発見できるかは別の問題 |
| `Strong.observations` | 入口から任意の有限な分岐選択列をたどると、両方で同じラベルと同じ後続数を観測するか、両方で選択が無効になる |
| `Strong.runs` | 同一の初期状態と解釈関数で、任意のステップ上限まで実行したとき、イベント列、停止結果、無効な遷移、上限到達時の状態が一致する |
| `Strong.trans` | A と B、B と C の対応表が正しく、中間グラフ B が同一なら、関係の合成から A と C の強い双模倣を構成できる |

`Strong.runs` の解釈関数は、現在のラベルと状態を受け取り、作用を 1 つ記録し、終了結果か次の辺の番号と状態を返します。状態にヒープ、結果に例外、作用に外部への書き込みを含められます。**同じラベルと状態なら同じ動作になることを仮定しています。** 命令のアドレスや、比較から外した情報を別経路で参照する動作はこの仮定から外れます。特定の回数までのテストで停止性を推測する処理はありません。

`Strong.trans` の前提も重要です。[`__LINE__` の例](control-flow.md#コミットにまとめる範囲)では、前後の組によって行番号の補正が異なるため、中間のソースが同じでも中間グラフの一致を仮定できません。

### 実際の入力についてカーネルが確認すること

[通常の照合](../tool/flow_check/audit.rb)はコンパイル済みの Lean 検査器を 1 プロセス起動します。Ruby と判定が分かれた場合や応答を読み取れない場合は照合を停止します。`--witnesses` で受理した入力を保存できます。

[Replay.lean](../tool/flow_check/Replay.lean) は、読み取った具体的な値 `q` ごとに `Flow.check q = true` という定理を作り、証明項に `Eq.refl true` を渡します。カーネル自身が左辺を簡約して両辺が一致するかを検査します。コンパイル済みの検査器の返答を証明として渡すことはありません。`sorry`、`native_decide`、独自の公理は使っていません。[公理の確認](../tool/flow_check/Axioms.lean)で現れるのは、定理に応じて Lean 標準の `propext`、`Quot.sound`、`Classical.choice` です。

この再検査でも、入力ファイルと Lean の値の対応、MRI のコンパイル、IBF の読み取り、正規化、命令境界や暗黙の制御移動の解釈は検証されません。たとえば変更のある ISeq を番号の一覧からもグラフからも隠せば、Lean には元のデータがありません。AST や ISeq の一致で先に採用された修正も証明の対象外です。

## グラフ単位の実測

[公式 spec](control-flow.md#比較順と採用数)と[標準ライブラリ](control-flow.md#標準ライブラリの収束と再検証)の保存済みの修正前後を `ast,iseq,flow` の順で照合しました。表の「受理」は `flow` まで進み、Ruby と Lean がともに受理した入力数です。最後の列は対応表から命令位置の対を 1 つずつ取り除いて、Lean が拒否した数です。

| 入力 | 比較したソースの組 | 受理 | 変更のある ISeq | 1 対削除して拒否 |
| --- | ---: | ---: | ---: | ---: |
| RuboCop 公式 spec | 12,657 | 67 | 69 | 835 / 835 |
| 標準ライブラリの 116 コミットの親と子 | 494 | 5 | 61 | 712 / 712 |
| 同じ履歴の初版と最終版 | 32 | 4 | 60 | 698 / 698 |
| 次節の観測例 | 1 | 1 | 1 | 3 / 3 |

全 77 入力をカーネルでも再検査しました。履歴とその両端は同じ編集を含みます。異なるソースから同一のグラフが得られることもあり、保存した JSON 行の重複を除くと 50 種類です。次節の例から呼び出し命令の対を削ると、実行ファイルとカーネルの両方が拒否しました。

- [弱い双模倣](control-flow.md#双模倣による比較)でだけ一致した公式 spec の 51 組は、元のグラフを渡すと全て拒否しました。今回の証明はジャンプの省略や分岐の反転を扱いません。
- [2 頂点のグラフ 225 種類](../tool/flow_check/exhaustive.rb)の全 50,625 組について、入口を含む関係を各 8 通り、計 405,000 通り検査しました。3,945 通りを受理し、Ruby の対応表検査との不一致は 0 件でした。少なくとも 1 つの関係が成立した 2,655 組は Ruby の探索が成功した組と一致しました。

## 対応表が正しくても出力が変わる例

```ruby
def f(x)
  return local_variables
end
p f(42)
```

`rubocop -a --only Lint/UnusedMethodArgument,Style/RedundantReturn` で引数が `_x` になり、`return` が消えました。2 件とも `correction.safe: true` でした。別プロセスで実行した出力は `[:x]` から `[:_x]` に変わりました。

初版と最終版を直接比較すると、AST と ISeq は不一致です。`flow` は `putself`、`opt_send_without_block`、`leave` の 3 対で一致し、カーネルも受理しました。`local_variables` が読む名前を既定の比較で除いているため、同じラベルを持つ呼び出しでも結果が変わります。

Queneau で 2 Cop を順に処理すると、改名だけで既定の ISeq 比較が通り、この時点で出力が変わります。`flow` を追加すると `return` の削除も通ります。さらに `--compare=local-variable-names` または `--lean` を指定すると改名が保留され、`return` の削除だけが入り、出力は `[:x]` のままでした。

## 再現手順

リポジトリのルートから実行します。Lean のバージョンは [lean-toolchain](../tool/flow_check/lean-toolchain) で固定しています。依存は Lean 4.24.0 の配布物と Queneau の開発環境です。外部の Lean ライブラリは使いません。

```sh
(
  cd tool/flow_check
  lake build flow-check ibf-view vm-trace
  lake env lean LinearTests.lean
  lake env lean Axioms.lean
)
bundle exec ruby test/lean_flow_check.rb
bundle exec ruby tool/flow_check/exhaustive.rb
JOBS=2 bundle exec ruby tool/flow_check/compare.rb test/fixtures/autocorrection/core.jsonl
JOBS=2 bundle exec ruby tool/flow_check/compare.rb --matrix test/fixtures/autocorrection/core.jsonl
```

[上の観測例](../tool/flow_check/example.jsonl)を使って照合し、対応表を保存してカーネルで再検査できます。入力の Ruby コードは実行しません。

```sh
out=$(mktemp -d)
bundle exec ruby tool/flow_check/audit.rb --mutate \
  --witnesses="$out/accepted.jsonl" tool/flow_check/example.jsonl
(
  cd tool/flow_check
  FLOW_WITNESSES="$out/accepted.jsonl" lake env lean Replay.lean
)
```

この例では `strong` が 1、`pairs` と `deletions_rejected` が 3 になり、再検査で `checked 1 witnesses` と表示されます。

[公式 spec の抽出結果](../tool/cop_audit/README.md#公式-spec-の抽出)も同じ入力形式です。今回の集計では [プロジェクト索引を使った追加分](validation.md#調査条件と本体の点検)を含めて 4 ファイルを渡しました。`--witnesses` の出力先には新しいファイルを指定します。行番号の補正で 2 回比較する場合も、記録の単位は比較 1 回ごとです。全段階の採否は `decisions`、対応表単位の件数は `comparisons` に出ます。
