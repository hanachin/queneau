# Queneau の開発とリリース

Queneau ではプルリクエストを受け付けていません。この文書では、手元での開発と検証、MRI の更新時に確認する項目、gem のリリース手順を説明します。

Queneau の使い方は [日本語版](README.ja.md) と [英語版](README.md) の README にあります。

Lean の開発を再開するときは、[開発計画と引き継ぎ](doc/plan.ja.md)で次の課題を、[開発サイクル](doc/development-cycle.ja.md)で各工程の完了条件と検証手順を確認できます。

## 開発環境

Flakes を有効にした Nix では、リポジトリのルートで次のコマンドを実行します。対象は Linux（x86_64、aarch64）と macOS（Apple Silicon）です。初回は `.ruby-version` と同じ MRI 4.1.0-preview2 を公式ソースからビルドします。開発用の gem は `gemset.nix` から用意されるので、シェル内での `bundle install` は不要です。

```sh
nix develop
bundle check
bundle exec exe/queneau --help
bundle exec rake test
bundle exec rubocop
```

`nix flake check` は依存関係、テスト、RuboCop、GitHub Actions の構文を検査します。`nix build` で `result/queneau.gem` を作れます。Git 管理下では新規ファイルを `git add` してから検査してください。

依存関係や Queneau のバージョンを変更したら、開発シェル内で `bundle lock` と `bundix --gemset=gemset.nix` を順に実行し、`Gemfile.lock` と `gemset.nix` を一緒に更新します。シェルに入り直すと新しい gem が使えます。MRI を更新するときは `nix/ruby.nix` のバージョン、ソースのハッシュ、ABI ディレクトリと、ISeq の比較条件も確認してください。

Nix を使わずに開発する場合も、同じ MRI と UTF-8 ロケールで実行します。

```sh
bundle install
bundle exec rake test
bundle exec rubocop
gem build queneau.gemspec
```

## 修正案の生成と検証を並列化する仕組み

CLI は並列数の既定値に `Etc.nprocessors` を使います。`fork` が使えない環境では既定値を 1 にします。`--jobs 1` は呼び出し元で処理します。

並列実行ではプロジェクトの設定を読み込んだあと、Ractor を起動する前に [InspectionWorker](lib/queneau/inspection_worker.rb) で RuboCop のプロセスを必要な数だけ `fork` します。子プロセスはこの実行中だけ再利用し、親との通信に Unix ソケットペアを使います。

RuboCop 1.93.0 の `RuboCop::PathUtil.reset_pwd` はモジュールの状態を書き換えるので、別の Ractor から呼ぶと `Ractor::IsolationError` が発生します。RuboCop の `--server` は起動時間の短縮には有効ですが、リクエストは順番に処理します。`-A` で複数ファイルを並列修正できても、`--diff` では並列処理が無効になります。Queneau は違反ごとの修正案も必要なため、各子プロセスから RuboCop の API を直接呼びます。まとめて直せないときだけ、同じ子プロセスに個別の修正案を要求します。

[Inspector](lib/queneau/inspector.rb) は RuboCop の `Registry.all` から対象を選び、作業ファイル、Git、標準入力のいずれも、その時点のソースを RuboCop に `stdin` として渡します。パスは設定と解析に使います。Team の書き込みだけを遅らせても Cop が調査中にファイルの実行権限を変更できるためです。独自プラグインの Ruby コードは実行され、任意の副作用を防ぐサンドボックスではありません。

[Cop の調査ツール](tool/cop_audit/README.md) は RuboCop の公式 spec や実コードで残った個別の修正を収集し、採用条件ごとの結果を記録します。比較条件を変えたときの[測定結果](doc/validation.md)に、両方のデータを載せています。

[VerificationPool](lib/queneau/verification_pool.rb) がメイン Ractor の Fiber でファイルごとの処理を進めます。子プロセスや検証用 Ractor の返答を待つ間に次のファイルを処理します。1 ファイルの候補は同じ Ractor に順に送ります。同じ版に対する候補の間はコンパイル結果を再利用し、採用するたびに比較の基準を更新します。結果とエラーは入力順に扱い、Git 操作は親プロセスだけで行います。CLI 全体を複数の Ractor から呼び出す使い方には対応していません。

[WorkingFiles](lib/queneau/working_files.rb) は作業ファイルや標準入力をメモリ上で処理します。変更の循環を検出するためにファイル内容のダイジェストを使います。[GitRun](lib/queneau/git_run.rb) では Git ツリーで循環を検出します。どちらもファイルと Cop ごとに採用した中間の版を保持し、隣り合う版を順に再検証します。Git を使う場合は、ステージ前後の Git オブジェクトの内容が、今回の Cop の入力と出力にそれぞれ一致することも確認します。

`--commit` を指定したときだけ [CommitTarget](lib/queneau/commit_target.rb) がコミット先と開始時点を決めます。現在のブランチは、変更対象に未コミットの編集がないことを確認し、`git merge --ff-only` で更新します。別のブランチはチェックアウトせず、開始時点のコミットを指定した `git update-ref` で更新します。新規ブランチの場合は同名のブランチが存在しないことを条件にします。

[並列実行のテスト](test/parallel_test.rb)、[プロセスのテスト](test/inspection_worker_test.rb)、[Ractor のテスト](test/verification_pool_test.rb) で判定の順序、ワーカーの再利用と終了処理を確認できます。

## MRI を更新するときの確認項目

MRI 4.1 の組み込み `Ruby::Prism` と RuboCop が依存する `prism` gem を使い分けています。次の全条件が成立した候補だけを採用します。

1. 前後とも組み込みの `Ruby::Prism` で構文解析に成功する。文字コード・改行・`__END__` の制約も全モードで適用する。
2. コメントの本文とマジックコメントのキー・値がそれぞれ件数・順序を含めて一致する。`#` の後に空白しかないコメントと `#` だけのコメントは `--compare=empty-comments` で比較対象に含める。既定では `#` の後の本文、または `=begin` と `=end` の行に挟まれた本文全体に `String#strip` を適用する。ファイル先頭の `#!` 行とブロックコメントの開始・終了行はそのまま比較する。`--compare=comment-whitespace` では比較対象のコメント全体のバイト列を比較する。`--compare=warnings` では Prism の警告の種類・レベル・メッセージも件数と順序を含めて比較する。行・列は比較しない。
3. 既定では [Prism の AST](lib/queneau/syntax_tree.rb) を `===` で比較し、浮動小数点リテラルのビット列も照合する。これにより `0.0` と `-0.0` を区別する。不一致なら `compile_prism` の ISeq を比較する。どちらかが一致すれば採用する。parse.y の AST と `compile_parsey` の ISeq は、`--parsers` に `parse.y` を含めた場合だけ比較対象になる。ISeq は前後とも同じコンパイラ、論理パス、開始行 1、同じ MRI 設定で生成する。使用したコンパイラが `SyntaxError` を返した場合、その比較では一致としない。

[ComparisonOptions](lib/queneau/comparison_options.rb) は `--sources` と `--parsers` のそれぞれで初出順を保ちます。各情報源で指定順にパーサーを試し、どれかが一致したら残りを省きます。`--compare` の検査はすべて必須です。`node-ids` または `trace-events` があるときは ISeq に限定し、`iseq` を含まない場合は処理前にエラーにします。`--ignore=vcall` は命令列を使う `iseq` と `flow` に作用します。

[Bytecode::Comparison](lib/queneau/bytecode/comparison.rb) はパーサーごとに修正前後のコンパイル結果を `iseq` と `flow` で共有します。基準の結果だけを次の候補へ引き継ぎます。行番号をそろえるために 2 組の比較が必要なら、同じ情報源と同じパーサーで両方の一致を求めます。

`flow` は [ControlFlow](lib/queneau/bytecode/control_flow.rb) でオブジェクト表、フレーム情報、分岐先、呼び出し情報を検査してから、[Bisimulation](lib/queneau/bytecode/bisimulation.rb) で変更のある ISeq ごとに対応表を作ります。検査側は入口が含まれること、対になった命令のラベルと後続の数が一致すること、すべての後続が順序を保って対応表に含まれることを調べます。対応表は比較ごとに作り直します。ジャンプを省略する弱い双模倣は開発用ツールにだけあります。[検証記録](doc/control-flow.md#双模倣による比較)に比較対象と制約を記載しています。`--lean` は [Lean 4 が IBF の読み取りから対応表の探索・検査までを担当](doc/lean-flow.md#cli-での検査)します。MRI の IBF が変わった場合は `compile.c` と `insns_info.inc` に照らして読み書きの両方と[命令表](tool/flow_check/Opcodes.lean)を確認し、[計測用の MRI で内部構造と照合](doc/lean-flow.md#照合の再現)します。[実行モデルの照合](doc/lean-flow.md#mri-との二つの照合)で実行するのは固定のテスト用プログラムだけです。[証明のビルドとテスト](doc/lean-flow.md#再現手順)は通常の Ruby テストから独立しています。

[ParseyAST](lib/queneau/parsey_ast.rb) は MRI の `RubyVM::AbstractSyntaxTree.parse` を使い、ノードの種類と子の順序、名前、値を比較します。ノード ID や絶対位置は比較しません。`__LINE__` の値は共通の `line-numbers` で扱います。公開 API の子要素に現れないハッシュの波括弧はハッシュと要素列の開始位置の関係で区別します。補間付き正規表現はオプションを失わないようにソース表記全体を比較します。マジックコメントがあるときは構文検査で得た Prism の木で文字列の凍結・可変性と定数の共有設定も確認します。[回帰テスト](test/parsey_ast_test.rb) で各条件を確認できます。

同じ修正前のファイルに対して複数の候補を試すときは、必要になった parse.y の AST と各コンパイラの ISeq を再利用します。[比較順のテスト](test/source_order_test.rb) は比較の順序とコンパイルの回数も検査します。

[SourceLines](lib/queneau/source_lines.rb) は組み込み Prism の `SourceLineNode` をソース順に並べます。`--compare=line-numbers` では `__LINE__` の個数と各行番号が一致しない場合、AST だけの一致でも保留します。既定の ISeq 比較では、個数が同じで行番号が動いた場合に限り、比較用のコピーで移動した `__LINE__` を相手の行番号に置き換えます。修正前の行番号にそろえた比較と修正後の行番号にそろえた比較の両方が同じコンパイラで一致することを要求します。AST、警告、コメントの比較とファイルへの書き出しには実際のソースを使います。

ISeq の比較では、既定でローカル変数表の名前を無視します。Cop 名や設定に依存せず、候補の選択、ステージ後の検証、`--verify` で同じ処理を使います。[Tables](lib/queneau/bytecode/tables.rb) はローカル変数表と後続の各表を分けて読み取ります。変数の数、引数の構成、読み書きする位置と深さは引き続き比較します。[Scopes](lib/queneau/bytecode/scopes.rb) はブロックが外側の変数を参照する場合に、名前から宣言元の ISeq と表内の位置を求め、読み書きのフラグとともに比較します。

ローカル変数の名前と同じシンボルが、リテラルやメソッド名にも使われることがあります。[Objects](lib/queneau/bytecode/objects.rb) は比較対象の参照を初出順に採番し直し、配列やハッシュなどが参照するオブジェクトもたどります。`x` を `y` に改名しても `:x`、メソッド名、キーワード引数名、特殊グローバル変数の名前の違いは検出できます。

`--compare=local-variable-names` では ISeq のローカル変数表の名前も比較します。コンパイル時に消える宣言を含めて、Prism の各スコープのローカル変数表も照合します。`--sources=ast` は元の AST との一致を要求します。[ローカル変数表のテスト](test/local_table_test.rb)、[未使用引数のテスト](test/local_variable_names_test.rb)、[例外変数のテスト](test/rescue_variable_names_test.rb) に採用と保留の例があります。

A → B を採用したら、次の候補 C は B と比較します。`matched_by` はそのファイルと Cop の判定で最後に採用した修正の比較方法を示します。A → B と B → C が別の方法で一致した場合、A と C を直接比較する `--verify=all A..C` に通るとは限りません。AST だけが一致した場合、命令やリテラルの一致は保証されません。

このため、Git で 1 コミットにまとめる範囲では、親とステージ済みツリーを直接照合します。`--commit=cop` でファイルごとに 1 段階ならステージ時にこの比較は完了しています。途中の版を含む場合と `--commit=all` の場合は、保存する差分だけでも `--verify` の検査を通ることをコミット作成前に確認します。失敗したときはブランチを更新しません。[境界のテスト](test/commit_boundary_test.rb)に、各段階の結果から全体の一致を導けない例があります。

[Selector](lib/queneau/selector.rb) は同じファイルと Cop で採用できる候補がなくなるまで修正案を作り直します。毎回、まず全候補をまとめて試します。個別の候補を採用した場合、次の個別検査は新しい一覧で同じ順番の候補から始め、末尾で先頭に戻ります。まとめて採用した後は先頭からです。引き継ぐのは順番だけで、古い編集範囲や判定結果は使いません。修正同士が互いに影響する場合、試す順序によって最終結果が変わり得ます。

[Runner](lib/queneau/runner.rb) は対象の Cop を順に処理し、1 周で変更がなくなるまで全体の調査と修正を繰り返します。循環や試行回数の上限に達すると、ファイルやブランチを更新せずに停止します。[反復のテスト](test/fixed_point_test.rb) で同じ Cop の連続修正、複数周にわたる修正、中間の版の再検証を確認できます。

[比較処理](lib/queneau/bytecode.rb) は MRI 4.1.0-preview2 の [compile.c](https://github.com/ruby/ruby/blob/v4_1_0_preview2/compile.c) に依存します。MRI を更新したら次の点を確認してください。

- `ibf_header` の形式・サイズ、エンディアン、ワード長と `iseq.source_hash` を照合します。ソース全文に依存するハッシュ（オフセット 36〜43）は比較から除きます。
- `ibf_dump_iseq_each` の各 ISeq から `first_lineno` と `code_location` の行・列を、`ibf_dump_insn_header` から命令の行番号の差分を除きます。可変長整数のサイズが変わると後続のデータも移動するので、格納位置とアラインメントを確認し、各レコードの内容を比較します。
- `--compare=node-ids` を指定したときだけ、ISeq の `location.node_id`（フィールド 16）と、`ibf_dump_insns_info_body` が出力する命令ごとの `node_ids` を比較します。このとき AST だけの一致では採用しません。フィールド 21 と 22 が示す範囲内に、長さと命令数ぶんの可変長整数が過不足なく収まることは常に検査します。長さに依存するオフセットは検査後に除き、各表の内容を比較します。
- `ibf_dump_insn_header` で行番号の差分の有無を示す下位ビットを読み取った後、残りが命令のイベントマスクです。`include/ruby/internal/event.h` の `RUBY_EVENT_LINE`（ビット 0）だけを既定で除きます。`--compare=trace-events` では行番号を除いたまま、各命令のイベントマスク全体を比較します。`CALL` と `LINE` が同じ命令に付く場合も `CALL` は常に残します。
- `ibf_dump_ci_entries` の呼び出し情報（フィールド 29 から 30 まで、件数は末尾から 4 番目）を読みます。`--ignore=vcall` を指定した場合だけ、`vm_callinfo.h` の `VM_CALL_VCALL`（ビット 3）だけを除きます。空きスロット、メソッド ID、残りのフラグ、引数の数、キーワードの数と ID は比較します。テーブルを過不足なく読み終えられなければ中断します。
- MRI ビルド時の `insns_info.inc` と `Code::WIDTHS` を照合します。命令の種類、オペランド、子 ISeq、引数、ローカル変数の数と読み書き先、例外表、呼び出し情報、リテラルの型・凍結状態・データは比較対象です。`__LINE__` の調整はコンパイル前に行い、バイナリの比較では整数をすべて検査します。

候補選択とステージ後の検証には同じ設定を渡します。[CommitHistory](lib/queneau/commit_history.rb) は `--verify` の起点と終点をコミット ID に解決してから、Git の履歴を読み取ります。`--verify=cop` では各コミットと親を新しい順に、`--verify=all` では両端を比較します。コミットメッセージは判定に使いません。比較条件は検証時の指定に従います。

起動時に使用する各コンパイラで引用符、文字列の値、位置だけの差、`__LINE__` の値の差、ノード番号、行イベント、VCALL、ローカル変数名の比較の有無で自己テストします。未知の命令や形式の不整合があれば中断します。比較用に読み取ったデータを VM にロードすることはありません。

[標準ライブラリでの検証記録](doc/validation.md)

## 修正前後で動作が変わる例の記録

動作が変わるパターンを見つけたときは、[`-a` の例](doc/safe-autocorrection.ja.md)や[標準ライブラリの実行例](doc/stdlib-observations.ja.md)に、再現に使ったバージョンと設定、Cop、入力、修正前後のコードと観測結果を記録します。指摘を個別に抽出した場合は、一括適用時にも再現するかを区別します。`--assume` を使った場合は、どの前提を選び、入力がその条件を満たしていたかも記します。実行で確認していない可能性は、確認済みの結果と分けて記載します。

## Queneau の CI と RubyGems へのリリース

ブランチへの push で [CI](.github/workflows/ci.yml) が動きます。`.ruby-version` で指定した MRI でテストと RuboCop を実行し、gem をビルドして内容を検査します。Nix の開発環境と `gemset.nix` の整合性は[手元で確認できます](#開発環境)。

CI とリリースが使う Action のコミットは [actions.lock](.github/workflows/actions.lock) に固定しています。`uses:` を変更したときは [gh actions-lock](https://github.com/github/gh-actions-lock) でロックファイルを更新し、`gh actions-lock --verify` で検証できます。

[リリース](.github/workflows/release.yml) は `v*` タグの push で同じ CI を実行します。CI ではタグが `v` と gem のバージョンを連結した文字列に一致することも確認します。CI が成功すると、公開ジョブが検証済みの gem をそのまま RubyGems.org に push します。OIDC トークンの発行を許可するのは公開ジョブだけです。

### 初回の設定

1. GitHub に `release` Environment を作成します。公開対象を `v*` タグに制限し、タグの作成者や公開の承認者も設定することを推奨します。
2. RubyGems.org の [Trusted Publishing](https://guides.rubygems.org/trusted-publishing/) にリポジトリ `hanachin/queneau`、ワークフロー名 `release.yml`、Environment `release` を登録します。長期 API キーは不要です。
3. 初回公開には、RubyGems.org の `hanachin` アカウントで [Pending Trusted Publisher](https://rubygems.org/profile/oidc/pending_trusted_publishers) を登録します。gem 名は `queneau` です。`release.yml` で初回公開時の所有者を `owner: hanachin` と指定しています。

### 公開手順

`lib/queneau/version.rb` と上記の依存ファイルを更新し、CI が通ったコミットにタグを付けます。たとえば 0.1.0 を公開するコマンドは次のとおりです。

```sh
git tag v0.1.0
git push origin v0.1.0
```
