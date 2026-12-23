# RuboCop の修正例で判定を調べる

Queneau の開発用ツールです。RuboCop が作ったソースの組と Queneau の判定を JSON Lines で保存します。修正例のコードを評価する処理はありません。抽出時には RuboCop の RSpec 自体を実行するので、信頼できるチェックアウトを使います。結果やログは調査対象のツリーの外に置きます。

## 公式 spec の抽出

Queneau のルートから実行する例です。`rc` はタグ `v1.93.0` の RuboCop ソースで、gem の配布物には spec が含まれません。抽出用の依存関係と Queneau の依存関係は別々に管理します。抽出先には新しいファイル名が必要です。

```sh
root=$PWD
tool=$root/tool/cop_audit
out=$(mktemp -d)
rc=/path/to/rubocop
(
  cd "$rc" || exit 1
  bundle install
  for engine in parser_prism parser_whitequark
  do
    PARSER_ENGINE=$engine bundle exec ruby -Ilib -Ispec "$tool/extract.rb" "$out/$engine.jsonl" || exit 1
  done
)
bundle exec ruby "$tool/classify.rb" "$out/parser_prism.jsonl" "$out/parser_whitequark.jsonl" > "$out/rubocop.jsonl"
bundle exec ruby "$tool/report.rb" "$out/rubocop.jsonl" > "$out/rubocop-cops.jsonl"
bundle exec ruby "$tool/optimizations.rb" "$out/rubocop.jsonl" "$out" > "$out/rubocop-optimizations.jsonl"
```

- `extract.rb` は RuboCop が登録した部門から spec ディレクトリを選びます。出力ファイル名の後に spec のパスを渡すとその範囲だけを実行します。RSpec の終了コードと pending 件数は別途記録します。
- 成功した example の `expect_correction` と、変更があった `autocorrect_source` から修正前後と中間の `versions` を採取します。UTF-8 にできないバイト列は `versions_b64` で保持します。`id` と `number` が example とその中の何件目かを示します。設定、補間、共有 example は RuboCop 側で展開されます。
- `classify.rb` は Cop、Safe 判定、修正前と最終版の内容が同じ組を一度だけ数えます。最初の組の出典と中間版を使います。`file` と `row` が元の JSONL と 1 始まりの行です。異なる入力ファイル名を同一ディレクトリに保存します。
- 判定は MRI 4.1 で、標準の `Verifier` に前後を直接渡します。spec の `target` と `engine` は抽出元の条件です。既定で有効な Cop の頻度、実際のプロジェクトの設定で同じ修正が出る割合、指摘を分割して採用できる割合はこの測定からは分かりません。
- `report.rb` は実行環境の自動修正対応 Cop も列挙します。`total: 0` はソース変更の組を観測できなかったことを表します。

## 情報源とパーサーの組み合わせを計測する

抽出した同じ入力を使い、`--sources` と `--parsers` で選べる 16 通りを計測します。プロジェクト索引を使って抽出した追加分がある場合は、同じ形式のファイルを引数に追加できます。

```sh
bundle exec ruby "$tool/benchmark_sources.rb" "$out/parser_prism.jsonl" "$out/parser_whitequark.jsonl" > "$out/times.jsonl"
```

入力の重複は `classify.rb` と同じ単位で除きます。実ファイルの修正前後を個別に測る場合は、各行に `path` と `versions`（修正前と修正後の文字列の配列）を含む JSONL も使えます。`path` がある行はすべて計測します。

1 行が 1 条件・1 回分です。`seconds` は全組の構文解析と比較にかかった秒数、`accepted` は採用数、`matches` は最初に一致した情報源ごとの件数です。`safe` と `unsafe` は入力に分類がある場合の採用数です。各条件を 3 回ずつ測り、条件ごとに中央値を取ります。

各回で試す順番は固定シードでシャッフルします。実行ごとに採否や最初の一致が変わった場合、または単独の比較結果から求めた最初の一致と異なる場合はエラーで終了します。

## 標準ライブラリに全 Cop を適用して収束するまでを測る

`benchmark_convergence.rb` は MRI のソースツリーの `lib/*.rb` 直下だけを出力先の `work/lib` にコピーし、通常の書き換えモードで Queneau を実行します。出力先は毎回新しいディレクトリです。原本は書き換えません。

```sh
mri=/path/to/ruby-4.1.0-preview2
bundle exec ruby "$tool/benchmark_convergence.rb" "$mri" "$out/first" all ast,iseq prism,parse.y
bundle exec ruby "$tool/benchmark_convergence.rb" "$mri" "$out/second" all iseq,ast prism,parse.y
```

- `all` は自動修正に対応するすべての Cop を登録情報から列挙し、有効にします。`Style/Copyright` の修正案を生成するために必要な `AutocorrectNotice` には計測用の文字列を指定します。`default` では `TargetRubyVersion: 4.1` と `NewCops: disable` だけを指定します。いずれも Safe と Unsafe の両方を試します。
- 末尾の 2 引数が `--sources` と `--parsers` です。1 回の実行で 1 条件を測ります。`seconds` は `bundle exec exe/queneau -j1` の起動から終了までの実時間で、コピーや結果集計を含みません。
- `passes` は採用がなくなった最終周を含む周回数、`attempts` は選択時に試した候補数、`accepted` は少なくとも 1 件の修正を採用したファイル・Cop・周回の組数、`pending` は最終周の保留指摘数です。`sha256` は最終ファイル名と内容のダイジェストから求めます。
- 出力先の `events.jsonl` には判定ログ、`stderr.log` には標準エラー、`work` には設定と実行後のファイルが残ります。異なる設定の結果を比較するには、出力先どうしで `diff -r "$out/first/work/lib" "$out/second/work/lib"` を実行できます。

## 実コードで保留された指摘の抽出

対象は全 Cop を繰り返し適用した後のコピーです。手元のファイルや設定がログの作成時と同じ状態である必要があります。下の処理は `--preview` の `changed` と `steps` がともにゼロであることと、各ファイル・Cop の指摘数を確認します。入力にはファイル全体が含まれます。

```sh
(
  cd /path/to/unchanged-copy || exit 1
  export BUNDLE_GEMFILE="$root/Gemfile"
  bundle exec "$root/exe/queneau" --preview > "$out/preview.jsonl" &&
    bundle exec ruby "$tool/remaining.rb" "$out/preview.jsonl" > "$out/real.jsonl"
)
bundle exec ruby "$tool/classify.rb" "$out/real.jsonl" > "$out/mri.jsonl"
bundle exec ruby "$tool/report.rb" "$out/mri.jsonl" > "$out/mri-cops.jsonl"
bundle exec ruby "$tool/optimizations.rb" "$out/mri.jsonl" "$out" > "$out/mri-optimizations.jsonl"
```

`remaining.rb` は同じ指摘に属する複数箇所の編集を一緒に適用し、別の指摘とは分けます。実ファイルの各指摘には `path`、`line`、`column` があり、重複を取り除きません。ログ上の `reason` は最初に試した一括修正の理由なので、個別の判定と異なることがあります。

## 出力の読み方

- `status` は採用、保留、入力対象外を `accepted`、`held`、`unsupported` で区別します。`steps` は中間版がある場合の隣接比較です。`before` と `after` は表示用に共通の先頭行と末尾行を省いています。
- `blocked` は既定で通った組に各情報源（`--sources`）や検査項目（`--compare`）を一つずつ指定したとき保留になる項目です。複数の項目で同じ組が止まります。`ast` と `iseq` は既定のパーサー（Prism）を使い、`prism_ast`、`parsey_ast`、`prism_iseq`、`parsey_iseq` は特定の組み合わせだけで比較した場合です。
- `category` は集計用に、入力対象外・採用・コメント・VCALL・最適化無効時の一致・その他の差の順で一つ選びます。`differences` は診断用に Prism の ISeq から見た差の一覧です。判定には使いません。たとえば `methods` は呼び出すメソッド名の列が違うことを表します。回数や順序の差も含みます。値の同値性や実行時の振る舞いを証明するものではありません。
- `vcall` は `--ignore=vcall` での一致です。`unoptimized` は MRI の最適化 6 項目を無効にした場合の一致、`desugared` は Prism の `DesugarCompiler` を通した AST の一致、`without_comments` はコメント条件だけを外したときの一致です。後者 3 つは実験専用です。`optimizations.rb` は既定で有効な最適化を一つずつ無効にし、一致があった組だけを書き出します。実験用の比較を CLI の採用条件には加えていません。
