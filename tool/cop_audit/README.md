# RuboCop の修正例で判定を調べる

Queneau の開発用ツールです。RuboCop が作ったソースの組と Queneau の判定を JSON Lines で保存します。抽出時には RuboCop の RSpec 自体を実行するので、信頼できるチェックアウトを使います。結果やログは調査対象のツリーの外に置きます。

## 本体の反例を再検査する

`counterexamples.rb` は[固定した 62 例](../../test/fixtures/autocorrection/core.jsonl)について、1 Cop ずつ `-a` の修正を再生成し、Queneau の既定と Lean の採否を[記録済みの結果](../../test/fixtures/autocorrection/observations.jsonl)と照合します。`assume` があれば対応する宣言を Lean に追加した場合、`control` があれば既定に比較条件を追加した場合も調べます。

```sh
(cd tool/flow_check && lake build flow-check)
bundle exec ruby tool/cop_audit/counterexamples.rb tool/flow_check/.lake/build/bin/flow-check
```

`--observe` を加えた場合に限り、この検査で固定した例を別プロセスで実行して出力や例外も調べます。環境と結果は[検証記録](../../doc/evidence-progress.ja.md)にあります。

## Rails と RSpec の反例と対照例を再検査する

[固定した 16 例](../../test/fixtures/autocorrection/extensions.jsonl)をそれぞれ元の版に戻してから `-a` と `-A` を実行します。Cop 名、Safe の区分、実際の変更、Queneau の既定と Lean の採否を照合します。`--observe` を付けると、修正前後を別々の Ruby プロセスで実行し、出力または RSpec の個々の成否と例外のクラスを[記録](../../test/fixtures/autocorrection/extension_observations.jsonl)と照合します。実行差のない対照例も含みます。

拡張は開発用の Gemfile に含めていません。[拡張の計測環境](#拡張の修正を再実行する)で、リポジトリのルートから実行します。観測時の rspec-core は 3.13.7、rspec-expectations は 3.13.6 です。

```sh
(cd tool/flow_check && lake build flow-check)
ruby tool/cop_audit/extension_counterexamples.rb --observe --check-explanations \
  tool/flow_check/.lake/build/bin/flow-check
```

両方の検査で `--check-explanations` を指定すると、`-j1` と `-j2` で出力が一致し、`--explain` の有無で `explanation` 以外が変わらないことも確認します。拡張を導入しない CI では [Lean の結合テスト](../../test/lean_effects_check.rb)が保存した 16 組のソースを直接検査します。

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

`assumptions.rb` は `--assume=LIST` で CLI と同じ前提を指定できます。省略時は `string-conversion` です。[標準ライブラリの 229 件を使った測定手順](../../doc/assumption-laws.ja.md#再現手順)に複数指定の例があります。

## string-conversion

[測定結果](../../doc/assumptions.ja.md#string-conversion)は MRI 4.1.0preview2 と RuboCop 1.93.0 での記録です。[`assumptions.rb`](assumptions.rb) は同じ修正前後の組を、`--assume=string-conversion` の指定なし・ありの順に比較し、既存の一致が失われた場合は停止します。Lean 4.24.0 の Lake が必要です。

```sh
# 上の抽出に加え、rubydex を利用できる RuboCop の環境で project_index の例も抽出
(
  cd "$rc" || exit 1
  for engine in parser_prism parser_whitequark
  do
    PARSER_ENGINE=$engine bundle exec ruby -Ilib -Ispec "$tool/extract.rb" \
      "$out/index-$engine.jsonl" --tag project_index spec/rubocop/cop || exit 1
  done
)
set -- "$out/parser_prism.jsonl" "$out/parser_whitequark.jsonl" \
       "$out/index-parser_prism.jsonl" "$out/index-parser_whitequark.jsonl"

# 公式 spec に記録された修正前後を直接比較
bundle exec ruby "$tool/assumptions.rb" "$@" > "$out/pairs.jsonl"
bundle exec ruby "$tool/assumptions.rb" --lean "$@" > "$out/strict.jsonl"

# 固定した設定で -a と -A をかけ直して比較
mkdir "$out/replay"
(
  cd "$out/replay" || exit 1
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n' > .rubocop.yml
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tool/assumptions.rb" \
    --replay example.rb "$@" > "$out/modes.jsonl"
)
```

- 直接比較では Cop、Safe 分類、修正前と最終版が同じ組を一度だけ数えます。`--lean` は `--lean --sources=iseq,flow,guards` と同じ比較条件です。各行に指定なしの `before` と指定ありの `after` を記録します。`prism_` で始まる値が採用で、`prism_string_conversion` が追加の証明です。
- `--replay` は Cop と元のソースで重複を除き、同じ入力を `--only` で指定した Cop に `-a` と `-A` で別々に渡します。各行の `safe_mode`、`all_mode` に変更があった場合だけ `before` と `after` を含むオブジェクトが入ります。`same_output` は RuboCop の両モードが生成した文字列の一致です。
- 初回測定は 12,228 入力でした。Queneau の入力条件で 71 件を除外し、`--only` を使えない `Lint/RedundantCopDisableDirective` の 38 件と `AutocorrectNotice` 未設定の `Style/Copyright` の 8 件は `error` に記録しました。両モードとも変更なしが 1,879 件で、残る 10,232 件が `-A` の分母です。

## 採用した組ごとに前提を取り出す

[`entry_report.rb`](entry_report.rb) は上の `--replay` と同じ設定で `--lean` の採否を比べます。追加で通った組を [ISeq の入口の検査](../flow_check/experiments/site_inventory.rb)に渡し、そこで挙がった前提だけで実際の検査器を再実行します。[測定用の 63 個の前提](spec-assumptions.txt)には、spec の `foo` などに付けた仮の条件が含まれます。

```sh
(cd "$root/tool/flow_check" && lake build flow-check)
(
  cd "$out/replay" || exit 1
  laws=$(paste -sd, "$tool/spec-assumptions.txt")
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tool/entry_report.rb" \
    "$laws" example.rb "$@" > "$out/entries.json" || exit 1
  jq '.summary' "$out/entries.json"
  jq -c '.changes[] | select(.alternatives | length > 0) |
    [.id, .modes, .dependencies, .alternatives]' "$out/entries.json"
)
```

`summary` の分母は各モードで修正が出た組です。`changes` は両モードで同じ修正が出た場合に 1 行にまとめ、`modes` に両方を記録します。`dependencies` は採用に使った証明が参照する宣言です。`file_entry` がないとき、その組について全入口の条件は得られていません。`sufficient` は抽出した宣言だけで再度採用されたことを示します。

続いて、同じ Cop に元のソースを渡し、抽出した宣言で Queneau の `Selector` を実行します。`selection.reproduced` は採用したソースが RuboCop の完成案とバイト単位で一致したかを示します。`selection.attempts` は比較した候補数、`selection.accepted` は途中で採用した変更を含む採用数です。`summary.reproduced` は一致した組数です。候補選択では Queneau の通常の `-A` の提案を使います。

RuboCop の `--only` と Queneau は、無効になっている Cop の扱いが異なります。新しい Cop を有効にした場合も測れます。

```sh
mkdir "$out/enabled"
(
  cd "$out/enabled" || exit 1
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n' > .rubocop.yml
  laws=$(paste -sd, "$tool/spec-assumptions.txt")
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tool/entry_report.rb" \
    "$laws" example.rb "$@" > "$out/enabled.json" || exit 1
  jq '.summary' "$out/enabled.json"
)
```

[戻り値の条件も加えた測定](../../doc/spec-entries.ja.md#戻り値の条件を呼び出しごとに絞った測定)は同じ入力と `enabled` ディレクトリを使います。

```sh
(
  cd "$out/enabled" || exit 1
  laws="$(paste -sd, "$tool/spec-assumptions.txt"),pure:baz,non-false:baz,non-nil:one/0/block,pure:[]/1,truthy:[]/1"
  laws="$laws,array-index,pure:arr,literal-interpolation,unobserved-forward-jumps,$(paste -sd, "$tool/result-assumptions.txt")"
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tool/entry_report.rb" \
    "$laws" example.rb "$@" > "$out/results.json" || exit 1
  jq '.summary' "$out/results.json"
)
```

[連続する `&.` の測定](../../doc/spec-entries.ja.md#連続する--の測定)では、`entry_report.rb` に渡す `"$laws"` を `"$laws,$(paste -sd, "$tool/navigation-assumptions.txt")"` に置き換えました。

`trials` は空集合を除く部分集合を試した結果です。空集合の結果は最初の比較で得ています。指定自体が無効な組は `invalid` で区別します。宣言が 9 個以上なら全指定と一つずつ外した場合に限り、`exhaustive` が偽になります。`smaller` には採用できた真部分集合を記録します。別に `truthy` を `non-nil` または `non-false` に、`pure` を `unobserved-repeat` に、`utf8` を `string` に一つずつ置き換え、採用できた指定を `alternatives` に記録します。考え得るすべての宣言から最小の組を探す検査ではありません。

[本体と拡張での測定結果](../../doc/spec-entries.ja.md)には、前提を変えた場合と、同じ組に複数の証明がある場合を記録しています。

## 分岐を含む例と MRI の試験を照合する

`navigation.rb` は `Style/SafeNavigation` の提案を作り直して[固定した 138 組](../flow_check/mri/navigation.rb)と前後のコードを照合します。`matched` は再現できた組数、`outcomes` はそのときの検査結果です。`other` は固定例以外の組です。

```sh
(
  cd "$out/replay" || exit 1
  laws=$(paste -sd, "$tool/spec-assumptions.txt")
  BUNDLE_GEMFILE="$root/Gemfile" bundle exec ruby "$tool/navigation.rb" \
    "$laws,pure:baz,non-false:baz" example.rb "$@"
)
```

割り込みの試験は計測用にビルドした MRI を使い、`ruby tool/flow_check/mri/navigation.rb /path/to/miniruby` で実行できます。実行する Ruby の断片は固定した 23 種類の式と 6 種類の受け手から生成します。抽出ファイルのコードは実行しません。

## 拡張の修正を再実行する

[拡張の検証記録](../../doc/extensions.ja.md)では、公式 spec の期待する修正前後と、その元コードを同じ設定で再調査した結果を分けました。`replay.rb` は再調査用です。プロジェクトの設定を読み、指定したパスの標準入力として修正前の文字列を RuboCop の Runner に渡します。各モードは同じ元の文字列から開始し、そのモードでの最終結果を Queneau の Verifier と照合します。抽出した Ruby の断片を実行する処理はありません。

測定時の Ruby には Queneau の実行依存、RuboCop 1.93.0、rubocop-ast 1.54.0、rubocop-rspec 3.11.0、rubocop-rails 2.38.0、rspec 3.13.2、activesupport 8.1.4.1、rack 3.2.9 をインストールしました。Queneau の Gemfile に拡張は含めていません。以下はその検証専用の gem 環境で、各タグと同じバージョンの gem を `-r` で読み込む例です。拡張の gem を有効化しておくと、RuboCop のテストヘルパーがプラグインの設定を読み込みます。

```sh
root=$PWD
tool=$root/tool/cop_audit
out=$(mktemp -d)
rs=/path/to/rubocop-rspec-3.11.0
ra=/path/to/rubocop-rails-2.38.0
for kind in rspec rails
do
  if [ "$kind" = rspec ]; then repo=$rs; else repo=$ra; fi
  for engine in prism whitequark
  do
    (
      cd "$repo" || exit 1
      case "$kind-$engine" in
        rails-prism) export QUENEAU_SPEC_SEED=8228 ;;
        rails-whitequark) export QUENEAU_SPEC_SEED=50098 ;;
      esac
      NO_COVERAGE=1 PARSER_ENGINE=parser_$engine ruby -rrubocop-"$kind" -Ispec \
        "$tool/extract.rb" "$out/$kind-$engine.jsonl" "spec/rubocop/cop/$kind"
    ) || exit 1
  done
  ruby "$tool/classify.rb" "$out/$kind-prism.jsonl" "$out/$kind-whitequark.jsonl" > "$out/$kind-class.jsonl"
done
mkdir "$out/project"
cat > "$out/project/.rubocop.yml" <<'YAML'
plugins:
  - rubocop-rspec
  - rubocop-rails
AllCops:
  TargetRubyVersion: 4.1
  TargetRailsVersion: 8.1
  NewCops: enable
YAML
(
  cd "$out/project" || exit 1
  ruby "$tool/replay.rb" spec/example_spec.rb "$out/rspec-prism.jsonl" "$out/rspec-whitequark.jsonl" > "$out/rspec-replay.jsonl" &&
  ruby "$tool/replay.rb" app/models/example.rb "$out/rails-prism.jsonl" "$out/rails-whitequark.jsonl" > "$out/rails-replay.jsonl"
)
```

- `classify.rb` は spec 固有の設定で期待された修正前後を比較します。`replay.rb` は Cop 名と修正前の文字列で重複排除し、元の Cop だけを `--only` で指定します。ファイル名、対象バージョン、設定などが異なるため、元の spec と違う修正が出る場合があります。乱数で値を作る spec もあります。
- `safe_mode` は `-a`、`all_mode` は `-A` の結果です。`unchanged` は変更なし、`prism_ast` と `prism_iseq` は既定の一致、`prism_flow` は `flow` を追加した場合だけの一致です。保留の場合は理由が入り、解析できなかった入力には別途 `unsupported` が入ります。`same_output` は両モードの最終ソースが一致したかどうかです。
- 次のコマンドは [Cop 別 CSV](../../doc/extensions-by-cop.csv) の集計用です。`-a` が変更した入力について両モードの出力が異なる場合や、解析できない入力がある場合は集計を止めます。

```sh
jq -sr '
  def matched: . == "prism_ast" or . == "prism_iseq";
  if any(.[]; .unsupported or (.safe_mode != "unchanged" and (.same_output | not)))
  then error("inspect unsupported inputs or differing corrections before aggregation") else . end |
  (["cop","unique_inputs","changed_by_-a","matched_-a","changed_by_-A","matched_-A","extra_-A","matched_extra_-A"],
   (group_by(.cop)[] |
    map(select(.safe_mode != "unchanged")) as $safe |
    map(select(.all_mode != "unchanged")) as $all |
    ($all | map(select(.safe_mode == "unchanged"))) as $extra |
    [.[0].cop, length, ($safe|length), ($safe|map(select(.safe_mode|matched))|length),
     ($all|length), ($all|map(select(.all_mode|matched))|length),
     ($extra|length), ($extra|map(select(.all_mode|matched))|length)])) | @csv
' "$out/rspec-replay.jsonl" "$out/rails-replay.jsonl" > "$out/extensions-by-cop.csv"
```

### 公開メソッドの定義を照合する

[別名を指定した測定](../../doc/extensions.ja.md#別名を指定した場合の結果)では、`literal_aliases.rb` で 1 つのメソッド名だけが変わる組を抽出しました。Prism の `message_loc` に対応するバイト列だけを置換し、残りが最終版と一致するかを調べます。入力は実行しません。検証用に Active Support 8.1.4.1 を読み込んだプロセスで、両方が公開メソッドか、`UnboundMethod#==` が真かを調べました。後者だけで名前の違いが観測できないとは言えません。

下記の `aliases` はこの試行で置いた仮定です。アプリケーションがどの前提を満たすかは測っていません。公式 spec には数値を乱数で作る例があり、重複排除後の件数は変わり得ます。

```sh
ruby -ractive_support/all "$tool/literal_aliases.rb" \
  "$out/rails-prism.jsonl" "$out/rails-whitequark.jsonl" > "$out/names.jsonl"
jq -r 'select(.lookup=="same_definition") |
  "method-alias:"+.receiver+":"+(.names|sort|join(":"))' "$out/names.jsonl" |
  LC_ALL=C sort -u > "$out/pairs"
wc -l "$out/pairs"
aliases=$(paste -sd, "$out/pairs")

(
  cd "$out/project" || exit 1
  for kind in rails rspec; do
    path=app/models/example.rb
    if [ "$kind" = rspec ]; then path=spec/example_spec.rb; fi
    ruby "$tool/assumptions.rb" --lean --assume="$aliases" --replay "$path" \
      "$out/$kind-prism.jsonl" "$out/$kind-whitequark.jsonl" > "$out/$kind-names.jsonl" || exit 1
    jq -sr '
      ["safe_mode","all_mode"][] as $mode |
      map(select(.[$mode])) |
      [$mode, length, (map(select(.[$mode].after | startswith("prism_")))|length),
       (map(select(.[$mode].after=="prism_method_alias"))|length)] | @tsv
    ' "$out/$kind-names.jsonl"
  done
)
```

拡張の入口も調べるには上のループで `path` と `kind` を設定した後、同じディレクトリで次のコマンドを使います。

```sh
laws=$(paste -sd, "$tool/spec-assumptions.txt"),$aliases
ruby "$tool/entry_report.rb" "$laws" "$path" \
  "$out/$kind-prism.jsonl" "$out/$kind-whitequark.jsonl" > "$out/$kind-entries.json"
jq '.summary' "$out/$kind-entries.json"
```

`assumptions.rb` の集計の出力はモード、修正された入力数、採用数、別名を根拠に採用した数の順です。`--lean` を省くと通常の比較を先に行います。`--replay` を省くと spec 固有の設定で得た修正前後を直接比較します。

## 同じ修正案で比較条件を変える

[設計の検討に使った測定](../../doc/design.ja.md)は `policies.rb` で再現できます。各行は比較条件 1 つの集計です。公式 spec の入力に追加分を含める場合は、[プロジェクト索引を有効にした抽出結果](../../doc/validation.md#調査条件と本体の点検)の 2 ファイルも末尾に指定します。

```sh
bundle exec ruby tool/cop_audit/policies.rb test/fixtures/autocorrection/core.jsonl
bundle exec ruby tool/cop_audit/policies.rb test/fixtures/autocorrection/extensions.jsonl
bundle exec ruby tool/cop_audit/policies.rb "$out/parser_prism.jsonl" "$out/parser_whitequark.jsonl"
```

- 公式 spec は `benchmark_sources.rb` と同じ条件で重複を除き、最初と最後のソースを比較します。`path` を持つ観測例は 1 行を 1 組として保持します。`total` は入力対象外を含む組数です。
- `accepted` は一致数、`safe` と `unsafe` は分類のある組の一致数です。`added` は既定で保留し、その条件では一致した組数です。`removed` はその逆です。両方向の変化を同じ入力の添字で数えます。`options` は `Verifier` の既定値に追加した指定です。`all_checks` では `node-ids` と `trace-events` があるため、CLI と同じく ISeq だけで比較します。
- [本体の 62 例](../../test/fixtures/autocorrection/core.jsonl)と[拡張の 16 例](../../test/fixtures/autocorrection/extensions.jsonl)は、[本体](../../doc/safe-autocorrection.ja.md)と[拡張](../../doc/extensions.ja.md)の検証時に保存した修正前後のソースです。拡張には出力が同じだった対照例も含みます。テストでは Queneau の採否を調べます。RuboCop の修正の再生成や、コードを実行して出力を観測する手順は各検証記録にあります。

## 情報源とパーサーの組み合わせを計測する

既定では `ast` と `iseq` の選択と順序 4 通りを、パーサーの選択と順序 4 通りと組み合わせて計測します。`--flow` を指定した場合はパーサーを Prism に固定し、`ast`、`iseq`、`flow` の選択と順序 15 通りを計測します。プロジェクト索引を使って抽出した追加分がある場合は、同じ形式のファイルを引数に追加できます。

```sh
bundle exec ruby "$tool/benchmark_sources.rb" "$out/parser_prism.jsonl" "$out/parser_whitequark.jsonl" > "$out/times.jsonl"
bundle exec ruby "$tool/benchmark_sources.rb" --flow "$out/parser_prism.jsonl" "$out/parser_whitequark.jsonl" > "$out/flow-times.jsonl"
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

[標準ライブラリで保留した 229 件の調査](../../doc/held-assumptions.ja.md#再現手順)では、`raise_args.rb` で例外を生成する命令の差を調べ、`held_scenarios.rb` で分類ごとに修正を再適用しています。どちらも計測専用です。

[名前を指定した後の 125 件](../../doc/after-laws.ja.md#再現手順)については、`after_laws.rb` が収束したコピーの 123 件と[元の一覧](../../doc/after-laws.csv)の対応を確認し、仮定ごとに提案を作り直して指摘を再集計します。`operand_changes.rb` はこの出力から、特殊変数、Hash、範囲の変更で命令列のどこが異なるかを調べます。どちらも採用の判定には使いません。

[実行結果の調査](../../doc/stdlib-observations.ja.md#再現手順)の `stdlib_observations.rb` は、信頼できる MRI 配布物から作った `-a` と既定の Queneau の適用後のコピーで使います。このスクリプトは修正前後の標準ライブラリを別々の Ruby プロセスで実行します。

## 制御フローの比較

前節のコピーとログから、指摘単位の修正案と、ファイル・Cop 単位の一括修正案を比較します。`remaining.rb --batch` の `count` は一括修正に含まれる指摘数です。コピーは書き換えません。

```sh
(
  cd /path/to/unchanged-copy || exit 1
  export BUNDLE_GEMFILE="$root/Gemfile"
  bundle exec ruby "$tool/remaining.rb" --batch "$out/preview.jsonl" > "$out/batch.jsonl"
)
bundle exec ruby "$tool/flow_audit.rb" "$out/real.jsonl" > "$out/individual-flow.jsonl"
bundle exec ruby "$tool/flow_audit.rb" "$out/batch.jsonl" > "$out/batch-flow.jsonl"
bundle exec ruby "$tool/flow_audit.rb" "$out/parser_prism.jsonl" "$out/parser_whitequark.jsonl" > "$out/spec-flow.jsonl"
```

`baseline` は既定で一致した情報源または保留の理由です。`ISeq` で保留した場合だけ、4 ルールの全 16 通りを試し、一致した組み合わせをルール数の少ない順に `matches` に記録します。`matches: []` は追加の一致がなかったことを示します。中間版があるときは最初と最後の直接比較に加え、隣り合う版の比較結果を `steps` に保存します。

追加で一致しなかった場合は、最初に比較を打ち切った条件が `stopped_at` に入ります。`iseq_count` は ISeq の個数、`objects` はオブジェクト表、`unsupported` は未対応の命令や例外処理など、`frame` はフレーム情報、`graph` は制御フローグラフの不一致です。

次の例は一括修正案のうち追加で一致した組を、最小のルールの組み合わせごとに数えます。同数の候補があれば先頭のものを使います。

```sh
jq -s 'map(select((.matches | length) > 0)) | group_by(.matches[0]) |
  map({rules: .[0].matches[0], pairs: length, offenses: map(.count) | add})' "$out/batch-flow.jsonl"
```

[実測と比較の範囲](../../doc/control-flow.md)にある公式 spec の集計には、[プロジェクト索引を使って抽出した追加分](../../doc/validation.md#調査条件と本体の点検)も入力ファイルとして渡しています。この 4 ルールの正規化は実験用です。

### 双模倣による比較

`flow_audit.rb --bisimulation` は同じ入力で [2 種類の双模倣](../../doc/control-flow.md#双模倣による比較)も調べます。従来の `matches` と `stopped_at` はそのまま残ります。

```sh
bundle exec ruby "$tool/flow_audit.rb" --bisimulation "$out/batch.jsonl" > "$out/bisimulation.jsonl"
jq -c 'select(.bisimulation.mode) | {path, cop, count, mode: .bisimulation.mode}' "$out/bisimulation.jsonl"
```

一致した場合、`bisimulation.mode` は `strong` または `weak`、`bisimulation.proof` は各 ISeq の番号と命令位置の対応表です。各対は修正前、修正後の順で、位置は ISeq の先頭から数えた VM のスロット数です。一致しない場合は `bisimulation.stopped_at` に理由が入ります。

## 出力の読み方

- `status` は採用、保留、入力対象外を `accepted`、`held`、`unsupported` で区別します。`steps` は中間版がある場合の隣接比較です。`before` と `after` は表示用に共通の先頭行と末尾行を省いています。
- `blocked` は既定で通った組に各情報源（`--sources`）や検査項目（`--compare`）を一つずつ指定したとき保留になる項目です。複数の項目で同じ組が止まります。`ast` と `iseq` は既定のパーサー（Prism）を使い、`prism_ast`、`parsey_ast`、`prism_iseq`、`parsey_iseq` は特定の組み合わせだけで比較した場合です。
- `category` は集計用に、入力対象外・採用・コメント・VCALL・最適化無効時の一致・その他の差の順で一つ選びます。`differences` は診断用に Prism の ISeq から見た差の一覧です。判定には使いません。たとえば `methods` は呼び出すメソッド名の列が違うことを表します。回数や順序の差も含みます。値の同値性や実行時の振る舞いを証明するものではありません。
- `vcall` は `--ignore=vcall` での一致です。`unoptimized` は MRI の最適化 6 項目を無効にした場合の一致、`desugared` は Prism の `DesugarCompiler` を通した AST の一致、`without_comments` はコメント条件だけを外したときの一致です。後者 3 つは実験専用です。`optimizations.rb` は既定で有効な最適化を一つずつ無効にし、一致があった組だけを書き出します。実験用の比較を CLI の採用条件には加えていません。

`flow_audit.rb` は以前の実験との比較用に、既定で保留した組だけを対象にして、ローカル変数名を保持したまま実ソースの命令列を比較します。CLI の `--sources=flow` では強い双模倣だけを使い、ローカル変数名や `__LINE__` には `iseq` と同じ設定が適用されます。実際の CLI の判定を測る場合は `benchmark_sources.rb --flow` が利用できます。

## 保留した組の十分条件を調べる

[条件の読み方と測定結果](../../doc/evidence-progress.ja.md#工程-1-どの呼び出しにどんな条件が要るか)を参照。`conditions.rb` は標準入力から `path` と `versions` のある JSONL を読み、隣り合う版を `iseq,flow,guards` で照合します。宣言は渡しません。出力は `matched`、`blocked`、`pending`、`unsupported` を区別します。

```sh
root=$PWD
tool="$root/tool/cop_audit"
checker="$root/tool/flow_check/.lake/build/bin/flow-check"
(cd tool/flow_check && lake build flow-check)
bundle exec ruby "$tool/conditions.rb" "$checker" < test/fixtures/autocorrection/core.jsonl
```

公式 spec は [160 宣言の再現手順](../../doc/spec-entries.ja.md#160-宣言の再現手順)の `NewCops: enable` のディレクトリで、同じ 4 ファイルを使います。`out` は抽出した JSONL のディレクトリです。Rails と RSpec では拡張を有効にした測定環境で `app/models/example.rb` と `spec/example_spec.rb` を指定し、それぞれの 2 ファイルを渡します。

```sh
export BUNDLE_GEMFILE="$root/Gemfile"
bundle exec ruby -r"$tool/assumptions" -e '
  $VERBOSE = nil
  CopAudit::ModePairs.new(ARGV.shift).run(ARGV, $stdout)
' example.rb "$out/parser_prism.jsonl" "$out/parser_whitequark.jsonl" \
  "$out/index-parser_prism.jsonl" "$out/index-parser_whitequark.jsonl" > pairs.jsonl

for mode in safe_mode all_mode; do
  jq -c --arg m "$mode" 'select(.[$m]) | {id,path,versions:.[$m]}' pairs.jsonl |
    bundle exec ruby "$tool/conditions.rb" "$checker" > "$mode-conditions.jsonl"
  jq -s 'group_by(.status) | map([.[0].status,length])' "$mode-conditions.jsonl"
done
```

## 分岐と代入を組み合わせて検査する

[guard_matrix.rb](guard_matrix.rb) は固定した式を組み合わせて、`&.` を `.` に変える前後を検査します。実行するのはツール内で生成したメソッドだけです。`value` は式の値をそのまま返す場合の比較です。`condition` は条件式に置き、`Lint/RedundantSafeNavigation` を `-a` と `-A` で別々に実行します。修正がなければそこで終了し、修正があれば想定した置換と一致することを確認してから比較します。

`audit` が正常に返るとき、`itself` では毎回 `:itself`、`first_nil` では初回だけ `nil`、`always_nil` では毎回 `nil` を返します。各設定で 96 通りの入力を試します。`profiles` には設定ごとの試行数、呼び出し回数の前後の合計、差のあった入力数、最初の差を記録します。実行差のある例がどちらかの設定で採用された場合は失敗します。

```sh
(cd tool/flow_check && lake build flow-check)
bundle exec ruby tool/cop_audit/guard_matrix.rb tool/flow_check/.lake/build/bin/flow-check > guard-matrix.jsonl
jq -s 'group_by(.use) | map({
  use: .[0].use, inputs: length,
  compared: (map(select(.runs)) | length),
  matched: (map(select(.matched_by)) | length),
  with_stack: (map(select(.with_preserved_stack)) | length),
  different: (map(select(.differences > 0)) | length)
})' guard-matrix.jsonl
jq -s '[(map(select(.safe)) | length), (map(select(.all)) | length)]' guard-matrix.jsonl
jq 'select(.use == "condition" and (.index == 146 or .index == 434))' guard-matrix.jsonl
# 番号を指定して小さく再実行
bundle exec ruby tool/cop_audit/guard_matrix.rb tool/flow_check/.lake/build/bin/flow-check 146 434
```

`safe` と `all` は各モードで実際に書き換えたかを表します。`matched_by` が追加宣言なし、`with_preserved_stack` が `--assume=preserved-stack` を付けた場合の採用理由です。比較した組で値が `null` なら保留です。`differences` は 288 入力中で差のあった入力数、`first` は最初の差です。[最初の 96 入力](../../doc/evidence-progress.ja.md#分岐と代入を組み合わせた検査)と[返り値を変えた結果](../../doc/progress-review.ja.md#追加点検で見つかった-28-組)を別々に記録しています。

### 代入、2 回目の戻り値と割り込みを区別する

`baseline` は [861157e](https://github.com/hanachin/queneau/commit/861157e1fd9ae065567bb78c3030f6e5b09d4a80) で作った `guard-matrix.jsonl`、`probe` は[計測用 MRI](../../doc/lean-flow.md#照合の再現) のビルド先です。`guard-matrix.jsonl` は比較先の作業ツリーで上の手順を使って生成します。

```sh
checker=tool/flow_check/.lake/build/bin/flow-check
bundle exec ruby tool/cop_audit/guard_matrix.rb --second-nil "$checker" > second.jsonl
ruby tool/flow_check/mri/guard_resumes.rb "$probe/miniruby" guard-matrix.jsonl > resumes.jsonl
ruby tool/cop_audit/guard_delta.rb "$baseline" guard-matrix.jsonl second.jsonl resumes.jsonl > delta.json
jq 'map(del(.indices))' delta.json
```

`second.jsonl` は `audit` が 2 回目だけ `nil` を返す固定例です。`resumes.jsonl` は分岐の割り込み確認で `x` または `y` を `nil` にして復帰する試験で、差が出た番号に最初の観測を記録します。MRI に渡すコードは[固定の式](guard_cases.rb)だけです。`delta.json` は[修正された条件式](../../doc/proof-coverage.ja.md#工程-7-代入と分岐)を元の試験、2 回目の戻り値、再開時の書き込みの順で分類し、同じ番号を二重に数えません。実行差がある組を採用したら失敗します。

## 配布時の pp と optparse の回帰テスト

`mri` は MRI 4.1.0preview2 の配布物を展開した絶対パスです。`lib/*.rb` の内容を固定し、元のファイル、個別の修正、同じ Cop の一括修正を別プロセスで比較します。実行するのは検証用の配布物とそのコピーです。

```sh
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
bundle exec ruby tool/cop_audit/pristine_cases.rb "$mri" "$checker" > cases.jsonl
jq -c '[.id,.outcome,.checks.default.status,.checks.lean.status]' cases.jsonl
bundle exec ruby tool/cop_audit/pristine_frames.rb "$mri" "$checker" > frames.jsonl
jq -c '[.id,.paths[0].change,.paths[0].beforeOps,.paths[0].afterOps]' frames.jsonl
```

`pristine_frames.rb` は[採用した多重代入と末尾の return](../../doc/frame-moves.ja.md)を配布時のファイル全体から再生成します。`tool/test-coverage.rb` も含め、修正前と修正後を入れ替えても同じ命令の組が対応することを確かめます。`resolv-combined` では `resolv.rb` に 3 回の修正を加え、[分岐先が移った区間](../../doc/frame-moves.ja.md#工程-15-分岐先に同じ命令が並ぶ場合)も含めて両端を直接検査します。

[`pristine_fileutils.rb`](pristine_fileutils.rb) は `FileUtils::Entry_` の 8 か所を 1 件ずつ調べます。`steps` は宣言なし、`non-false:lstat!` だけ、`unobserved-repeat:lstat!` だけ、両方の順です。`outcomes` は配布時の `fileutils.rb` と RuboCop で 1 か所だけ直した版を別プロセスで読み込んだ結果です。各組の 2 要素目は試験用に置き換えた `lstat!` の呼び出し回数です。

```sh
bundle exec ruby tool/cop_audit/pristine_fileutils.rb "$mri" "$checker" > entries.jsonl
jq -c '[.method, [.steps[].status], [.outcomes[] | {value, nil, false, second_nil}]]' entries.jsonl
```

[オプション登録とクラス定義の例](../../doc/stdlib-observations.ja.md#配布時のコードから始めた追加調査)の 10 通りと、[オプション補完の例](../../doc/frame-moves.ja.md#次の入力は三つの外側の変数への代入)の 2 通りを検査します。`pp.rb` は 36 テストと `test_basic_object` の単独実行を区別します。読み込みに失敗する例では例外の種類とメッセージを調べます。`checks` は既定と追加前提なしの Lean がファイル全体の変更をどう判定したかを示し、観測した差がある変更を採用した場合は失敗します。

## 配布時の初期候補と収束を分けて測る

上の `mri` と `checker` を使い、毎回、同じ配布物の `lib/*.rb` から始めます。`out` はリポジトリ外の新しいディレクトリです。各実行は専用の作業ディレクトリを作るので、同時に走らせても修正が混ざりません。

```sh
tool="$PWD/tool/cop_audit"
out=$(mktemp -d)
bundle exec ruby "$tool/pristine_pairs.rb" extract "$mri" "$checker" "$out/pairs.jsonl.gz"
bundle exec ruby "$tool/pristine_pairs.rb" check "$mri" "$checker" "$out/pairs.jsonl.gz" > "$out/initial.jsonl"
jq -c '[.id,.before,.after]' "$out/initial.jsonl" | LC_ALL=C sort | sha256sum
jq -sc 'group_by(.safe,.default.status,.lean.status)[] |
  [.[0].safe,.[0].default.status,.[0].lean.status,length,(unique_by(.before,.after)|length)]' "$out/initial.jsonl"
for mode in original safe all default lean
do
  bundle exec ruby "$tool/pristine_run.rb" "$mri" "$checker" "$mode" "$out/$mode" 1 || exit 1
done
bundle exec ruby "$tool/pristine_history.rb" "$mri" "$out/safe" "$out/all" "$out/default" "$out/lean"
```

`extract` は両版の全文を圧縮して保存します。`check` は配布時のファイルと ID ごとの SHA-256 を照合し、同じ 3,177 件を既定と `--lean --sources=iseq,flow,guards` で比較します。ハッシュの一覧の SHA-256 は `ff94c819b8120c5965f448f57ab8f6c439634d3fa7db4c7d152320a419cfef91` です。判定は `default` と `lean` にあり、`proof.difference` は最初に差のあったレコードを示します。

`safe` と `all` は RuboCop の `-a` と `-A`、`default` と `lean` は Queneau の上の 2 設定です。`pristine_run.rb` は変更が止まるか、以前の版に戻るまで各回の全ファイルとレポートを保存します。`result.json` には読み込み、テスト、登録の結果が残ります。読み込みに失敗した場合は個別に試した結果も残します。`pristine_history.rb` は配布時から各版のハッシュをたどり、保存したファイルと照合します。RuboCop の内部の反復は `pristine_iterations.rb` で集計します。Queneau の `passes` は一巡ごとの Cop 数、延べファイル数、採用した版の数です。`pristine_run.rb` の末尾を `2 plain` にすると 2 並列で `--explain` を外せます。このときは版の記録がないため `.summary` の `tree` と最終ファイルを使って比較します。

### 初期候補と履歴の対応を検査する

[`check_pristine.sh`](check_pristine.sh) は `-a` をかける前のファイルを別々の Git リポジトリに置き、`cop` と `all` の両方でコミットを作ります。どちらも `--verify=cop` と `--verify=all` で検証します。上の `out`、`mri`、`tool`、`checker` を使う例です。シェルは Bash を使います。

```sh
bash "$tool/check_pristine.sh" "$mri" "$checker" "$out/history" 2
bundle exec ruby "$tool/pristine_delivery.rb" "$mri" "$out/lean" "$out/history"
```

[`pristine_delivery.rb`](pristine_delivery.rb) は直接書き換えたときの各判定を履歴作成時と照合します。`cop` は 1 回の修正で複数の版を採用することがあるので、各ファイルの最初と最後のハッシュを照合します。Git の親、コミット、ツリーと、対応する `verified` の根拠を確認し、最後に両方式のツリーと両端の証明を比較します。`file_steps` は 1 回の Cop の適用で変わったファイル数の合計です。

工程 12 の基準にした `a145a05` の検査器を別にビルドすると、新たに採用した指摘を追跡できます。

```sh
mkdir "$out/base"
git archive a145a05 tool/flow_check | tar -xf - -C "$out/base"
(cd "$out/base/tool/flow_check" && lake build flow-check)
before="$out/base/tool/flow_check/.lake/build/bin/flow-check"
bundle exec ruby "$tool/pristine_pairs.rb" check "$mri" "$before" "$out/pairs.jsonl.gz" > "$out/before.jsonl"
for report in cop/direct all/verify
do
  bundle exec ruby "$tool/pristine_sites.rb" "$out/before.jsonl" "$out/initial.jsonl" \
    "$out/history/$report.jsonl" || exit 1
done
```

[`pristine_sites.rb`](pristine_sites.rb) はこの調査の増分に限定した検査です。すべての ID と修正前後のハッシュ、既定の判定を照合し、Lean の判定の差が保留から採用への変化だけであることを確認します。1 件で変わった命令区間が 1 個なら、配布時のファイル、ISeq、元の命令位置、操作、スロット、書き戻し先を両端の証明から探します。先行する編集で命令がずれるため、修正後の位置だけは区間の先頭からの相対位置にします。欠落や重複があると失敗します。ソースの字面や編集順の一致を判定するものではありません。

### 配布時から作った履歴の途中を調べる

上の `pristine_delivery.rb` の照合後に実行します。[`pristine_intervals.rb`](pristine_intervals.rb) は配布時からの一直線の履歴で、古い方から新しい方へ任意の 2 コミットを選びます。各ファイルをパスと両端の Git blob ID の組で 1 回ずつ直接比較します。[履歴全体で同じ宣言を使う場合](#宣言を外して配布時の版から作り直す)は、同じ宣言の一覧を第 3 引数に指定します。外部の型情報は使えません。異なるコミットで呼び出し元や型の署名が変わる場合にはこの集計方法を使えません。

```sh
bundle exec ruby "$tool/pristine_intervals.rb" "$out/history/cop" "$checker" > "$out/intervals.jsonl"
jq -c 'select(.reason != null) | [.path, .base, .commit, .reason]' "$out/intervals.jsonl"
```

各行の `base` と `commit` はそのファイルの同じ 2 版を含む最短の区間の一つです。集計の `ranges` は全区間数、`held` は一つでも保留を含む区間数、`files` は各区間で変わったファイル数の合計、`pairs` は重複を除いたファイルの比較数です。親子と初版から最終版について、実際の `--verify` と判定方法を照合します。全区間で CLI を起動した回数は表していません。

[`check_pristine_rejections.sh`](check_pristine_rejections.sh) は、工程 15 で新たに通った修正を含む履歴をコピーし、`optparse.rb` の代入元、`pp.rb` の `$VERBOSE`、`ipaddr.rb` の比較値を一つずつ変えたコミットを別々に作ります。`--verify=cop` は直前の親、`--verify=all` は配布時の版との比較で、意図したファイルを拒否することを検査します。

```sh
bash "$tool/check_pristine_rejections.sh" "$out/history/cop" "$checker" "$out/rejections"
```

### 並列数と説明の有無を比較する

上の `$out/lean` が `-j1 --explain` の結果です。Bash で残りの 3 設定を実行し、各回のファイル、判断の順序と内容、配布物のテスト結果を照合します。所要時間は比較から外します。

```sh
set -euo pipefail
for jobs in 1 2
do
  for item in plain explain
  do
    if [[ $jobs == 1 && $item == explain ]]; then continue; fi
    dest="$out/run-$jobs-$item"
    flags=()
    if [[ $item == plain ]]; then flags+=(plain); fi
    bundle exec ruby "$tool/pristine_run.rb" "$mri" "$checker" lean "$dest" "$jobs" "${flags[@]}"
    cmp "$out/lean/result.json" "$dest/result.json"
    for n in 1 2
    do
      diff -qr "$out/lean/$n" "$dest/$n"
      cmp <(jq -cS 'del(.seconds)' "$out/lean/$n.summary") <(jq -cS 'del(.seconds)' "$dest/$n.summary")
      if [[ $item == plain ]]; then
        cmp <(jq -cS 'del(.explanation)' "$out/lean/$n.jsonl") <(jq -cS . "$dest/$n.jsonl")
      else
        cmp "$out/lean/$n.jsonl" "$dest/$n.jsonl"
      fi
    done
    jq -c '[.round, .seconds, .tree]' "$dest/"*.summary
  done
done
```

### 条件を抽出できた組を再検査する

`navigation.jsonl` は[下の 405 件の手順](#複数の配布物で-navigation-の修正案を調べる)で作ります。`gemroots` は `activesupport-8.1.4.1` などを直下に置くディレクトリの配列です。配布時の 35 ファイルと Navigation で計測対象のルートが違います。

```sh
bundle exec ruby "$tool/pristine_questions.rb" "$mri" "$checker" distribution \
  "$out/initial.jsonl" "$out/pairs.jsonl.gz" > "$out/distribution-questions.jsonl"
bundle exec ruby "$tool/pristine_questions.rb" "$mri" "$checker" navigation \
  navigation.jsonl "$(dirname "$mri")" "${gemroots[@]}" > "$out/navigation-questions.jsonl"
jq -sc '[length,(map(.starts)|add),([.[].evidence.reason]|group_by(.)|map([.[0],length]))]' \
  "$out/distribution-questions.jsonl" "$out/navigation-questions.jsonl"
```

型への質問がある組だけ、元のプロジェクトで `--types=rbs,spinel,typeprof` を加えて再検査します。`--trust` は付けません。元ファイル、修正前後のハッシュ、質問の有無を照合します。`starts` はその組で起動した型解析のプロセス数です。[判定と保留理由](../../doc/pristine-results.ja.md)

`pristine_questions.rb` に `--locations` を加えて同じ二つのコマンドを実行すると、`locations` に修正前後の Prism ノードの種類、行、受け手と、最も内側のクラスかモジュールの直下にある同名のインスタンスメソッドの行が入ります。これは[型の質問の分類](../../doc/mixed-evidence.ja.md#型の質問が指すソース上の位置)専用です。次の集計は両標本の重複を除き、各組で質問が一つで両版の位置情報が一致することも確認します。

```sh
jq -sc '
  if all(.[]; (.locations | length) == 1 and .locations[0].before == .locations[0].after)
  then unique_by(.before, .after)
       | group_by(.locations[0].before.receiver, (.locations[0].before.definitions | length))
       | map([.[0].locations[0].before.receiver, (.[0].locations[0].before.definitions | length),
              length, (map(.evidence.conditions[0].site.method) | unique)])
  else error("recheck sites") end' \
  "$out/distribution-questions.jsonl" "$out/navigation-questions.jsonl"
```

## 同じ入力で二つの検査器を比較する

[本体の公式 spec](#公式-spec-の抽出)と [project_index](#string-conversion) の JSONL を `core`、[Rails と RSpec の抽出](#拡張の修正を再実行する)の JSONL を `extensions` に置きます。`audit` は[履歴の再現](#コミット時と履歴の説明を比べる)で出力したディレクトリです。プラグインと Active Support を読み込める計測用の Ruby で、最初の一度だけ次を実行します。

`Rails/PluralizationGrammar` の spec は読み込み時に乱数で数値を生成します。上記の `QUENEAU_SPEC_SEED` は、`spec_helper` が `srand` に渡す値を固定し、測定時の入力を再現します。実行順を決める `--seed 12345` とは別です。比較中は同じ入力を保管して使います。

```sh
work=$(mktemp -d)
tool="$PWD/tool/cop_audit"
bash "$tool/fixed_inputs.sh" "$core" "$extensions" "$audit/base" "$work/inputs"
```

[fixed_inputs.sh](fixed_inputs.sh) は二つのモードをそれぞれ元の入力から適用し、最後に[測定時のハッシュ](fixed_inputs.sha256)を照合します。入力番号は `pairs.jsonl` の行番号から 1 を引いた値で、元の spec のファイル、番号、行をたどれます。[initial_offenses.rb](initial_offenses.rb) は標準ライブラリの `rubocop -a` 後の版から、一つの指摘ごとにファイル全体の前後を取り出します。収束中に初めて出た指摘は入りません。個別の比較と、複数の修正を組み合わせたときの実績は分けて扱います。

各版のリポジトリのルートで `label` を `base` と `current` に変えて実行します。`work` は共通の絶対パスです。`laws` は[本体の 160 宣言](../../doc/spec-entries.ja.md#160-宣言の再現手順)、[拡張の別名 33 個](#公開メソッドの定義を照合する)を足した 193 宣言、または[標準ライブラリ用の 66 宣言](stdlib-assumptions.txt)です。

```sh
(cd tool/flow_check && lake build flow-check)
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
mkdir "$work/$label"
for group in core rails rspec stdlib; do
  samples="$work/inputs/$group"
  bundle exec ruby tool/cop_audit/snapshot.rb record "$(cat "$samples/source")" \
    "$checker" "$samples/laws" "$samples/inputs.jsonl" > "$work/$label/$group.record" || exit 1
done
```

```sh
for group in core rails rspec stdlib; do
  bundle exec ruby tool/cop_audit/snapshot.rb compare "$work/base/$group.record" \
    "$work/current/$group.record" > "$work/$group.delta" || exit 1
  jq '{source,counts,changes: (.changes | group_by(.change) | map([.[0].change,length]))}' "$work/$group.delta"
done
```

[snapshot.rb](snapshot.rb) は宣言なしを `plain`、測定用の宣言ありを `declared` として採否と根拠を保存します。`compare` は行順に依存しません。入力の欠落や重複、パス、Cop、修正前後のハッシュ、出典、設定の不一致があれば集計を止めます。同じファイル同士を渡すと `changes` は空です。

- `gained` と `lost` は採用の増減です。
- `fewer` と `more` は両版で採用し、表示された宣言の集合が真部分集合になったか、その逆です。`replaced` は両方向に差があります。削減を主張する際は、該当する宣言を実際に外して再検査します。
- `proof` は使用した宣言の集合が変わらず、採用した規則や証明の経路が変わった場合です。`reason` は保留などの理由の変化です。

## 説明に出た宣言だけで再検査する

[十分条件の調査](#保留した組の十分条件を調べる)で作った `pairs.jsonl` から `-a` と `-A` の入力を 1 行ずつ取り出します。両方に現れる組は 2 行です。`laws` は測定に使うカンマ区切りの宣言です。`--explain` なしの出力と比べ、どの組の採否や規則が変わったかを調べられます。

```sh
jq -c 'input_line_number as $i | . as $r |
  ("safe_mode","all_mode") as $m | select($r[$m]) |
  {id:($i-1), line:$m, cop:$r.cop, path:$r.path, versions:$r[$m]}' pairs.jsonl > inputs.jsonl
bundle exec ruby "$tool/assumptions.rb" --lean --assume="$laws" inputs.jsonl > plain.jsonl
bundle exec ruby "$tool/assumptions.rb" --lean --assume="$laws" --explain inputs.jsonl > explained.jsonl
jq -c 'del(.explanation)' explained.jsonl > stripped.jsonl
cmp plain.jsonl stripped.jsonl
bundle exec ruby "$tool/recheck_explanations.rb" "$checker" inputs.jsonl explained.jsonl
```

`explanation.before` が宣言なし、`explanation.after` が指定した宣言を使った場合です。[再検査](recheck_explanations.rb)では、追加採用された組ごとに元の入力の SHA-256 と照合し、`proof.assume` の組み合わせごとに検査器を起動し直します。宣言を使う検査が同じ規則で成功することを調べます。入力と出力を一対として複数渡すこともできます。宣言が実行時に正しいかはこの検査からは分かりません。

## コミット時と履歴の説明を比べる

`mri` は MRI 4.1.0preview2 の配布物を展開したディレクトリです。[再現スクリプト](check_history.sh)は Bash、Git、jq を使い、出力先を最初に表示します。入力の `lib/*.rb` を一時ディレクトリにコピーして `rubocop -a` を一度かけ、コピーから一時リポジトリを 4 個作成します。元のリポジトリにはコミットしません。

```sh
(cd tool/flow_check && lake build flow-check)
bash tool/cop_audit/check_history.sh "$mri" 1
```

[測定用の 66 宣言](stdlib-assumptions.txt)を固定し、`--commit=all` と `--commit=cop` を `--explain` の有無で 2 回ずつ実行します。比較のために Git の日時と著者を固定しています。入力と最終ツリー、判定、各コミットと親の `--verify=cop`、両端の `--verify=all` を照合します。最後の引数で並列数を変えられます。この測定には[実際の入力で崩れる前提](../../doc/stdlib-observations.ja.md)も含まれます。

`audit` を最初に表示されたディレクトリに設定すると、[説明に残った宣言を外した場合](../../doc/evidence-progress.ja.md#表示した宣言を一つずつ外す)を再検査できます。`withhold.rb` は `verified` の記録から使った宣言を取り出し、履歴を `-j1` で検査し直します。最初の行では取り出した宣言をすべて渡します。続く各行の `removed` はその回に外した宣言で、依存する宣言も含みます。設定の不備や検査器の通信エラーは集計せずに停止します。

```sh
for mode in all cop; do
  bundle exec ruby tool/cop_audit/withhold.rb "$audit" "$mode" > "$audit/$mode-withheld.jsonl"
  jq -s 'group_by(.status) | map([.[0].status, length])' "$audit/$mode-withheld.jsonl"
done
```

### 最初の指摘がどうなったかを調べる

`audit` は上の `check_history.sh` が表示したディレクトリです。[post_offenses.rb](post_offenses.rb) は `details-cop` の履歴と `details-cop.out` を使います。Git の親、各ツリー、採用した各版の前後の SHA-256 を確認します。その都度 RuboCop の置換を取り直し、同じ内容を再現してから次に進みます。

```sh
bundle exec ruby tool/cop_audit/post_offenses.rb "$audit" > "$audit/offenses.jsonl"
jq -s 'group_by([.id == null,.status]) |
  map({later: (.[0].id == null), status: .[0].status, count: length})' "$audit/offenses.jsonl"
jq -c 'select(.path == "lib/timeout.rb" and .source == "0 > sec") |
  [.cop,.source,.current,.status,.touched_by]' "$audit/offenses.jsonl"
```

最初の 347 件をパス、Cop、指摘の文字範囲で追跡します。`applied` はその指摘の修正を採用、`remaining` は最後も同じ Cop がその範囲を指摘、`overlap` は別の修正がその範囲に入り指摘が消えた場合です。後から現れた指摘には `id` がありません。`source` と `location` は初版での文字列と位置、`current` は採用直前または最終版での文字列です。

この入力で観測した置換を照合するための集計です。`Style/YodaCondition` が同じ式の末尾に挿入した部分も追跡します。大きな式を置き換えたときは、内側の指摘の文字列が置換先に一つだけ残った場合に限って対応させます。置換の一部だけが重なって対応が分からない場合や、どの修正も触れずに指摘が消えた場合は集計を中止します。

[個別判定の記録](#同じ入力で二つの検査器を比較する)の `stdlib.record` とも照合できます。`before` と `after` は初版からその指摘だけを直した場合のファイル全体のハッシュです。

```sh
record="$work/current/stdlib.record"
for file in "$record" "$audit/offenses.jsonl"; do
  jq -c 'select(.id) | [.id,.path,.cop,.location,.before,.after,.safe]' "$file" |
    LC_ALL=C sort > "$file.ids"
done
cmp "$record.ids" "$audit/offenses.jsonl.ids"
jq -s --slurpfile records "$record" '
  ($records | map(select(.id)) | INDEX(.id)) as $r |
  map(select(.id) | select(($r[.id].declared.status == "matched") != (.status == "applied")) |
    [.id,$r[.id].declared.status,.status])' "$audit/offenses.jsonl"
```

### 履歴の途中から途中までを検査する

`check_history.sh` が作った `details-cop` の初版と 20 コミットから、順序を保って 2 版を選びます。`--verify=cop` がすべて成功した履歴でも、途中の区間の両端が一致するかは個別に検査する必要があります。210 区間を `--verify=all` で調べ、初版を 0 とした両端の番号を `i`、`j` に記録します。保留した場合も次の区間に進みます。

```sh
cat > "$audit/intervals.rb" <<'RUBY'
require 'json'
require 'stringio'
require 'queneau'

repo, checker, declarations, steps = ARGV
terms = File.readlines(declarations, chomp: true)
flags = ["--lean=#{File.realpath(checker)}", '--sources=iseq,flow,guards', "--assume=#{terms.join(',')}", '-j1', '--explain']
$stdout.sync = true
Dir.chdir(repo) do
  history = Queneau::Repository.open.git('rev-list', '--reverse', '--parents', 'HEAD').lines.map(&:split)
  abort 'unexpected history' unless history.size == Integer(steps) + 1 && history.first.size == 1
  abort 'nonlinear history' unless history.each_cons(2).all? { |left, right| right.drop(1) == [left.first] }
  versions = history.map(&:first)
  versions.each_index.to_a.combination(2) do |i, j|
    left, right = versions.values_at(i, j)
    out, err = StringIO.new, StringIO.new
    code = Queneau::CLI.run([*flags, '--verify=all', "#{left}..#{right}"], out: out, err: err)
    abort err.string unless [0, 2].include?(code)
    row = JSON.parse((code.zero? ? out : err).string.lines.first)
    event = code.zero? ? 'verified' : 'verification_failed'
    abort err.string unless row.fetch_values('event', 'mode', 'base', 'commit') == [event, 'all', left, right]
    puts JSON.generate(row.merge('i' => i, 'j' => j))
  end
end
RUBY
bundle exec ruby -Ilib "$audit/intervals.rb" "$audit/details-cop" \
  tool/flow_check/.lake/build/bin/flow-check tool/cop_audit/stdlib-assumptions.txt 20 \
  > "$audit/intervals.jsonl"
jq -s 'group_by(.event) | map([.[0].event, length, (map(.paths | length) | add)])' \
  "$audit/intervals.jsonl"

# 説明に出た宣言だけに絞って同じ 210 区間を再検査する
jq -r '.explanation[][] | .proof.assume[]?' "$audit/intervals.jsonl" | sort -u > "$audit/interval-terms"
grep -Fxf "$audit/interval-terms" tool/cop_audit/stdlib-assumptions.txt > "$audit/terms64"
test "$(wc -l < "$audit/terms64")" -eq 64 || exit 1
bundle exec ruby -Ilib "$audit/intervals.rb" "$audit/details-cop" \
  tool/flow_check/.lake/build/bin/flow-check "$audit/terms64" 20 > "$audit/intervals-64.jsonl"
jq -se 'length==210 and all(.event=="verified")' "$audit/intervals-64.jsonl"
cmp <(jq -cS 'del(.assume)' "$audit/intervals.jsonl") \
    <(jq -cS 'del(.assume)' "$audit/intervals-64.jsonl")
```

### 標準ライブラリのローカル変数に関する宣言を外す

`audit` は上の履歴、`work` は[入力の固定](#同じ入力で二つの検査器を比較する)で使ったディレクトリです。最初の 2 本は対象の Ruby コードを実行せず、個々の修正と履歴を再検査します。最後の 1 本はハッシュが一致した `optparse.rb` と `time.rb` の 3 版をそれぞれ子プロセスで実行し、[`false` と `nil` の結果](../../doc/stdlib-observations.ja.md#ブロックの後とメソッドの入口で値を変える)を照合します。

```sh
checker=tool/flow_check/.lake/build/bin/flow-check
bundle exec ruby tool/cop_audit/local_premises.rb "$checker" "$work/inputs/stdlib/inputs.jsonl"
bash tool/cop_audit/check_local_history.sh "$audit"
ruby tool/cop_audit/local_inputs.rb "$audit/details-cop"
```

### RDoc の ensure を含むファイルを比べる

`rdoc` は rdoc 8.1.0 の `lib/rdoc/parser/ruby.rb` の絶対パスです。検査器のパスを変えて各版で実行すると、同じ入力の `id`、`before`、`after`、`status` を突き合わせられます。`unreadable` は以前の検査器で例外処理表の読み取りに失敗したものです。[計測の内訳](../../doc/proof-coverage.ja.md#rdoc-のファイル全体で検査できた件数)

```sh
checker=tool/flow_check/.lake/build/bin/flow-check
bundle exec ruby tool/cop_audit/file_survey.rb "$checker" rdoc "$rdoc" > rdoc.jsonl
jq -s 'group_by([.safe,.status,.matched_by,.reason]) |
  map([.[0].safe,.[0].status,(.[0].matched_by // .[0].reason),length])' rdoc.jsonl
```

履歴の測定では、別々の新しい Git リポジトリに `ruby.rb` としてこのファイルを置き、`AllCops` の `TargetRubyVersion: 4.1` と `NewCops: enable` の 2 項目だけを書いた `.rubocop.yml` と一緒に最初のコミットを作りました。`-j1 --lean --sources=iseq,flow,guards --explain` で上の履歴と同様に両モードを試しました。追加の宣言はありません。

### 名前付きの前提と値の出所を調べる

[349 件の再現手順](../../doc/unsafe-baseline.ja.md#再現手順)で作った `out`、`mri`、`tool`、`checker` を使います。同じビルドで `seven.record` と `named.record` を作ります。`site-inventory` は開発用の検査です。実際の採否には影響しません。

```sh
(cd tool/flow_check && lake build site-inventory)
bundle exec ruby "$tool/pristine_names.rb" "$mri" "$checker" > "$out/names.jsonl"
bundle exec ruby "$tool/named_sources.rb" "$out/unsafe.jsonl" \
  "$out/seven.record" "$out/named.record" > "$out/sources.jsonl"
jq -c 'select(.selected.proof.assume | index("number:i")) |
  [.id,.before,.after,.selected.proof.sites,.selected.operands,.trials]' "$out/sources.jsonl"
```

`pristine_names.rb` は配布時の `open3.rb` と `pp.rb`、配布時と `-a` 後の `ipaddr.rb` で各 1 件を直す前後を検査し、別プロセスで観測します。`steps` は指定なし、規則だけ、規則と名前付きの前提の順です。

`named_sources.rb` は同じ全入力を比較した二つの記録で、名前付きの宣言を加えて通った組だけを再検査します。`reproduced` は `proof.assume` だけで説明全体も一致したことを示します。`trials` は元の全宣言から実際に使った名前付きの宣言を 1 個以上外した全組み合わせです。別の根拠で通った場合は、その証明も照合します。

`operands` は修正前、修正後の順です。各 `uses` に宣言ごとの読み出し、`calls` に該当するブロックを渡す命令があります。PC は命令のワード単位、`argument` は先頭から、`slot` は末尾から数え、すべて 0 始まりです。1 件に複数の変更区間がある場合や、所定の読みに対応しない場合は集計を止めます。`local.stores` はその ISeq 内の代入候補です。外側からの変更や実行時の型まで検査したことにはなりません。

次の例では [30 個の gem](frame-gems.txt) のうち 20 個で全 Cop を対象にします。`frame_gems.rb` は Bundler の外で実行します。`group=validation` は一覧の 2、5、8、…、29 行目の 10 個を選びます。規則を決め終わった後に使います。

```sh
ruby "$tool/frame_gems.rb" > "$out/roots"
group=discovery
dir="$out/$group"
mkdir "$dir"
bundle exec ruby "$tool/unsafe_gems.rb" "$group" "$out/roots" \
  > "$dir/input.jsonl" 2> "$dir/stats.jsonl"
for policy in seven named unsafe
do
  bundle exec ruby "$tool/snapshot.rb" record "$group-v1" "$checker" \
    "$out/$policy" "$dir/input.jsonl" > "$dir/$policy.record"
done
bundle exec ruby "$tool/named_sources.rb" "$dir/input.jsonl" \
  "$dir/seven.record" "$dir/named.record" > "$dir/sources.jsonl"
```

各 gem で読み込んだファイル数、解析できなかったファイルと理由、Unsafe の件数、既出の組の件数、抽出時間を `stats.jsonl` に記録します。標準ライブラリや別グループとの重複を調べるときは `.before` と `.after` の組を使います。[計測結果](../../doc/named-evidence.ja.md)

### 数値を代入した後の比較を調べる

[前節](#名前付きの前提と値の出所を調べる)で作った `unsafe.jsonl` と `discovery/input.jsonl` を使います。`previous` は [工程 17](https://github.com/hanachin/queneau/commit/1867045add58b5afe7c1624fe41731f6f56fe480) の `flow-check` を別にビルドした絶対パスです。同じ入力を変更前後で 2 回ずつ比較します。変数名を集める正規表現は調査用の宣言を作るためだけに使います。

```sh
dir="$out/numbers"
mkdir "$dir"
jq -c 'select(.cop=="Style/NumericPredicate")' \
  "$out/unsafe.jsonl" "$out/discovery/input.jsonl" > "$dir/input.jsonl"
echo numeric-predicates > "$dir/min"
ruby -rjson -e '
  names = ARGF.flat_map do |line|
    row = JSON.parse(line)
    text = row.fetch("versions").last.lines.fetch(row.fetch("location").first - 1)
    text.scan(/(@?\w+)\.(?:negative|positive|zero)\?/).flatten
  end
  puts "numeric-predicates", "number:%", "number:[]", names.uniq.sort.map { |n| "number:#{n}" }
' "$dir/input.jsonl" > "$dir/names"
for set in min names
do
  bundle exec ruby "$tool/snapshot.rb" record numeric-v1 "$previous" \
    "$dir/$set" "$dir/input.jsonl" > "$dir/$set.before"
  bundle exec ruby "$tool/snapshot.rb" record numeric-v1 "$checker" \
    "$dir/$set" "$dir/input.jsonl" > "$dir/$set.after"
  bundle exec ruby "$tool/snapshot.rb" compare "$dir/$set.before" "$dir/$set.after" \
    > "$dir/$set.delta"
  jq '.counts, (.changes[] | [.id,.change,.from.proof.assume,.to.proof.assume,
    .to.proof.sites[0].assigned_number])' "$dir/$set.delta"
done
bundle exec ruby "$tool/number_observations.rb" "$mri" "$checker" "$out/roots" \
  > "$dir/observed.jsonl"
```

`number_observations.rb` はハッシュを確認した配布物の 1 件ずつの修正を子プロセスで実行します。`roots` を省略すると標準ライブラリの `time.rb` と `fileutils.rb` を試します。`declared` がある行では、`numeric-predicates` だけで保留した比較を、数値を受け取るローカル変数の名前も指定して再検査しています。[分岐の後で比較する値、条件付きの証明と対照例](../../doc/guarded-numbers.ja.md)を参照できます。`roots` 付きでは RubyGems に bigdecimal 4.1.3 のネイティブ拡張も必要です。`results` は変更前、変更後の順です。[通常の入力と前提を崩した入力の観測結果](../../doc/number-stores.ja.md#実行して確かめた境界) · [BigDecimal の例](../../doc/number-validation.ja.md#bigdecimal-の指数が負かどうか)

### 宣言を減らした履歴を再検査する

工程 19 の計測手順は [`81b41ac` の作業ツリー](https://github.com/hanachin/queneau/tree/81b41acb6e191081ecb848a54c69ea16f99cab0f)で実行します。以下で指定する過去の検査器は、工程 20 の CLI が送る新しい種類の比較要求に対応していません。工程 20 では、同じ入力に対し、`dev/lean` の CLI と同じ版からビルドした検査器で `new`、`minimal`、`same` を実行します。出力先を分けると、[既存の履歴を再検査する手順](#最初に一括検証で止まる変更を探す)でも比較できます。

[配布時の 349 件](../../doc/unsafe-baseline.ja.md#再現手順)と[gem の抽出](#名前付きの前提と値の出所を調べる)で作った `out`、`mri`、`tool`、`checker` を使います。`group=discovery` と `group=validation` をそれぞれ実行します。`initial` は [`c64c466`](https://github.com/hanachin/queneau/commit/c64c4668ae90827325c2bbed52cfbc3b0a4487b1) の `flow-check`、`checker` は [`4b49282`](https://github.com/hanachin/queneau/commit/4b49282f6bab08167016a060e8111a1b8cc3411c) のものです。各版の `tool/flow_check` で `lake build flow-check` を実行し、絶対パスを使います。

```sh
scope='block-number:lib/open3.rb:pipeline_run:cmds.each_with_index:2:i'
sed "s|^number:i$|$scope|" "$out/named" > "$out/narrow"
grep -vx 'number:fraction_digits' "$out/narrow" > "$out/fewer"
for group in library discovery validation
do
  if [ "$group" = library ]; then
    input="$out/unsafe.jsonl"
  else
    input="$out/$group/input.jsonl"
  fi
  dir="$out/compare-$group"
  mkdir "$dir"
  for set in seven named unsafe narrow fewer
  do
    bundle exec ruby "$tool/snapshot.rb" record "$group" "$checker" \
      "$out/$set" "$input" > "$dir/$set.new"
    case "$set" in narrow|fewer) continue ;; esac
    bundle exec ruby "$tool/snapshot.rb" record "$group" "$initial" \
      "$out/$set" "$input" > "$dir/$set.old"
    bundle exec ruby "$tool/snapshot.rb" compare "$dir/$set.old" "$dir/$set.new" \
      > "$dir/$set.delta"
    jq '.counts, (.changes[] | [.id,.change,.from.proof.assume,.to.proof.assume])' "$dir/$set.delta"
  done
  bundle exec ruby "$tool/named_sources.rb" "$input" "$dir/seven.new" "$dir/named.new" \
    > "$dir/sources.jsonl"
  jq -sc 'map(select(.id)) | group_by(.id)[] |
    if length != 3 or (unique_by(.path,.before,.after,.plain) | length) != 1
    then error("input mismatch")
    elif (unique_by(.declared) | length) > 1
    then [.[0].id, (.[] | [.declared.status,.declared.proof.assume])]
    else empty end' "$dir/named.new" "$dir/narrow.new" "$dir/fewer.new"
done
```

`narrow` は 60 個の宣言中の `number:i` を限定し、`fewer` はさらに `number:fraction_digits` を除いた 59 個です。最後の `jq` は入力が同じ 3 回で違いの出た指摘を表示します。検証用の数値比較だけを試すには `validation/input.jsonl` から `Style/NumericPredicate` を抽出し、[前節](#数値を代入した後の比較を調べる)の `min` と、そこに `number:int_part` だけを加えたものを使います。

[`number_boundaries.rb`](number_boundaries.rb) は中に用意した固定のコードだけを実行します。`differences` はその組で観測が異なった入力の数です。差のある組を採用すると停止します。

```sh
for bin in "$initial" "$checker"
do
  bundle exec ruby "$tool/number_boundaries.rb" "$bin" > "$out/controls.jsonl" || exit 1
  jq -s 'group_by([.status, (.differences > 0)]) |
    map([.[0].status, length, (map(.inputs) | add), (map(.differences) | add)])' "$out/controls.jsonl"
done
```

配布物の履歴を検証するには、次のコマンドを使います。

```sh
bash "$tool/check_numbers.sh" "$out" "$checker" "$out/number-history"
```

[`check_numbers.sh`](check_numbers.sh) は 6 ファイルを上の抽出結果から復元します。直接の書き換えを 4 通り実行し、修正前後のハッシュ、説明の有無、並列数による違いを確認します。`selected` は採用した 5 ファイルの説明です。両方のコミット形式で取り直した証明と照合し、許可を変えた場合の拒否理由と対象ファイルも検査します。`*.tip` は PP の修正を追加した対照用のコミットです。

続いて同じ 6 ファイルに 4 Cop をかけ、結果を `mixed` に残します。最初のコミットが `selected` と一致し、初版から最終版までを直接検査した証明に同じ 5 か所の根拠が含まれることを確認します。`mixed/endpoints.json` の `counts` には各周のコミット数、変更したファイルの延べ数、採用した中間版の数が入ります。

全 Cop で調べるときは [`check_pristine.sh`](check_pristine.sh) の第 5 引数に宣言を 1 行 1 個で書いたファイルを渡せます。`--gems-all` では `NewCops: disable` で 30 個の gem の `lib` を使います。`-a` を先に実行せず、Safe、Unsafe の両方が対象です。

```sh
for sample in library gems
do
  input="$mri"
  if [ "$sample" = gems ]; then input=--gems-all; fi
  printf '%s\n' numeric-predicates "$scope" > "$out/minimal"
  for version in old same new minimal
  do
    case "$version" in
      old)  bin="$initial" laws="$out/named" ;;
      same) bin="$checker" laws="$out/named" ;;
      new)  bin="$checker" laws="$out/fewer" ;;
      minimal) bin="$checker" laws="$out/minimal" ;;
    esac
    dest="$out/history-$sample-$version"
    code=0
    bash "$tool/check_pristine.sh" "$input" "$bin" "$dest" 1 "$laws" || code=$?
    test "$code" = 0 || test "$code" = 2
    jq -e '[.tree,.counts,.all,(.explanation | to_entries |
      map(select(.value[0].status == "held") | .key))]' "$dest/endpoints.json"
  done
done
```

一括の検査で保留した場合は終了コード 2 です。`cop` の全親子を検証できて `--verify=all` が保留のときも、別の初版から `--commit=all` を試します。[`declared_history.rb`](declared_history.rb) は両実行で選んだファイルの版、各ツリー、親子関係、再取得した説明を照合します。さらに各ファイルを最初と最後の Git オブジェクトから再検査し、CLI が最初の保留で止まる場合も全件を `endpoints.json` に残します。保留の場合には一括コミットを作らずに終了したことも検査します。[指摘ごとの変化と検証結果](../../doc/number-validation.ja.md)

[`number_sites.rb`](number_sites.rb) は、上で検証した履歴から 6 件の修正を追います。最初のファイルにその式だけを置き換えたときのハッシュと、各親子の両方のファイルのハッシュが一致することを確認します。`step` は式が変わったコミットと親子の証明、`file` はファイル全体の両端の判定、`endpoint` は両端の証明中で対応する箇所です。元の ISeq 番号、命令区間、対象、規則と値の出所で照合します。`file` が `held` なら、式が残っていても `endpoint` は `null` です。

```sh
sample="$out/number-history"
bundle exec ruby "$tool/number_sites.rb" "$sample" "$sample/mixed" > "$sample/trace.json"
for version in old same new minimal
do
  bundle exec ruby "$tool/number_sites.rb" "$sample" \
    "$out/history-library-$version" "$out/history-gems-$version" > "$out/sites-$version.json"
  jq 'map_values([.text,.step.site.requires,.file,.endpoint.requires])' "$out/sites-$version.json"
done
```

`old` と `same` では検査器だけを変更します。`new` は 59 宣言、`minimal` は数値比較と Open3 のブロック引数に関する 2 宣言です。

CLI は最初の保留で止まります。[`verify_groups.rb`](verify_groups.rb) では、検証できたファイルをまとめて 1 件、保留したファイルはそれぞれ 1 件ずつ、検査用リポジトリに一時的なコミットを作ります。初版を親にして、対象のファイルだけを最終版から取り出します。各コミットで `--verify=all` と `--verify=cop` の結果と説明が `endpoints.json` に一致するかを調べます。元の履歴やブランチは変更しません。

```sh
for sample in library gems
do
  dest="$out/history-$sample-new"
  bundle exec ruby "$tool/verify_groups.rb" "$dest" "$checker" > "$dest/groups.jsonl"
  jq -c '[.tree,.verified,(.paths | length)]' "$dest/groups.jsonl"
done
```

### 宣言を外して配布時の版から作り直す

上の `new` と同じ 59 宣言と、作業ツリーと同じ版の検査器を使います。`history-library-new` は MRI の `lib/*.rb` 35 ファイル、`history-gems-new` は 30 gem の `lib` です。どちらの履歴も親子と両端が検証できた場合に実行します。

```sh
for sample in library gems; do
  dir="$out/history-$sample-new"
  bundle exec ruby "$tool/pristine_intervals.rb" "$dir/cop" "$checker" "$out/fewer" \
    > "$dir/intervals.jsonl" || exit 1
  bundle exec ruby "$tool/verify_groups.rb" --withhold "$dir" "$checker" \
    > "$dir/withdraw.jsonl" || exit 1
  jq -s 'group_by(.reduced,.alternate) | map([.[0].reduced, .[0].alternate, length])' \
    "$dir/withdraw.jsonl"
  jq 'select(.alternate == "matched")' "$dir/withdraw.jsonl"
done
```

[全区間の検査](#配布時から作った履歴の途中を調べる)では、`pristine_intervals.rb` の第 3 引数で宣言を指定します。配布時のツリー、ファイルのパスとモード、履歴の親子関係を照合します。`--verify=cop` と `--verify=all` の記録と、宣言の順序を含めた比較条件や判定方法が異なると停止します。

`verify_groups.rb --withhold` は、初版と最終版の `proof.assume` に宣言があるファイルを一つずつ取り出します。そのファイルだけを変えた一時コミットを作り、表示された宣言だけで `--verify=all` が同じ証明を返すことを確認します。続いて宣言を一つずつ外し、同じ二つの版を再検査します。`reduced` は表示された組から、`alternate` は履歴の作成時に指定した全宣言（ここでは 59 個）から外した結果。`other` は後者で検証できた場合の宣言です。`numeric-predicates` を外すときの `number:s` のように、同時に外した従属する宣言は `removed` に含まれます。

次は、親子と両端でそれぞれ使った宣言を元の順序で取り出し、親子で使った組で配布時から再度修正します。続いて `global-alias:` を外し、さらに `number:s` を外して同じ操作を繰り返します。出力先は新しいディレクトリに分けます。

```sh
for sample in library gems; do
  dir="$out/history-$sample-new"
  jq -sr '[.[].explanation[][] | .proof.assume[]?] | unique[]' "$dir/cop/verify.jsonl" \
    > "$dir/parents"
  jq -r '[.explanation[][] | .proof.assume[]?] | unique[]' "$dir/endpoints.json" \
    > "$dir/ends"
  for set in parents ends; do
    grep -Fxf "$dir/$set" "$out/fewer" > "$dir/$set.used"
  done
  diff -u "$dir/parents.used" "$dir/ends.used" || test "$?" = 1
  grep -v '^global-alias:' "$dir/parents.used" > "$dir/no-alias.used"
  grep -Fvx 'number:s' "$dir/no-alias.used" > "$dir/no-s.used"
  input="$mri"
  if [ "$sample" = gems ]; then input=--gems-all; fi
  for set in parents no-alias no-s; do
    dest="$out/history-$sample-$set"
    bash "$tool/check_pristine.sh" "$input" "$checker" "$dest" 1 "$dir/$set.used" || exit 1
    jq '[.tree, .all, (.counts | map(.steps) | add), (.explanation | length)]' "$dest/endpoints.json"
  done
  cmp "$dir/all/tree" "$out/history-$sample-parents/all/tree" || exit 1
  diff -ur --exclude=.git "$dir/all/work" "$out/history-$sample-no-alias/all/work" || test "$?" = 1
  diff -ur --exclude=.git "$out/history-$sample-no-alias/all/work" \
    "$out/history-$sample-no-s/all/work" || test "$?" = 1
done
```

`library` では `parents.used` と `ends.used` が 1 項目異なります。両方の組に共通する宣言が 40 個あります。`gems` では二つの組が一致します。最後の二つの `diff` は各段階で外した宣言による最終版の違いを表示します。

### 標準ライブラリと 30 gem を一緒に直す

[宣言を外す手順](#宣言を外して配布時の版から作り直す)から続けます。標準ライブラリで残した 37 個に 30 gem で残した 7 個もすべて含まれます。同じ 37 個で 1 リポジトリの履歴を作り、別々に直した結果と比較します。

```sh
laws="$out/history-library-new/no-s.used"
dir="$out/history-joined"
bash "$tool/check_pristine.sh" "--joined=$mri" "$checker" "$dir" 2 "$laws"
jq -s '.[0].explanation == (.[1].explanation + .[2].explanation)' \
  "$dir/endpoints.json" "$out/history-library-no-s/endpoints.json" \
  "$out/history-gems-no-s/endpoints.json"
git -C "$dir/all/work" diff --name-only HEAD^ HEAD | wc -l
bundle exec ruby "$tool/pristine_intervals.rb" "$dir/cop" "$checker" "$laws" > "$dir/intervals.jsonl"

for mode in cop all; do
  jq -csS 'map(select(.event=="decision")) | sort_by(.pass,.cop,.path)[]' \
    "$dir/$mode/create.jsonl" > "$dir/$mode/joined"
  jq -csS 'map(select(.event=="decision")) | sort_by(.pass,.cop,.path)[]' \
    "$out/history-library-no-s/$mode/create.jsonl" \
    "$out/history-gems-no-s/$mode/create.jsonl" > "$dir/$mode/separate"
  cmp "$dir/$mode/joined" "$dir/$mode/separate" || exit 1
done

bundle exec ruby "$tool/verify_groups.rb" --withhold "$dir" "$checker" > "$dir/withheld.jsonl"
jq -s '[length, (map(.path)|unique|length), (map(.drop)|unique|length),
        (map(select(.reduced=="held" and .alternate=="held"))|length)]' "$dir/withheld.jsonl"
bundle exec ruby tool/flow_check/experiments/site_inventory.rb --sources=iseq,flow,guards \
  "$dir/all/work" "$(paste -sd, "$laws")" > "$dir/sites.json"
jq '[.files[].file_entry | select(.)] | [length, (map(.bodies)|add), (map(.entries)|add),
     (map(.with_conditions)|add), (map(.input_dependent|length)|add)]' "$dir/sites.json"
```

`cmp` は各周の修正案について、採否と説明をまとめて照合します。`withheld.jsonl` からはファイルと宣言の組、ファイル、宣言、両方の検査で保留した組の順で件数を表示します。`sites.json` からは入口の証明を得たファイル、本体、入口、条件がある本体、入口の値に依存する本体を数えます。[測定結果と条件](../../doc/ordered-predicates.ja.md#標準ライブラリと-30-gem-を一緒に直す)

次の検査では配布時のファイルを基準に、`number:s` と 3 種類の `global-alias:` を戻す全 16 通りを試します。59 宣言の最終版と、この 4 個を外した場合の最終版に差があるファイルだけを選びます。どの宣言を使ったかという記録は、比較器の判定を得た後の照合に使います。

```sh
bundle exec ruby -Ilib -rqueneau -rjson - "$out" "$checker" <<'RUBY'
out, checker = ARGV
base = File.join(out, "history-library-new")
small = File.readlines(File.join(base, "no-s.used"), chomp: true)
all = File.readlines(File.join(base, "parents.used"), chomp: true)
extra = all - small
raise unless extra.size == 4 && (small - all).empty?

pairs = {}
%w[library gems].each do |sample|
  old, new = %w[new no-s].map { |set| File.join(out, "history-#{sample}-#{set}") }
  report = JSON.parse(File.read(File.join(old, "endpoints.json"))).fetch("explanation")
  report.each do |path, (step)|
    results = [old, new].map { |dir| File.read(File.join(dir, "all/work", path), encoding: "UTF-8") }
    next if results.first == results.last

    input = File.read(File.join(old, "base", path), encoding: "UTF-8")
    pairs[path] = [input, results, step.fetch("proof")]
  end
end
raise unless pairs.size == 9

16.times do |mask|
  enabled = extra.select.with_index { |_, i| mask[i] == 1 }
  options = Queneau::ComparisonOptions.new
  parser = OptionParser.new
  options.register(parser)
  terms = all - (extra - enabled)
  parser.parse!(["--lean", "--sources=iseq,flow,guards", "--assume=#{terms.join(',')}"])
  Queneau::VerificationPool.open(1, lean: checker, assume: options.assume) do |pool|
    rows = pool.map(pairs.keys) do |path, worker|
      input, results, proof = pairs.fetch(path)
      check = worker.verifier(input, path, **options.policy)
      full, reduced = results.map { |text| check.compare(text).matched_by }
      used = proof.fetch("assume") & extra
      raise path unless reduced && used.one? && (!!full == enabled.include?(used.first))

      [!full.nil?, !reduced.nil?]
    end
    p [enabled, rows.transpose.map { |column| column.count(true) }]
  end
end
RUBY
```

出力は有効にした宣言と、二つの版で通ったファイル数です。各ファイルで初版と最終版を直接比較します。

### 数値の前提を変えて同じ修正を検査する

[7 ファイルの 25 か所](../../doc/number-intervals.ja.md)を追跡します。[一括履歴](#標準ライブラリと-30-gem-を一緒に直す)で使った `tool`、`mri`、`checker`、`out`、`dir`、`laws` は絶対パスです。`dir` は `history-joined`、`laws` は 37 行のファイルです。4 通りとも配布時の版から修正を繰り返します。

```sh
audit="$out/numbers"
mkdir "$audit"
cp "$laws" "$audit/37.used"
grep -Fxv 'number:%' "$laws" > "$audit/36.used"
grep -v '^number:' "$laws" > "$audit/29.used"
grep -Ev '^number:[^%]' "$laws" > "$audit/30.used"
for n in 37 36 30 29; do
  history="$audit/number$n"
  bash "$tool/check_pristine.sh" "--number-sites=$dir/base" "$checker" \
    "$history" 2 "$audit/$n.used" || exit 1
  jq '[.tree,.all,(.counts | map(.steps) | add),(.explanation | length)]' "$history/endpoints.json"
done

bundle exec ruby "$tool/number_intervals.rb" "$mri" "$checker" \
  "$dir/roots" "$dir/endpoints.json" "$audit"/number{37,36,30,29} \
  > "$audit/replayed.jsonl" || exit 1
jq -s 'group_by(.site.subject) | map([first.site.subject, length, first.answers])' "$audit/replayed.jsonl"
bundle exec ruby "$tool/number_controls.rb" "$dir/base" \
  "$audit"/number{37,36,30,29}/all/work
```

`number_intervals.rb` は RuboCop の指摘ごとの修正を作り、既定、宣言なしの Lean、`numeric-predicates` だけ、必要な `number:` を加えた場合の順で照合します。履歴の両端と比べるのはパス、ISeq の番号、元の命令区間、対象の名前と値の出所、規則と宣言です。`answers` は修正前、修正後の順で、それぞれ通常の入力と条件を崩した入力の結果を並べます。`revisions` は履歴の最終版で同じ入力を試した結果です。

実行対象はソースの SHA-256 を照合した配布物、その指摘だけを直した版、または照合済みの最終版です。別プロセスで実行し、組み込みを差し替える試行もあります。`number_controls.rb` は組み込みを変えずに、入力を増やして各版の結果を照合します。BigDecimal 4.1.3 のネイティブ拡張が必要です。

各最終版に対し、8 宣言の部分集合すべてで初版との比較をやり直します。`number_subsets.rb` は CLI と同じオプション解析と比較器を使います。修正案の再生成と Git コミットは行いません。

```sh
for n in 37 36 30 29; do
  bundle exec ruby "$tool/number_subsets.rb" "$checker" "$audit/number37" "$audit/number$n" \
    > "$audit/subsets-$n.jsonl" || exit 1
  jq -s '[length, (map(select(.matched_by)) | length),
          (group_by(.enabled) | map(select(all(.matched_by))) | length)]' "$audit/subsets-$n.jsonl"
done
```

表示するのは 7 ファイルと 256 通りの組の数、比較が通った組の数、7 ファイルとも通った設定の数です。

履歴の作成と検証で宣言を変えたときは、次の手順で CLI の終了コードと説明も確認できます。4 種類の履歴に 4 種類の宣言を使い、コミットと検証の形式をそれぞれ 2 通り試します。64 回の内訳は成功 36 回、必要な宣言が足りず保留 28 回です。

```sh
bash "$tool/check_number_policies.sh" "$audit" "$checker" "$audit/policies" > "$audit/policies.log" || exit 1
awk '{ print $2 }' "$audit/policies.log" | sort | uniq -c
```

次は 29 宣言で直し終えたところから、`number:%` と残る 7 個を加える順を入れ替えます。各段階で `numeric-predicates` とその段階の名前だけを渡します。対象は `Style/NumericPredicate` と、その結果に残る括弧を整理する `Style/RedundantParentheses` です。2 通りの順序と一度で直す場合を比べ、最終版のコードと証明が一致することを調べます。

```sh
bash "$tool/check_number_order.sh" "$audit" "$checker" "$audit/order"
```

最後に 29 宣言で全配布物の履歴を作り、7 ファイルだけの履歴、37 宣言での全配布物の履歴と両端の証明を照合します。

```sh
whole="$audit/whole29"
bash "$tool/check_pristine.sh" "--joined=$mri" "$checker" "$whole" 2 "$audit/29.used" || exit 1
jq -es '.[0].explanation == (.[1].explanation + .[2].explanation)' \
  "$whole/endpoints.json" "$dir/endpoints.json" "$audit/number29/endpoints.json"
bundle exec ruby "$tool/pristine_intervals.rb" "$whole/cop" "$checker" "$audit/29.used" \
  > "$audit/intervals.jsonl"
```

作成時の各判定も照合できます。`$dir` と `$whole` に含まれる `decision` を、上の 7 ファイルとそれ以外に分けます。7 ファイルは同じ宣言を使った単独の実験と、それ以外は 29 宣言と 37 宣言の間で比べます。

```sh
for n in 37 29; do
  project="$dir"
  if [ "$n" = 29 ]; then project="$whole"; fi
  for mode in cop all; do
    jq -cS 'select(.event=="decision")' "$project/$mode/create.jsonl" > "$audit/$n-$mode.decisions"
  done
  cmp "$audit/$n-cop.decisions" "$audit/$n-all.decisions" || exit 1
  jq -cS 'select(.event=="decision")' "$audit/number$n/cop/create.jsonl" > "$audit/$n-small"
  for where in inside outside; do
    jq -cS --slurpfile small "$audit/number$n/endpoints.json" --arg scope "$where" '
      .path as $path |
      select(($small[0].explanation | has($path)) == ($scope=="inside"))' \
      "$audit/$n-cop.decisions" > "$audit/$n-$where"
  done
  cmp "$audit/$n-inside" "$audit/$n-small" || exit 1
done
cmp "$audit/37-outside" "$audit/29-outside"
```

#### 同じ初期指摘を 1 件ずつ検査する

[宣言を減らした履歴の再検査](#宣言を減らした履歴を再検査する)で作った 3 組の入力を再利用します。指摘ごとのハッシュと宣言なしの比較結果、判定が変わった場所と上の `replayed.jsonl` を照合します。

```sh
for sample in library discovery validation; do
  input="$out/$sample/input.jsonl"
  if [ "$sample" = library ]; then input="$out/unsafe.jsonl"; fi
  for n in 37 36 30 29; do
    bundle exec ruby "$tool/snapshot.rb" record "$sample" "$checker" "$audit/$n.used" "$input" \
      > "$audit/$sample-$n.record" || exit 1
    jq -s 'map(select(.id)) |
      [length, (map(select(.plain.status=="matched"))|length),
               (map(select(.declared.status=="matched"))|length)]' "$audit/$sample-$n.record"
  done
done

jq -cs 'map(select(.id)) | group_by(.id)[] |
   if length!=4 or (unique_by(del(.declared)) | length)!=1 then error("input mismatch")
   elif (unique_by(.declared)|length)>1 then
     .[0] | [.id,.before,.after,.declared.proof.sites]
   else empty end' "$audit"/{library,discovery,validation}-{37,36,30,29}.record \
  > "$audit/differences"
jq -cs 'sort_by(.id)[] | [.id,.before,.after,[.site]]' "$audit/replayed.jsonl" > "$audit/expected"
cmp "$audit/expected" "$audit/differences"
```

#### 数値比較だけを直す

`$audit/number37/base` から毎回コピーを取り、作成時と検証時に同じ宣言を渡します。結果は 2、16、13、27 か所の順です。最後の `--preview` では別の 8 個も仮に許した場合を表示します。

```sh
(
  set -eu
  root=$PWD
  export BUNDLE_GEMFILE="$root/Gemfile"
  q=(bundle exec ruby -I"$root/lib" "$root/exe/queneau" -j2 --explain
     "--lean=$checker" --sources=iseq,flow,guards)
  for mode in predicates percent rest names more; do
    dest="$audit/only-$mode"
    cp -R "$audit/number37/base" "$dest"
    case "$mode" in
      predicates) terms=numeric-predicates ;;
      percent) terms=numeric-predicates,number:% ;;
      rest) terms=$(grep -E '^(number:|numeric-predicates$)' "$audit/36.used" | paste -sd, -) ;;
      names|more) terms=$(grep -E '^(number:|numeric-predicates$)' "$audit/37.used" | paste -sd, -) ;;
    esac
    (
      cd "$dest"
      git init -q --object-format=sha1 -b main
      git config core.hooksPath .git/local-hooks
      git config user.name Fixture
      git config user.email fixture@example.invalid
      git config commit.gpgsign false
      git add -f -- .
      git commit -qm distribution
      if [ "$mode" = more ]; then
        extra=number:x,number:y,number:exponent,number:r,number:value,number:offset,number:mod,number:prec
        "${q[@]}" "--assume=$terms,$extra" --only Style/NumericPredicate --preview |
          jq 'select(.event=="step") | [.explanation[][].proof.sites[].subject] |
              group_by(.) | map([first,length])'
        exit
      fi
      "${q[@]}" "--assume=$terms" --only Style/NumericPredicate --commit=all > "$dest.create"
      "${q[@]}" "--assume=$terms" --verify=all HEAD^..HEAD > "$dest.verify"
      jq -cS 'select(.event=="complete") | .explanation' "$dest.create" > "$dest.made"
      jq -cS .explanation "$dest.verify" > "$dest.checked"
      cmp "$dest.made" "$dest.checked"
      jq '[.[][].proof.sites[]] | length' "$dest.checked"
    )
  done
)
```

`number:x` などの追加がほかのファイルにも及ぶかを調べる場合は、全配布物の初期指摘から同じ Cop のものを選びます。

```sh
jq -c 'select(.cop=="Style/NumericPredicate")' "$out/unsafe.jsonl" \
  "$out"/{discovery,validation}/input.jsonl > "$audit/142.jsonl"
grep -E '^(number:|numeric-predicates$)' "$audit/37.used" > "$audit/9.used"
printf 'number:%s\n' x y exponent r value offset mod prec > "$audit/add"
cat "$audit/9.used" "$audit/add" > "$audit/17.used"
cat "$audit/37.used" "$audit/add" > "$audit/45.used"
for n in 9 17 37 45; do
  bundle exec ruby "$tool/snapshot.rb" record numeric-combined "$checker" \
    "$audit/$n.used" "$audit/142.jsonl" > "$audit/more-$n.record" || exit 1
  jq -s 'map(select(.declared.status=="matched")) | length' "$audit/more-$n.record"
done
jq -s 'map(select(.id)) | group_by(.id)[] |
  select(.[0].declared.status=="held" and .[1].declared.status=="matched") |
  [.[0].id,.[0].location,.[1].declared.proof.assume]' "$audit"/more-{9,17}.record
```

#### 配布時のテストを実行する

テスト本体は `mri` のものを使い、読み込んだ 4 ファイルの場所を確認します。

```sh
for version in base 37 36 30 29; do
  src="$audit/number$version/all/work"
  if [ "$version" = base ]; then src="$dir/base"; fi
  stage="$audit/test-$version"
  mkdir "$stage"
  cp "$src"/lib/{ipaddr,resolv,shellwords,time}.rb "$stage/"
  (
    cd "$stage" || exit 1
    cat > preload.rb <<'RUBY'
%w[ipaddr resolv shellwords time].each do |name|
  require name
  raise name unless $LOADED_FEATURES.include?(File.realpath("#{name}.rb"))
end
RUBY
    TZ=UTC ruby --disable-gems -I"$PWD" -r./preload "$mri/test/runner.rb" \
      --ruby "$(command -v ruby)" --color=never --tty=no --seed 12345 \
      test_ipaddr.rb test_shellwords.rb test_time.rb resolv/test_svcb_https.rb
  ) || exit 1
done
```

### ファイルごとに数値の前提を変える

[`%` と `x` のファイル指定を単独で使った結果](../../doc/standalone-numbers.ja.md)と[併用した結果](../../doc/file-numbers.ja.md)を再現します。[数値の前提を変えた 4 通り](#数値の前提を変えて同じ修正を検査する)の `audit`、`dir`、`mri`、`checker`、`tool` と、[数値比較だけを直す場合](#数値比較だけを直す)に作った `142.jsonl` を使います。Bash で実行します。

RuboCop の単独実行と比べる場合は、配布時の 1,808 ファイルを別々にコピーします。`-a` では指摘が残るため終了コードは 1 です。`-A` で直る 144 件のうち `lib/mkmf.rb` の 2 件は Queneau が文字コードの検査で除外します。残る 142 件をパス、行、列で照合します。

```sh
(
  set -euo pipefail
  export BUNDLE_GEMFILE="$PWD/Gemfile"
  jq -r '[.path,.location[]]|@tsv' "$audit/142.jsonl" | LC_ALL=C sort > "$audit/142.tsv"
  for opt in a A; do
    dest="$audit/rubocop-$opt"
    cp -R "$dir/base" "$dest"
    code=0
    (cd "$dest" && bundle exec rubocop "-$opt" --only Style/NumericPredicate \
      --no-parallel --cache false --format json) > "$dest.json" || code=$?
    if [ "$opt" = a ]; then test "$code" = 1; else test "$code" = 0; fi
    jq -e --arg opt "$opt" '.summary.offense_count==144 and
      all(.files[].offenses[]; .cop_name=="Style/NumericPredicate" and .corrected==($opt=="A"))' \
      "$dest.json"
    jq -r '.files[] | .path as $path | .offenses[] |
      [$path,.location.start_line,.location.start_column] | @tsv' "$dest.json" | LC_ALL=C sort > "$dest.tsv"
    grep -v '^lib/mkmf\.rb[[:space:]]' "$dest.tsv" | cmp - "$audit/142.tsv"
  done
  cmp "$audit/rubocop-a.tsv" "$audit/rubocop-A.tsv"
)
```

`file_numbers.rb` が指摘 ID、パス、修正前後の SHA-256 を照合し、`numeric-predicates` のみの場合と `number:%,number:x` も加えた場合を比較します。増えた 29 件について、説明に出た名前とファイルの 8 組を特定します。8 組の部分集合すべてについて、`numeric-predicates` と併用したときと単独のときの 2 回、142 件を判定し直します。期待する修正と違ったり、該当する宣言を置き換えた以外の部分で説明が変わったりすると停止します。

```sh
bundle exec ruby "$tool/file_numbers.rb" "$checker" "$audit/142.jsonl" > "$audit/subsets-files.jsonl" || exit 1
jq -es 'if map(.mask) == [range(256)] and all(.pairs==142)
  then [length,(map(.pairs)|add),(map(.matched)|add),(map(.standalone)|add)]
  else error("incomplete subsets") end' "$audit/subsets-files.jsonl"
```

**7 ファイルを全 Cop で直す。** `30-prime` は素数判定だけに `%` を許す 30 宣言です。全ファイルに `%` を許す `30` と区別します。`32-gems` と `39-gems` はさらに BigDecimal の 2 ファイルに `%` を許します。この二つの差は `%` 以外の `number:` 7 個です。

```sh
printf '%s\n' 'file-number:prime-0.1.4/lib/prime.rb:%' > "$audit/prime"
printf '%s\n' 'file-number:bigdecimal-4.1.3/lib/bigdecimal.rb:%' \
  'file-number:bigdecimal-4.1.3/lib/bigdecimal/math.rb:%' > "$audit/decimal"
cat "$audit/29.used" "$audit/prime" > "$audit/30-prime.used"
cat "$audit/30-prime.used" "$audit/decimal" > "$audit/32-gems.used"
cat "$audit/36.used" "$audit/prime" "$audit/decimal" > "$audit/39-gems.used"

for n in 30-prime 32-gems 39-gems; do
  run="$audit/number$n"
  bash "$tool/check_pristine.sh" "--number-sites=$dir/base" "$checker" "$run" 2 "$audit/$n.used" || exit 1
  jq '[.tree,.all,(.counts | map(.steps) | add),(.counts | map(.versions) | add)]' "$run/endpoints.json"
  bundle exec ruby "$tool/verify_groups.rb" --withhold "$run" "$checker" > "$run/without.jsonl" || exit 1
  jq -s 'group_by(.reduced,.alternate) | map([first.reduced,first.alternate,length])' "$run/without.jsonl"
done

bash "$tool/check_number_policies.sh" "$audit" "$checker" "$audit/seven" --file-numbers \
  > "$audit/seven.log" || exit 1
awk '{ print $2 }' "$audit/seven.log" | sort | uniq -c
```

`--file-numbers` は上記 3 組と元の 4 組を組み合わせて検査します。作成と検証にそれぞれ 7 通りの宣言と 2 種類のモードがあるため、計 196 通りです。必要な宣言がそろえば説明全体の一致を確認します。不足する場合は検証順で最初に宣言が足りなくなる箇所を求め、`ISeq` で保留されたファイルのパスと修正前後の SHA-256 が一致するかを検査します。

[検証前に作る比較用の記録](number_reference.rb)では、該当するパスの `%` の命令区間だけを、検証側の `file-number:` または `number:%` で表します。たとえば `bigdecimal.rb` では `%` にファイル指定を使っても、`int_part` の比較に `numeric-predicates` が要ります。ほかの命令区間に必要な宣言は検証側に指定がなくても残します。実際の検証はコミットの内容から実行し、比較用の記録は渡しません。

**どの修正が残ったかを調べる。** 元の 25 か所と同じ命令区間を追跡し、個別の修正で試した入力を各最終版でもう一度実行します。`number_controls.rb` は組み込みを変更せずに実行します。

```sh
versions=("$audit"/number{37,36,30,29,30-prime,32-gems,39-gems})
bundle exec ruby "$tool/number_intervals.rb" "$mri" "$checker" "$dir/roots" "$dir/endpoints.json" \
  "${versions[@]}" > "$audit/seven.jsonl" || exit 1
jq -es 'length==25 and all(.revisions|length==7)' "$audit/seven.jsonl"
bundle exec ruby "$tool/number_controls.rb" "$dir/base" "${versions[@]/%//all/work}"
```

**履歴の途中を検査する。** 7 ファイルと `.rubocop.yml` からなる入力のツリーを指定します。型情報は使いません。

```sh
for n in 30-prime 32-gems 39-gems; do
  run="$audit/number$n"
  bundle exec ruby -r"$tool/pristine_intervals.rb" - "$run/cop" "$checker" "$audit/$n.used" \
    > "$run/intervals.jsonl" <<'RUBY' || exit 1
audit = CopAudit::PristineIntervals.new(*ARGV, initial_trees: ['e2bbca277580b2e35175c33573189c3c47f72b12'])
summary = audit.run { |row| puts JSON.generate(row) }
warn JSON.generate(summary)
RUBY
done
```

**全配布物をまとめて検査する。** [標準ライブラリと 30 gem の履歴](#標準ライブラリと-30-gem-を一緒に直す)と同じ初版を使います。

```sh
whole="$audit/whole39"
bash "$tool/check_pristine.sh" "--joined=$mri" "$checker" "$whole" 2 "$audit/39-gems.used" || exit 1
bundle exec ruby "$tool/pristine_intervals.rb" "$whole/cop" "$checker" "$audit/39-gems.used" \
  > "$whole/intervals.jsonl" || exit 1
bundle exec ruby "$tool/verify_groups.rb" --withhold "$whole" "$checker" > "$whole/without.jsonl"
```

[計測用 MRI](../../doc/lean-flow.md#照合の再現) を使う場合は、`tool/flow_check` で `lake build flow-check ibf-view experiments.Observation` の後に `ruby mri/file_numbers.rb /path/to/miniruby` を実行します。同じ内容を二つのパスでコンパイルし、MRI の内部記録と照合してから、同じ検査器で入力や宣言を切り替えます。

#### 1 Cop で直した箇所を初期指摘と照合する

`numeric-predicates` だけの場合、素数判定の `%` だけを指定した場合、両方の場合を比較します。まず同じ入力で `number:%` と `number:x` を許可した場合の命令区間を記録します。次に、宣言を絞って配布時のツリーから一括コミットを作ります。実験用のリポジトリの別ブランチを使い、初版を共通にします。

```sh
printf '%s\n' numeric-predicates > "$audit/base.used"
cp "$audit/prime" "$audit/only-prime.used"
cat "$audit/base.used" "$audit/prime" > "$audit/prime.used"
printf '%s\n' numeric-predicates number:% number:x > "$audit/both.used"
bundle exec ruby "$tool/snapshot.rb" record numeric-combined "$checker" \
  "$audit/both.used" "$audit/142.jsonl" > "$audit/both.record" || exit 1
(
  set -eu
  root=$PWD
  export BUNDLE_GEMFILE="$root/Gemfile"
  cp -R "$dir/base" "$audit/one-cop"
  cd "$audit/one-cop"
  git init -q --object-format=sha1 -b main
  git config core.hooksPath .git/local-hooks
  git config user.name Fixture
  git config user.email fixture@example.invalid
  git config commit.gpgsign false
  git add -f -- .
  git commit -qm distribution
  test "$(git rev-parse 'HEAD^{tree}')" = d5164c6e6f1a054e0785b2d07f8af76add6c27dd
  for n in base only-prime prime; do
    q=(bundle exec ruby -I"$root/lib" "$root/exe/queneau" -j2 --explain
       "--lean=$checker" --sources=iseq,flow,guards "--assume=$(paste -sd, "$audit/$n.used")")
    "${q[@]}" --only=Style/NumericPredicate --commit=all --branch "check-$n" > "$audit/$n.made"
    "${q[@]}" --verify=all "main..check-$n" > "$audit/$n.result"
    cmp <(jq -cS 'select(.event=="complete")|.explanation' "$audit/$n.made") \
        <(jq -cS .explanation "$audit/$n.result")
  done
)
```

次の比較では、ファイル、修正前の SHA-256、ISeq の番号、元の命令区間、名前、数値の出所、規則、宣言を照合します。ファイル指定に対応する宣言だけを読み替えます。

```sh
cat > "$audit/commit-sites.jq" <<'JQ'
def key($path;$sha): [$path,$sha,.record,.before,.subject,.numeric_source,.rule,.requires];
$verified[0] as $v | $v.assume as $terms |
[.[] | select(.declared.status=="matched") | . as $r | .declared.proof.sites[] |
  ("file-number:" + $r.path + ":" + .subject) as $term |
  if ($terms | index($term)) and any(.requires[]; startswith("number:")) then
    .requires = [$term]
  else . end |
  select((.requires - $terms)==[]) | key($r.path;$r.before)] as $expected |
[$v.explanation | to_entries[] | .key as $path | .value[] |
  .before as $sha | .proof.sites[] | key($path;$sha)] as $actual |
if ($verified|length)==1 and $v.event=="verified" and $v.mode=="all" and
   ($expected|length)==($expected|unique|length) and
   ($actual|sort)==($expected|sort)
then [($v.paths|length),($actual|length)]
else error("unexpected numeric proof") end
JQ
for n in base only-prime prime; do
  jq -es --slurpfile verified "$audit/$n.result" -f "$audit/commit-sites.jq" \
    "$audit/both.record" || exit 1
done
```

#### 一つのファイルだけを指定して全 Cop を実行する

上で作った `$audit/prime` は Prime の `%` を指定する 1 行だけです。宣言なしの対照と、1 行だけを渡した版を独立に作ります。どちらも [標準ライブラリと 30 gem](#標準ライブラリと-30-gem-を一緒に直す)の入力を使います。

```sh
plain="$audit/whole-plain"
limited="$audit/whole-prime"
bash "$tool/check_pristine.sh" "--joined=$mri" "$checker" "$plain" 2 || exit 1
bash "$tool/check_pristine.sh" "--joined=$mri" "$checker" "$limited" 2 "$audit/prime" || exit 1
bundle exec ruby "$tool/verify_groups.rb" --withhold "$limited" "$checker" > "$limited/without.jsonl" || exit 1
bundle exec ruby "$tool/pristine_intervals.rb" "$limited/cop" "$checker" "$audit/prime" \
  > "$limited/intervals.jsonl" || exit 1
```

`check_pristine.sh` は Cop 別と一括の最終ツリーが等しいこと、作成と検証で説明が等しいことも検査します。次は修正したファイルの内容を比較し、数値の前提を使った箇所を数値比較だけの履歴と照合します。

```sh
(
  set -eu -o pipefail
  path=prime-0.1.4/lib/prime.rb
  for mode in cop all; do
    git -C "$plain/$mode/work" ls-tree -r HEAD > "$plain/$mode/blobs"
    git -C "$limited/$mode/work" ls-tree -r HEAD > "$limited/$mode/blobs"
    for run in "$plain" "$limited"; do
      awk -F '\t' -v p="$path" '$2!=p' "$run/$mode/blobs" > "$run/$mode/rest"
    done
    cmp "$plain/$mode/rest" "$limited/$mode/rest"
    if git diff --no-index -- "$plain/$mode/work/$path" "$limited/$mode/work/$path"; then
      exit 1
    else
      test "$?" = 1
    fi
  done
  jq -e --arg path "$path" --slurpfile one "$audit/only-prime.result" '
    $one[0] as $n |
    .event == "verified" and .mode == "all" and
    .assume == [("file-number:" + $path + ":%")] and $n.assume == .assume and
    $n.paths == [$path] and
    ([.explanation|to_entries[]|select(.value[0].proof.assume|length>0)|.key] == [$path]) and
    .explanation[$path][0].before == $n.explanation[$path][0].before and
    .explanation[$path][0].proof == $n.explanation[$path][0].proof and
    (.explanation[$path][0].proof.sites|length) == 10
  ' "$limited/all/verify.jsonl"
)
```

#### 以前の数値比較の根拠をファイルごとの指定に移す

[以前の 37 宣言](../../doc/timeout-comparison.ja.md#採用数の変化)で通った 48 件を、使っていた根拠別に並べます。元の名前指定に対応する分、戻り値を使った分、戻り値とゼロの左右を入れ替えた分、残る変数の順です。最後の段階は、以前より広く仮定したときの測定です。一つのブロック引数だけに掛かる条件も、同じファイルの同じ名前すべてに及びます。4 段階目では [Matrix の別の引数](../../doc/standalone-numbers.ja.md#matrix-の同じ名前に及んだ例)が 1 件増えることを確認します。

```sh
bundle exec ruby "$tool/snapshot.rb" record numeric-combined "$checker" \
  "$audit/37.used" "$audit/142.jsonl" > "$audit/37.record" || exit 1
jq -r 'select(.declared.status=="matched") | . as $r | .declared.proof.sites[] |
  (if any(.requires[]; startswith("number:")) then 1
   elif .numeric_source.kind=="result" then 2
   elif .order_test and .numeric_source==null then 3
   else 4 end) as $stage |
  [$stage,$r.id,("file-number:" + $r.path + ":" + .subject)] | @tsv' \
  "$audit/37.record" > "$audit/sources.tsv"
for stage in 1 2 3 4; do
  base="$audit/stage$stage"
  awk -F '\t' -v n="$stage" '$1<=n {print $3}' "$audit/sources.tsv" | LC_ALL=C sort -u > "$base.used"
  if [ "$stage" -ge 3 ]; then echo integer-order:length >> "$base.used"; fi
  bundle exec ruby "$tool/snapshot.rb" record numeric-combined "$checker" \
    "$base.used" "$audit/142.jsonl" > "$base.record" || exit 1
  awk -F '\t' -v n="$stage" '$1<=n {print $2}' "$audit/sources.tsv" | LC_ALL=C sort > "$base.expected"
  jq -r 'select(.declared.status=="matched") | .id' "$base.record" | LC_ALL=C sort > "$base.actual"
  if [ "$stage" = 4 ]; then
    echo matrix-0.4.3/lib/matrix.rb:Style/NumericPredicate:25 >> "$base.expected"
    LC_ALL=C sort -o "$base.expected" "$base.expected"
  fi
  cmp "$base.expected" "$base.actual" || exit 1
  wc -l "$base.used" "$base.actual"
done
```

上の一括コミットの例で `base only-prime prime` を `stage1 stage2 stage3 stage4` に替えると同じ設定でコミットを作れます。次の比較では、各行の個別判定をそのまま参照します。命令位置は初版の位置を使います。

```sh
for n in stage1 stage2 stage3 stage4; do
  jq -es --slurpfile verified "$audit/$n.result" -f "$audit/commit-sites.jq" \
    "$audit/$n.record" || exit 1
done
```

`number_observations.rb` を [gem のルート一覧付きで実行](#数値を代入した後の比較を調べる)すると、Matrix 0.4.3 の `Matrix.diagonal`（145 行）と `Vector.zero`（2,014 行）を別々に検査します。`step` は `numeric-predicates`、`declared` は `file-number:matrix-0.4.3/lib/matrix.rb:size` のみの場合です。

```sh
bundle exec ruby "$tool/number_observations.rb" "$mri" "$checker" "$dir/roots" |
  jq -c 'select(.path=="matrix-0.4.3/lib/matrix.rb" and .declared) |
    [.location, .step.status, .declared.proof.sites[0].numeric_source.via, .results]'
```

#### 代入元と代入先の名前を指定し分ける

[代入元をたどった 4 件](../../doc/standalone-numbers.ja.md#代入元と代入先の名前での違い)で、ファイルと名前の指定だけでどこまで選べるかを調べます。上の `37.record`、`142.jsonl` と、[1 Cop の照合](#1-cop-で直した箇所を初期指摘と照合する)に使った `commit-sites.jq` を参照します。個別判定の先頭行には実行したリポジトリの `build.revision` が入ります。作業コピーの異なる記録を比べるときは検査器の `build.checker` と比較設定を照合し、指摘ごとに後続の行を比較します。

```sh
(
  set -euo pipefail
  jq -r 'select(.declared.status=="matched") | . as $row | .declared.proof.sites[] |
    select(.assigned_number) | [$row.path,.subject,
      .assigned_number.stores[0].subject,$row.id] | @tsv' \
    "$audit/37.record" > "$audit/assigned.tsv"
  test "$(wc -l < "$audit/assigned.tsv")" = 4
  awk -F '\t' '{print "file-number:"$1":"$3}' "$audit/assigned.tsv" > "$audit/methods.used"
  awk -F '\t' '{print "file-number:"$1":"$2}' "$audit/assigned.tsv" > "$audit/locals.used"
  for n in methods locals; do
    bundle exec ruby "$tool/snapshot.rb" record numeric-combined "$checker" \
      "$audit/$n.used" "$audit/142.jsonl" > "$audit/$n.record"
    jq -c 'select(.declared.status=="matched") | . as $row | .declared.proof.sites[] |
      [$row.id,.record,.subject,.numeric_source.via,.assigned_number]' "$audit/$n.record"
  done
)
```

[一括コミットの手順](#1-cop-で直した箇所を初期指摘と照合する)で作った `$audit/one-cop` の `main` を初版に使います。新しいブランチで作った結果と個別の判定を照合すると、`methods` は 1 ファイルで 2 件、`locals` は 4 ファイルで 5 件です。

```sh
(
  set -euo pipefail
  root=$PWD
  export BUNDLE_GEMFILE="$root/Gemfile"
  cd "$audit/one-cop"
  test "$(git rev-parse 'HEAD^{tree}')" = d5164c6e6f1a054e0785b2d07f8af76add6c27dd
  for n in methods locals; do
    q=(bundle exec ruby -I"$root/lib" "$root/exe/queneau" -j2 --explain
       "--lean=$checker" --sources=iseq,flow,guards "--assume=$(paste -sd, "$audit/$n.used")")
    "${q[@]}" --only=Style/NumericPredicate --commit=all --branch "check-$n" > "$audit/$n.made"
    "${q[@]}" --verify=all "main..check-$n" > "$audit/$n.result"
    cmp <(jq -cS 'select(.event=="complete") | .explanation' "$audit/$n.made") \
        <(jq -cS .explanation "$audit/$n.result")
    jq -es --slurpfile verified "$audit/$n.result" -f "$audit/commit-sites.jq" \
      "$audit/$n.record"
  done
  git diff --exit-code check-methods check-locals -- matrix-0.4.3/lib/matrix.rb
)
```

### 別名の定義を切り替えて MRI のテストを実行する

[4 ファイルの実行結果](../../doc/stdlib-observations.ja.md#4-ファイルで別名を一つずつ有効にした結果)を比べる手順です。`mri` は MRI 4.1.0preview2 のソース、`out` は[配布時から修正した履歴](#宣言を外して配布時の版から作り直す)の出力先です。この手順で作った版だけを実行します。オプション解析の補助ファイルは同じ配布物を使います。

```sh
(
  set -eu
  dir=$(mktemp -d)
  cp -R "$mri/lib/optparse" "$dir/"
  cat > "$dir/check.rb" <<'RUBY'
mask = Integer(ENV.fetch('MASK'))
alias $ERROR_INFO $! if mask[0] == 1
alias $LAST_MATCH_INFO $~ if mask[1] == 1
alias $DEFAULT_OUTPUT $> if mask[2] == 1
require 'ipaddr'
require 'optparse'
require 'pp'
require 'shellwords'
def sources
  checks = { ipaddr: IPAddr.instance_method(:to_s), pp: PP.method(:singleline_pp),
             optparse: OptionParser.instance_method(:parse_in_order), shellwords: Shellwords.method(:shellsplit) }
  checks.each do |name, method|
    raise name.to_s unless File.identical?(method.source_location.first, File.join(__dir__, "#{name}.rb"))
  end
  warn "English=#{$LOADED_FEATURES.any? { |f| f.end_with?('/English.rb') }}"
end
sources
at_exit { sources }
if $PROGRAM_NAME == __FILE__
  [-> { IPAddr.new('::ffff:127.0.0.1').to_s }, -> { PP.singleline_pp(:queneau).class },
   -> { OptionParser.new.parse!(%w[--no-such-option]) }, -> { Shellwords.split(%q{"}) }].each do |example|
    p example.call
  rescue NoMethodError => e
    p [e.class, e.name]
  rescue StandardError => e
    p e.class
  end
end
RUBY
  unset RUBYOPT RUBYLIB
  for set in base new no-alias; do
    src="$out/history-library-$set/all/work/lib"
    if [ "$set" = base ]; then src="$mri/lib"; fi
    cp "$src"/{ipaddr,optparse,pp,shellwords}.rb "$dir/"
    for mode in 0 1 2 3 4 5 6 7 english; do
      if [ "$set" != new ] && [ "$mode" != 0 ] && [ "$mode" != english ]; then continue; fi
      echo "$set $mode"
      cmd=(ruby --disable-gems -I "$dir")
      if [ "$mode" = english ]; then
        export MASK=0
        cmd+=(-rEnglish)
      else
        export MASK=$mode
      fi
      "${cmd[@]}" "$dir/check.rb"
      log="$dir/$set-$mode.log"
      result=0
      "${cmd[@]}" -rcheck "$mri/test/runner.rb" --tty=no --color=never \
        --ruby "$(command -v ruby)" --seed 12345 test_ipaddr.rb test_pp.rb optparse test_shellwords.rb \
        > "$log" 2>&1 || result=$?
      echo "exit $result"
      grep -E '^English=|tests, [0-9]+ assertions' "$log"
    done
  done
)
```

`MASK` の下位 3 ビットがそれぞれ `$ERROR_INFO`、`$LAST_MATCH_INFO`、`$DEFAULT_OUTPUT` の定義に対応します。`new 0` は未定義のまま、`new 7` は 3 個を定義、`new english` は `-rEnglish` で起動します。`new` の一部の設定では同梱テストが失敗するので、終了コードと件数を記録して次へ進みます。

### 連結と補間の実行を比べる

[末尾のコピー](../../doc/entry-conditions.ja.md#末尾の文字列をコピーする場合)を含む二つのメソッドについて、配布時の版と修正後の版を比べます。`out` は[宣言を外す手順](#宣言を外して配布時の版から作り直す)の出力先です。`probe` は [計測用 MRI](../../doc/lean-flow.md#照合の再現) をビルドしたディレクトリです。

```sh
(cd tool/flow_check && lake build flow-check site-inventory)
for set in new no-s; do
  dir="$out/history-gems-$set"
  ruby "$tool/string_copy_observations.rb" "$dir"
  laws="$out/fewer"
  if [ "$set" = no-s ]; then laws="$out/history-gems-new/no-s.used"; fi
  bundle exec ruby tool/flow_check/experiments/site_inventory.rb --sources=iseq,flow,guards \
    "$dir/all/work" "$(paste -sd, "$laws")" > "$dir/entries.json"
  jq '[.files[] | select(.conditional)] |
    {files:length, complete:map(select(.file_entry))|length, entries:map(.file_entry.entries)|add,
     copies:[.[].bodies[].entry.claims[]? | select(.copied_suffix)]}' "$dir/entries.json"
done
(cd tool/flow_check && ruby mri/copied_suffix.rb "$probe/miniruby")
```

`string_copy_observations.rb` は Matrix 0.4.3 と BigDecimal 4.1.3 の記録とハッシュが一致する版だけを使います。BigDecimal 4.1.3 をインストールした MRI で、専用命令の有無を変えて、呼び出しを観測しない場合、回数を数える場合、2 回目の `String#+` で例外を投げる場合を比べます。`site_inventory.rb` はソースを実行せず、同じ履歴の入口の条件を集計します。`conditional` があるファイルだけを数え、単純な命令列の一致や別の定理で通ったファイルは除いています。

### GetoptLong で一つの比較を二度直す

[同じ比較に二つの規則を使う検証](../../doc/ordered-predicates.ja.md)の再現手順です。MRI 4.1.0preview2 と一緒に配布された getoptlong 0.2.1 を使います。`--order=DIR` は `Style/YodaCondition` と `Style/NumericPredicate`、`--order-all=DIR` は設定で有効な全 Cop を対象にします。配布物は読み取り専用で使い、初版のファイルと設定の Git ツリーを照合します。

```sh
tool="$PWD/tool/cop_audit"
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
(cd tool/flow_check && lake build flow-check site-inventory)
gems=$(ruby -e 'puts File.dirname(Gem::Specification.find_by_name("getoptlong", "0.2.1").full_gem_path)')
runs=$(mktemp -d)
printf '%s\n' numeric-predicates integer-order:length > "$runs/pair"
printf '%s\n' numeric-predicates program-name-alias integer-order:length > "$runs/three"
bash "$tool/check_pristine.sh" "--order=$gems" "$checker" "$runs/two" 1 "$runs/pair"
bash "$tool/check_pristine.sh" "--order-all=$gems" "$checker" "$runs/all" 1 "$runs/three"
for dir in "$runs/two" "$runs/all"; do
  cmp "$dir/cop/tree" "$dir/all/tree"
  cmp "$dir/cop/ends" "$dir/all/checked"
  jq '.explanation[] | .[0].proof |
      {assume, sites: (.sites | length), combined: [.sites[] | select(.order_test) |
      {record, before, after, order_test, requires}]}' "$dir/endpoints.json"
  bundle exec ruby "$tool/verify_intervals.rb" "$dir" "$checker" > "$dir/intervals.jsonl"
  jq -s 'group_by(.event) | map([.[0].event,length])' "$dir/intervals.jsonl"
done
bundle exec ruby tool/flow_check/experiments/site_inventory.rb \
  --sources=iseq,flow,guards --require-entries "$runs/two/all/work" "$(paste -sd, "$runs/pair")" |
  jq '.files | map_values([.conditional,.file_entry.theorem,.file_entry.entries])'
```

`check_pristine.sh` は別々の初版から 2 種類の Git 履歴を作り、それぞれ `--verify=cop` と `--verify=all` を実行します。`verify_intervals.rb` は Cop 別の履歴から始点と終点を選ぶ全区間を検査します。2 Cop では 3 区間、全 Cop では 105 区間で、初版と最終版を比べると、どちらも `order_test` が 9 か所に出ます。`--order-all` に `"$runs/pair"` を渡すとプログラム名の別名は許可しない設定になります。

配布時のファイルと一括コミット後のファイルで、オプションの解析結果、残った引数、例外、`length` を呼ぶ順序と値を比較する検査は次のとおりです。`getoptlong_observations.rb` は記録した SHA-256 と一致する版だけを子プロセスで読み込みます。`short` の 3 番目は [`index` が `nil` を返す対照例](../../doc/stdlib-observations.ja.md#getoptlong-で長いオプションを省略する)です。この対照例に限り、確認済みの一括コミット後の版で比較をもう一つ置き換えて実行します。

```sh
ruby "$tool/getoptlong_observations.rb" "$runs/two"
ruby "$tool/getoptlong_observations.rb" "$runs/all"
```

### Timeout のゼロ比較を検査する

[`0 > sec` から `sec.negative?` までの検査](../../doc/timeout-comparison.ja.md)を再現します。`mri` は MRI 4.1.0preview2 のソースを展開した絶対パスです。`--timeout` では `Style/YodaCondition` と `Style/NumericPredicate`、`--timeout-all` では設定で有効な全 Cop を試します。どちらも配布時の `lib/timeout.rb` と設定をコピーして、初版のツリーを照合します。

```sh
tool="$PWD/tool/cop_audit"
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
(cd tool/flow_check && lake build flow-check site-inventory)
runs=$(mktemp -d)
printf '%s\n' numeric-predicates integer-order:sec > "$runs/pair"
for kind in timeout timeout-all; do
  dir="$runs/$kind"
  bash "$tool/check_pristine.sh" "--$kind=$mri" "$checker" "$dir" 1 "$runs/pair" || exit 1
  cmp "$dir/cop/tree" "$dir/all/tree"
  cmp "$dir/cop/ends" "$dir/all/checked"
  jq '.explanation["lib/timeout.rb"][0].proof.sites[] | select(.order_test) |
      {record,before,after,requires,numeric_source,order_test}' "$dir/endpoints.json"
  bundle exec ruby "$tool/verify_groups.rb" --withhold "$dir" "$checker" > "$dir/withdraw.jsonl"
  bundle exec ruby "$tool/verify_intervals.rb" "$dir" "$checker" > "$dir/intervals.jsonl"
  jq -s 'group_by(.event) | map([.[0].event,length])' "$dir/intervals.jsonl"
done
bundle exec ruby tool/flow_check/experiments/site_inventory.rb \
  --sources=iseq,flow,guards --require-entries "$runs/timeout/all/work" "$(paste -sd, "$runs/pair")" |
  jq '.files["lib/timeout.rb"].file_entry | {bodies,entries,input_dependent,theorem}'
bundle exec ruby "$tool/timeout_values.rb" "$mri" "$checker"
```

2 Cop で 1 区間、全 Cop で 171 区間です。`withdraw.jsonl` には各宣言を一つ外した結果が出ます。`timeout_values.rb` は 2 Cop の提案と配布時のファイルを別々のプロセスで読み込み、通常の数値と前提を崩した入力で結果を比較します。

[計測用 MRI](../../doc/lean-flow.md#照合の再現)の `miniruby` がある場合は、同じファイルの IBF と実行中の位置を照合できます。`probe` はそのビルドディレクトリの絶対パスです。割り込みを入れる試験にはスケジューラーを固定した実行を使います。

```sh
(cd tool/flow_check && ruby mri/timeout_probe.rb "$probe/miniruby")
```

### pp.rb と optparse.rb の一括検証

[多重代入と別のメソッドを組み合わせた結果](../../doc/mixed-frames.ja.md)の再現手順です。`mri` は MRI 4.1.0preview2 のソースを展開した絶対パスです。

```sh
tool="$PWD/tool/cop_audit"
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
(cd tool/flow_check && lake build flow-check site-inventory)
runs=$(mktemp -d)
bash "$tool/check_composed.sh" "--moves=$mri" "$checker" "$runs/moves" 2
pair="$runs/moves/both"
jq '.explanation | map_values(.[0].proof |
  {assume, sites: [.sites[] | {record, before, after, producer, parent, nextWrite, requires}]})' \
  "$pair/endpoints.json"
bundle exec ruby tool/flow_check/experiments/site_inventory.rb \
  --sources=iseq,flow,guards --require-entries "$pair/all/work" "$(paste -sd, "$runs/moves/laws")" |
  jq '.files | map_values([.conditional,.file_entry.theorem,.file_entry.entries])'
```

[`check_composed.sh`](check_composed.sh) は、配布時の 2 ファイルと固定の `.rubocop.yml` のツリーを確認します。`Style/NumericPredicate`、`Style/ParallelAssignment`、`Style/SpecialGlobalVars` を対象に、Cop 別と一括の履歴を作ります。Cop 別の履歴で始点と終点を選ぶ全 6 区間を `intervals.jsonl` に記録します。適用順を反転した版や、`--explain` を付けずに作った版とも比較します。読み出し元や書き込み先などを 1 か所変えた 7 通りと、宣言を一つずつ外した 2 通りは保留を期待します。

ここで使う 2 宣言は `numeric-predicates` と `global-alias:$>:$DEFAULT_OUTPUT` です。後者を指定しても `English` は読み込まれません。[宣言が成立しない環境での実行結果](../../doc/stdlib-observations.ja.md#一括で検証した版と-english-の読み込み)も記録しています。

[`check_pristine.sh`](check_pristine.sh) の `--moves=DIR` は同じ 3 Cop、`--moves-all=DIR` は設定で有効な全 Cop を対象にします。`DIR/lib` に片方しかない場合は、そのファイルだけで履歴を作ります。両方がある場合に数値比較の宣言だけを使う例です。

```sh
printf '%s\n' numeric-predicates > "$runs/numeric"
bash "$tool/check_pristine.sh" "--moves-all=$mri" "$checker" "$runs/numbers" 1 "$runs/numeric"
cmp "$runs/numbers/cop/tree" "$runs/numbers/all/tree"
cmp "$runs/numbers/cop/ends" "$runs/numbers/all/checked"
```

[59 宣言のファイル](#宣言を減らした履歴を再検査する)を `"$out/fewer"` とします。別名を許す宣言のうち `global-alias:` の 3 個を外した場合も、元の入力から履歴を作ります。

```sh
bash "$tool/check_pristine.sh" "--moves-all=$mri" "$checker" "$runs/with59" 1 "$out/fewer"
grep -v '^global-alias:' "$out/fewer" > "$runs/without-english"
bash "$tool/check_pristine.sh" "--moves-all=$mri" "$checker" "$runs/with56" 1 "$runs/without-english"
jq '.explanation | map_values(.[0] | [.matched_by, .proof.assume])' "$runs/with59/endpoints.json"
```

親子の検証で使った宣言をファイルごとにまとめ、一括で使った宣言と比べます。全ファイルをまとめた 11 個だけで初版から作り直すと、コミット ID は変わりますが、同じ最終ツリーと同じ証明を再現できます。

```sh
pair59="$runs/with59"
jq -es --slurpfile final "$pair59/all/checked" '
  def terms: [.[] | .proof.assume[]?] | unique;
  ($final[0] | map_values(terms)) as $used |
  ([.[] | .explanation | to_entries[]] | group_by(.key) |
    map({key: .[0].key, value: ([.[].value[]] | terms)}) | from_entries) == $used
' "$pair59/cop/verify.jsonl"
jq -r '[.[][] | .proof.assume[]?] | unique[]' "$pair59/all/checked" > "$runs/used"
grep -Fxf "$runs/used" "$out/fewer" > "$runs/used-ordered"
test "$(wc -l < "$runs/used-ordered")" -eq 11
bash "$tool/check_pristine.sh" "--moves-all=$mri" "$checker" "$runs/with11" 1 "$runs/used-ordered"
cmp "$pair59/all/tree" "$runs/with11/all/tree"
cmp "$pair59/all/checked" "$runs/with11/all/checked"
cmp "$pair59/cop/checked" "$runs/with11/cop/checked"
```

[`verify_intervals.rb`](verify_intervals.rb) は `cop/work` の直線状の履歴から、始点と終点のすべての組を取り出します。親子の並びと判定を `cop/verify.jsonl` と照合し、同じ条件で `--verify=all` を実行します。`first` と `last` は初版を 0 とするコミット番号です。3 Cop の例は 6 区間、59 宣言の例は 2,415 区間あります。

```sh
jq -r '[.first,.last,.event] | @tsv' "$runs/moves/intervals.jsonl"
bundle exec ruby "$tool/verify_intervals.rb" "$runs/with59" "$checker" > "$runs/long.jsonl"
jq -r .event "$runs/long.jsonl" | sort | uniq -c
```

#### 数値の前提を arity に限定する

`optparse.rb` で `cb.arity` を読む比較にだけ数値の前提が現れることを、[ファイル指定を単独で使った版](../../doc/standalone-numbers.ja.md#pprb-と-optparserb-の修正で使う場合)で調べます。`none` は宣言なし、`one` は数値の前提 1 個のみ、`moves-by-file` は特殊変数の別名を含む 2 個、`moves-all-by-file` は 11 個を使います。`nine` は 11 個から別名の宣言を二つ外したものです。`moves-all-by-file` は各コミットのツリーを `numeric-predicates` を使った履歴と照合します。どの版でも両端の証明をコミットの作成時と検証時で照合します。

```sh
(
  set -euo pipefail
  bash "$tool/check_pristine.sh" "--moves-all=$mri" "$checker" "$runs/none" 2
  small=file-number:lib/optparse.rb:arity
  printf '%s\n' "$small" > "$runs/arity-only"
  bash "$tool/check_pristine.sh" "--moves-all=$mri" "$checker" "$runs/one" 2 "$runs/arity-only"
  cmp "$runs/numbers/all/tree" "$runs/one/all/tree"
  printf '%s\n' "$small" 'global-alias:$>:$DEFAULT_OUTPUT' > "$runs/arity"
  sed "s|^numeric-predicates$|$small|" "$runs/used-ordered" > "$runs/arity-all"
  grep -v '^global-alias:' "$runs/arity-all" > "$runs/arity-nine"
  bash "$tool/check_pristine.sh" "--moves-all=$mri" "$checker" "$runs/nine" 2 "$runs/arity-nine"
  cmp "$runs/nine/all/tree" "$runs/with56/all/tree"
  bundle exec ruby "$tool/verify_groups.rb" --withhold "$runs/nine" "$checker" > "$runs/nine/without.jsonl"
  for mode in moves moves-all; do
    root="$runs/$mode-by-file"
    policy="$runs/arity"
    if test "$mode" = moves-all; then policy="$runs/arity-all"; fi
    bash "$tool/check_pristine.sh" "--$mode=$mri" "$checker" "$root" 2 "$policy"
    jq -e --arg permit "$small" '
      [.explanation[][] | .proof.sites[] | select(.requires|index($permit))] |
      length==1 and .[0].numeric_source.kind=="result" and .[0].subject=="arity" and
      .[0].requires==[$permit]
    ' "$root/endpoints.json"
    bundle exec ruby "$tool/verify_groups.rb" --withhold "$root" "$checker" > "$root/without.jsonl"
    bundle exec ruby "$tool/verify_intervals.rb" "$root" "$checker" > "$root/intervals.jsonl"
    jq -es '[length, all(.event=="verified")]' "$root/intervals.jsonl"
  done
  for mode in cop all; do
    for variant in with11 moves-all-by-file; do
      git -C "$runs/$variant/$mode/work" log --reverse --format=%T > "$runs/$variant/$mode/trees"
    done
    cmp "$runs/with11/$mode/trees" "$runs/moves-all-by-file/$mode/trees"
  done
)
```

#### どの区間で多重代入と別のメソッドの証明を使うか

上の `moves-by-file` と `moves-all-by-file` の履歴を使い、[多重代入の修正を含む区間](../../doc/standalone-histories.ja.md#多重代入と別のメソッドの修正をまとめる)で、両ファイルに `local-write` があり、代入への宣言が増えていないことを調べます。数値比較を含む区間では `arity` への宣言も照合します。番号は初版を 0 としたコミットの順番です。

```sh
for history in moves-by-file moves-all-by-file; do
  if test "$history" = moves-by-file; then move=2; n=3; else move=34; n=69; fi
  jq -es --argjson move "$move" --argjson n "$n" '
    def covers($n): .first < $n and $n <= .last;
    def rows($path):
      .explanation[$path][]?.proof |
      if .kind=="internal" and .assume==null then .paths[]? | .requires=[]
      else .sites[]? end;
    def assignments($path):
      [rows($path) | select(.change=="local-write") | [.record,.requires]];
    def arity:
      [rows("lib/optparse.rb") | select(.subject=="arity") | [.record,.requires]];
    if length==$n*($n+1)/2 and (unique_by([.first,.last])|length)==length and
      all(.[]; .event=="verified" and .mode=="all" and 0<=.first and .first<.last and .last<=$n and
      (if covers($move) then
         assignments("lib/pp.rb")==[[0,[]]] and assignments("lib/optparse.rb")==[[156,[]]]
       else assignments("lib/pp.rb")==[] and assignments("lib/optparse.rb")==[] end) and
      (if covers($move-1) then arity==[[60,["file-number:lib/optparse.rb:arity"]]]
       else arity==[] end))
    then [length, (map(select(covers($move)))|length), (map(select(covers($move-1) and covers($move)))|length)]
    else error("unexpected evidence") end
  ' "$runs/$history/intervals.jsonl" || exit 1
done
```

表示するのは全区間数、多重代入を含む区間数、さらに数値の修正も含む区間数です。3 Cop は `[6,4,2]`、全 Cop は `[2415,1224,1188]` です。

#### 2 ファイルの変更を MRI のテストで確認する

配布時の版と、上で作った 7 種類の一括コミットのファイルを読み込みます。`optparse/ac.rb` などは `require_relative '../optparse'` を使うため、`optparse.rb` の隣に配布時の `optparse` ディレクトリも置きます。テストの前後でメソッドの定義元を照合します。

```sh
probe_dir=$(mktemp -d)
cp -R "$mri/lib/optparse" "$probe_dir/"
cat > "$probe_dir/check_origin.rb" <<'RUBY'
require "pp"
require "optparse"
check = lambda do
  sources = { "pp.rb" => PP.method(:singleline_pp),
              "optparse.rb" => OptionParser.instance_method(:parse_in_order) }
  sources.each do |file, method|
    path = method.source_location.first
    raise "Unexpected #{file} from #{path}" unless File.identical?(path, File.join(__dir__, file))
  end
  warn "English=#{$LOADED_FEATURES.any? { |f| f.end_with?('/English.rb') }}"
end
check.call
at_exit { check.call }
if $PROGRAM_NAME == __FILE__
  [-> { PP.singleline_pp(:queneau).class }, -> { OptionParser.new.parse!(["--no-such-option"]) }].each do |run|
    p run.call
  rescue NoMethodError => e
    p [e.class, e.name]
  rescue StandardError => e
    p e.class
  end
end
RUBY
for version in base none one nine moves-by-file moves-all-by-file with56 with59; do
  lib="$runs/$version/all/work/lib"
  if test "$version" = base; then lib="$mri/lib"; fi
  cp "$lib/"{pp,optparse}.rb "$probe_dir/" || exit 1
  for preload in '' -rEnglish; do
    env -u RUBYOPT -u RUBYLIB ruby --disable-gems -I "$probe_dir" $preload "$probe_dir/check_origin.rb"
    code=0
    env -u RUBYOPT -u RUBYLIB ruby --disable-gems -I "$probe_dir" $preload -rcheck_origin \
      "$mri/test/runner.rb" --color=never --tty=no --ruby "$(command -v ruby)" --seed 12345 \
      test_pp.rb optparse || code=$?
    printf '%s %s exit %s\n' "$version" "$preload" "$code"
  done
done
```

[`English` を読み込まなかった場合](../../doc/stdlib-observations.ja.md#一括で検証した版と-english-の読み込み)、`with59` と `moves-all-by-file` では 63 件が失敗しました。[`moves-by-file`](../../doc/standalone-numbers.ja.md#テストと実行結果) ではテストは通りましたが、出力先を省いた呼び出しで例外になりました。

### time.rb と Matrix の一括検証

[別々のメソッドを直した場合の結果](../../doc/composed-methods.ja.md)を再現します。`mri` は MRI 4.1.0preview2 のソースを展開した場所です。Matrix 0.4.3 をインストールした同じ MRI を使います。

```sh
tool="$PWD/tool/cop_audit"
checker="$PWD/tool/flow_check/.lake/build/bin/flow-check"
(cd tool/flow_check && lake build flow-check)
runs=$(mktemp -d)
fixture="$runs/fixture"
matrix=$(ruby -e 'print Gem::Specification.find_by_name("matrix", "=0.4.3").full_gem_path')
mkdir -p "$fixture/lib" "$fixture/matrix-0.4.3/lib"
cp "$mri/lib/time.rb" "$fixture/lib/"
cp "$matrix/lib/matrix.rb" "$fixture/matrix-0.4.3/lib/"
bash "$tool/check_composed.sh" "$fixture" "$checker" "$runs/pair" 2
jq '.explanation[][] | [.matched_by,.proof.assume,
  (.proof.sites | map([.record,.before,.after,.requires]))]' "$runs/pair/both/endpoints.json"
```

[`check_composed.sh`](check_composed.sh) は 2 ファイルと固定の `.rubocop.yml` の Git ツリーを照合してから、`numeric-predicates` だけで `Style/NumericPredicate` と `Style/RedundantReturn` を実行します。2 通りの順序と一括コミットで最終ツリーと証明を照合します。宣言を外す場合と、作成後に日付の順序などを変える 6 通りは保留を期待します。

`--methods=` は同じ 2 Cop、`--methods-all=` はすべての有効な Cop です。入力ディレクトリに一方のファイルしかない場合はそのファイルだけを対象とします。次の例では `pair/laws` が 1 宣言です。

```sh
bash "$tool/check_pristine.sh" "--methods=$mri" "$checker" "$runs/time" 1 "$runs/pair/laws"
bash "$tool/check_pristine.sh" "--methods-all=$fixture" "$checker" "$runs/full" 2 "$runs/pair/laws"
cmp "$runs/full/cop/tree" "$runs/full/all/tree"
cmp "$runs/full/cop/ends" "$runs/full/all/checked"
```

59 宣言で測るときは、[上の手順](#宣言を減らした履歴を再検査する)で作った `"$out/fewer"` を第 5 引数に使います。

```sh
bash "$tool/check_pristine.sh" "--methods-all=$fixture" "$checker" "$runs/with59" 2 "$out/fewer"
```

[ファイルごとの宣言を確認する実験](../../doc/composed-methods.ja.md#工程-19-の履歴を再検査した結果)では、各履歴の `base` と `cop/work` から、同じパスのファイル 1 個と `.rubocop.yml` を別の Git リポジトリに順にコミットします。次の二つのコマンドで、両端に使った宣言と、親子の比較に使った宣言の和集合をそれぞれ取り出せます。どちらも `--assume` の引数として使えます。

```sh
path=lib/time.rb
jq -r --arg path "$path" '.explanation[$path][0].proof.assume | join(",")' \
  "$runs/with59/endpoints.json"
jq -rs --arg path "$path" '[.[] | .explanation[$path][]? | .proof.assume[]?] | unique | join(",")' \
  "$runs/with59/cop/verify.jsonl"
```

そのリポジトリで `--verify=all HEAD^..HEAD` を実行し、`--explain` で同じ証明が得られるか調べます。宣言の順に合わせて `proof.assume` と `proof.contracts` の並びが変わる場合は、比較前に宣言名で並べます。各宣言を一つずつ外す場合は、[その宣言が必要な項目](../../lib/queneau/lean/assumptions.rb)も外し、リストが空なら `--assume` を省きます。

途中の区間も調べる場合は、[履歴の途中から途中までを検査する](#履歴の途中から途中までを検査する)の `intervals.rb` を使います。引数は Cop 別の作業ツリー、検査器、1 行 1 宣言のファイル、初版を除くコミット数の順です。`full` の 52 コミットでは 1,378 区間です。59 宣言で作った 56 コミットの場合は宣言ファイルと出力先もその履歴に合わせます。

```sh
bundle exec ruby -Ilib "$audit/intervals.rb" "$runs/full/cop/work" "$checker" \
  "$runs/pair/laws" 52 > "$runs/full.jsonl"
jq -es 'if length == 1378 and (unique_by(.i,.j) | length) == 1378
  then group_by(.event) | map([.[0].event, length])
  else error("incomplete history") end' "$runs/full.jsonl"
```

[30 gem 全体で 1 宣言だけを使う実験](../../doc/composed-methods.ja.md#matrix-を含む-30-gem-を-1-宣言で検証する)は、[30 gem の準備](#宣言を減らした履歴を再検査する)と同じ `GEM_PATH` で実行します。

```sh
bash "$tool/check_pristine.sh" --gems-all "$checker" "$runs/gems" 2 "$runs/pair/laws"
jq -c '[.all,.tree,(.explanation | length)]' "$runs/gems/endpoints.json"
```

BigDecimal の 2 Cop には [`plan.ja.md` の例](../../doc/plan.ja.md#二つのメソッドで一括検証を再現する)を使えます。`initial/both.rb` の作成を以下に置き換え、`git add .rubocop.yml both.rb` を `git add .rubocop.yml "$file"`、宣言を `--assume=numeric-predicates,number:%` に変えます。`sample` は [30 gem の履歴](#宣言を減らした履歴を再検査する)で作った `history-gems-new/base` の絶対パスです。

```sh
file=bigdecimal-4.1.3/lib/bigdecimal/math.rb
mkdir -p "initial/$(dirname "$file")"
cp "$sample/$file" "initial/$file"
```

[`number_boundaries.rb`](number_boundaries.rb) の `returns` と `branches` は 717 組に別のメソッドの修正を加えます。`moves` は同じフレームの代入と、親の変数を読むブロックの代入を通して、元の入力を数値比較に渡します。`adjacent` は比較するメソッドの末尾の `return` を同時に省き、両方の変更を実際に実行します。数値比較の観測に使う入力は変えません。`branches` のみ分岐のために `non-false:local:x`、`unobserved-branch-polls` を追加します。

```sh
for mode in single adjacent returns branches moves
do
  bundle exec ruby "$tool/number_boundaries.rb" "$checker" "$mode" > "$runs/$mode.jsonl"
  jq -c '[.id,.status,.differences,
    (.proof.sites // [] | map(select(.rule == 128) | del(.record)))]' \
    "$runs/$mode.jsonl" > "$runs/$mode.numeric"
done
cmp "$runs/single.numeric" "$runs/adjacent.numeric"
cmp "$runs/single.numeric" "$runs/returns.numeric"
cmp "$runs/single.numeric" "$runs/branches.numeric"
cmp "$runs/single.numeric" "$runs/moves.numeric"
```

### 月の繰り上がりと繰り下がり

[履歴の途中](../../doc/composed-methods.ja.md#履歴の途中から検証した場合)の 2 Cop だけを試す例です。上で使った `fixture`、`runs`、`checker` を参照します。初版は `lib/time.rb` と `.rubocop.yml` だけです。別の初版にする場合は、`cp` の行を `git -C "$runs/with59/cop/work" show HEAD~24:lib/time.rb > lib/time.rb` に置き換えます。`with59` は全 Cop、59 宣言で作った 56 コミットの履歴です。

```sh
(
  set -eu
  root=$PWD
  export BUNDLE_GEMFILE="$root/Gemfile"
  mkdir -p "$runs/month/lib"
  cd "$runs/month"
  cp "$fixture/lib/time.rb" lib/
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n' > .rubocop.yml
  git init -q -b main --object-format=sha1
  git config user.name Fixture
  git config user.email fixture@example.invalid
  git config commit.gpgsign false
  git add .rubocop.yml lib/time.rb
  git commit -qm distribution
  q=(bundle exec ruby "$root/exe/queneau" "--lean=$checker" --sources=iseq,flow,guards
     --assume=integer-order:mon --explain)
  "${q[@]}" --commit=all --only=Style/RedundantReturn,Style/YodaCondition > "$runs/month.create"
  "${q[@]}" --verify=all HEAD^..HEAD > "$runs/month.verify"
  cmp <(jq -cS 'select(.event=="complete") | .explanation' "$runs/month.create") \
      <(jq -cS '.explanation' "$runs/month.verify")
)
```

次は `time.rb` の既知の版を別々のプロセスで読み込んで、プライベートメソッドを直接呼ぶ観測です。CLI による証明にはこの実行結果を使いません。

```sh
for file in "$fixture/lib/time.rb" "$runs/month/lib/time.rb"
do
  TZ=UTC ruby -rdate - "$file" <<'RUBY' || exit 1
path = File.realpath(ARGV.fetch(0))
require path
offset = Time.method(:apply_offset)
abort unless File.identical?(offset.source_location.first, path)
inputs = [[0, 1], [86_399, -1], [0, 86_399], [86_399, -86_399], [45_296, 0]]
(Date.new(2000, 1, 1)..Date.new(2399, 12, 31)).each do |date|
  inputs.each do |seconds, delta|
    h, rem = seconds.divmod(3600)
    min, sec = rem.divmod(60)
    args = [date.year, date.month, date.day, h, min, sec]
    utc = Time.utc(*args) - delta
    abort [args, delta].inspect unless offset.call(*args, delta) == [utc.year, utc.mon, utc.day, utc.hour, utc.min, utc.sec]
  end
end
puts path
RUBY
done
```

### 最初に一括検証で止まる変更を探す

`endpoints.json` の `prefixes` は両端で保留になったファイルが対象です。初版を固定し、対象ファイルに変更があったコミットまでの証明を毎回作り直します。`parent` は直前の版との比較で採用した根拠、`matched_by` は初版からその版までの比較で採用した根拠です。保留になった後も最終版まで検査します。

```sh
for sample in library gems
do
  jq -c '.prefixes | to_entries[] |
    (.value | map(.status) | index("held")) as $i |
    [.key,.value[$i].step,.value[$i].cop,.value[$i-1].matched_by,.value[$i].parent]' \
    "$out/history-$sample-new/endpoints.json"
done
```

[`history_bodies.rb`](history_bodies.rb) は対象ファイルの Git オブジェクトから IBF を作り、[`history_bodies.lean`](history_bodies.lean) で変更のある ISeq 番号を照合します。各版の比較には `specialized_instruction: false` を使い、同じ宣言で `Site.readPair` を呼びます。ISeq の個数や照合できたラベルが違えば停止します。検査器の採否には使いません。

```sh
(cd tool/flow_check && lake build site-inventory)
bundle exec ruby "$tool/history_bodies.rb" "$out/history-library-new" "$out/history-gems-new" \
  > "$out/records.jsonl"
jq -c '[.path,.shared,.shared_over_history,.same_union,.same_final_union]' "$out/records.jsonl"
```

`earlier` は初版から保留の直前まで、`added` はその次の親子の間で変更された ISeq です。`shared` はそれらの共通部分、`shared_over_history` は履歴全体で `flow` または `guards` と宣言を使った変更の両方があった ISeq です。`same_union` と `same_final_union` はそれぞれの時点までの変更の和集合と、両端を直接比べて変化した ISeq の集合との一致を調べます。[実測と限界](../../doc/number-validation.ja.md#両端で最初に保留になった箇所)

すでに作った履歴を別の検査器で比較する場合は `--recheck` を使います。`history` は以前の `check_pristine.sh` の出力先、`laws` は当時と同じ宣言ファイルです。変更したすべてのファイルの両端と、以前保留したファイルの途中の版を再検査します。保存した証明は対象の履歴の照合にだけ使います。

```sh
bundle exec ruby "$tool/declared_history.rb" --recheck "$history" "$checker" "$laws" > "$history/new.json"
jq -s '
  .[0].explanation as $old | .[1].explanation | to_entries[] |
  select(.value != $old[.key]) |
  [.key,$old[.key][0].status,.value[0].status,.value[0].proof.assume]' \
  "$history/endpoints.json" "$history/new.json"
```

### 一つの宣言を外して履歴の境界を探す

[`check_history.sh`](#コミット時と履歴の説明を比べる) の `audit` と、上の `checker` を使います。最初の 6、8、9 コミットまでの各区間と最後までの区間を、`number:fraction_digits` を除いた同じ 65 宣言で検査します。比較には `checker` を `initial` に変えた検査器も使えます。過去の検査器を使うコマンドは [工程 19 の作業ツリー](#宣言を減らした履歴を再検査する)で実行します。

```sh
root=$PWD
laws=$(grep -vx 'number:fraction_digits' "$root/tool/cop_audit/stdlib-assumptions.txt" | paste -sd,)
(
  cd "$audit/details-cop" || exit 1
  export BUNDLE_GEMFILE="$root/Gemfile"
  start=$(git rev-list --max-parents=0 HEAD)
  verify_interval() {
    bundle exec ruby "$root/exe/queneau" "--lean=$checker" --sources=iseq,flow,guards \
      "--assume=$laws" -j1 --explain "--verify=$1" "$start..$2"
  }
  verify_interval cop HEAD
  for rev in HEAD~14 HEAD~12 HEAD~11 HEAD
  do
    verify_interval all "$rev" || test "$?" = 2
  done
)
```

[途中から途中までの検査](#履歴の途中から途中までを検査する)で作った `intervals.rb` を使うと、同じ 210 区間で検査器だけを変えた結果と、宣言を一つ外した結果を比べられます。`verification_failed` の `explanation` に出るのは最初に保留したファイルです。[再検査した結果](../../doc/number-validation.ja.md#数値の前提を親子だけで外せた例)

```sh
cp tool/cop_audit/stdlib-assumptions.txt "$audit/terms66"
grep -vx 'number:fraction_digits' "$audit/terms66" > "$audit/terms65"
for version in old new
do
  bin="$initial"
  if [ "$version" = new ]; then bin="$checker"; fi
  for count in 65 66
  do
    report="$audit/$version$count.jsonl"
    bundle exec ruby -Ilib "$audit/intervals.rb" "$audit/details-cop" "$bin" "$audit/terms$count" 20 \
      > "$report" || exit 1
    jq -es 'if length != 210 or (unique_by(.i,.j) | length) != 210
      then error("incomplete history")
      else group_by(.event) | map([.[0].event, length]) end' "$report"
  done
done
jq -sc 'group_by([.i,.j])[] | select(.[0].event != .[1].event) |
  [.[0].i,.[0].j,.[0].event,.[1].event]' "$audit/old65.jsonl" "$audit/new65.jsonl"
```

すでにある履歴の検証と、65 宣言を指定して修正を選ぶところからやり直す場合を分けます。`--after-a` には `check_history.sh` が `rubocop -a` の直後に作った `base` を指定します。2 回とも同じ初版を使い、各実行で `cop` と `all` を独立に試します。

```sh
for version in old new
do
  bin="$initial"
  if [ "$version" = new ]; then bin="$checker"; fi
  dest="$audit/$version-rerun"
  code=0
  bash "$tool/check_pristine.sh" "--after-a=$audit/base" "$bin" "$dest" 1 "$audit/terms65" || code=$?
  test "$code" = 0 || test "$code" = 2
  test "$(cat "$dest/cop/start")" = "$(git -C "$audit/base" rev-parse HEAD)"
  jq -e '[.tip,.tree,.counts,.all,(.prefixes | keys)]' "$dest/endpoints.json"
done
```

### 別の gem で代入と return を調べる

[`frame-gems.txt`](frame-gems.txt) の 30 個の gem を RubyGems の `Gem.path` に置きます。`frame_gems.rb` は Bundler の外で実行します。`frames` は各 `lib/**/*.rb` に対して RuboCop 本体の `Style/GuardClause`、`Style/ParallelAssignment`、`Style/RedundantReturn` を使います。設定は `TargetRubyVersion: 4.1`、`NewCops: enable` の 2 項目です。gem のコードを実行せず、変更案を 1 件ずつ元のファイルに適用します。

```sh
ruby "$tool/frame_gems.rb" > "$out/roots"
mapfile -t roots < "$out/roots"
bundle exec ruby "$tool/file_survey.rb" "$checker" frames "${roots[@]}" > "$out/frames.jsonl"
jq -c '[.id,.before,.after]' "$out/frames.jsonl" | LC_ALL=C sort | sha256sum
bash "$tool/check_pristine.sh" --gems "$checker" "$out/gem-history" 2
bundle exec ruby "$tool/file_survey.rb" "$before" frames "${roots[@]}" > "$out/frames-before.jsonl"
bundle exec ruby "$tool/pristine_sites.rb" --gems "$out/frames-before.jsonl" "$out/frames.jsonl" \
  "$out/gem-history/all/verify.jsonl"
```

46 件のハッシュ一覧は `8a856ece31dab94e262ea4d31cb03df7b504405994b8822799b3c29f0659240a`。検査器を変える場合は出力先も変えます。`--gems` は全ファイルをコピーして、初版の Git ツリーが `c490cd325784909475b44c0c40d3a578ec484ca5` であることを検査します。`--only` は修正案の作成時だけに指定します。

次の追加実験だけは、[固定した 4 ファイル](frame_examples.rb)とその修正版を子プロセスで実行します。配布物の SHA-256 と `-a` の `correction.safe` を検査し、対象の 1 か所だけを直した版でも同じ観測が得られることを確認します。`ast`、`benchmark`、`power_assert`、`resolv-replace` の 4 個を同じディレクトリにインストールした場合の例です。

```sh
bundle exec ruby "$tool/frame_examples.rb" "$checker" "$(ruby -e 'print Gem.dir')/gems"
```

[代入先の読み出しと例外の観測](../../doc/safe-autocorrection.ja.md#配布された-gem-での追加実験)

### 複数の配布物で Navigation の修正案を調べる

`navigation` では名前に `Navigation` を含む Cop だけを使います。検査器は RDoc の例と同じ設定で、各指摘を初期状態のファイル全体に適用します。指定するのは `ruby-4.1.0-preview2/lib` と `ruby-4.1.0-preview2/test`、各 gem の `名前-版/lib` です。パスの末尾 2 要素から ID を作るため配布物ごとに別の名前が必要です。UTF-8 で読めて `&.`、`if`、`unless`、`and`、`&&` のいずれかを含む `*.rb` に絞りました。すべての修正を網羅する調査ではありません。

```sh
bundle exec ruby tool/cop_audit/file_survey.rb "$checker" navigation \
  "$mri/lib" "$mri/test" "$gemdir"/gems/*/lib > navigation.jsonl
jq -c '[.id,.before,.after]' navigation.jsonl | LC_ALL=C sort | sha256sum
```

[工程 8](../../doc/proof-coverage.ja.md#開始位置が終了位置より大きい-ensure) は 405 件、上の SHA-256 が `ba9bf17699f5c8e8a98fede84aecde26e7d29a445c279abf1851ce550f183f4f` です。MRI のほかに指摘のあった配布物は以下のとおりです。

```text
activesupport-8.1.4.1 concurrent-ruby-1.3.8 debug-1.11.1 drb-2.2.3
i18n-1.15.2 irb-1.19.0 logger-1.7.0 minitest-6.1.0 net-imap-0.6.8
net-smtp-0.5.2 parser-3.3.14.0 prism-2.1.0 racc-1.8.1 rack-3.2.9
rake-13.4.2 rbs-4.2.0 rdoc-8.1.0 regexp_parser-2.13.4 reline-0.7.0
repl_type_completor-0.1.18 rexml-3.4.4 rinda-0.2.0 rss-0.3.3
rubocop-ast-1.54.0 ruby-progressbar-1.13.0 test-unit-3.7.9
typeprof-0.33.2 tzinfo-2.0.6
```

## 同じ修正案で外部の根拠を比べる

[型解析の費用](../../doc/evidence-progress.ja.md#型解析の費用)の固定例では、クラス、呼び出し元、RBS の宣言を一時ディレクトリに置きます。[照合したツールの版と入れ方](../../doc/type-evidence.ja.md#どの情報を使うか)に合わせて、測る出典を選べます。

```sh
checker=tool/flow_check/.lake/build/bin/flow-check
for origin in none rbs spinel typeprof; do
  bundle exec ruby tool/cop_audit/type_evidence.rb "$checker" "$origin"
done
```

各行は入力、変更した箇所、RuboCop の各モードの結果、判定に使った条件、起動数と時間を含む JSON です。最後の行で一連の比較の時間と、Linux で測った最大 RSS を確認できます。`none` は外部の解析を使わない場合です。

### 引数のある呼び出し

[仮引数を渡す実験](../../doc/argument-evidence.ja.md)では、同一の Ruby ソース、呼び出し元、署名に対して出典だけを切り替えます。計測するたびに新しいプロセスで検査器を 1 個使います。

```sh
checker=tool/flow_check/.lake/build/bin/flow-check
for origin in none rbs spinel typeprof; do
  bundle exec ruby tool/cop_audit/argument_evidence.rb "$checker" "$origin" > "$origin.jsonl"
  jq -c 'select(.id) | [.id,.modes,.inputs]' "$origin.jsonl" | sha256sum
  jq -sc '[.[] | select(.matched_by) | [.id,.matched_by]]' "$origin.jsonl"
  tail -1 "$origin.jsonl"
done
```

キーワードの実験には `keyword_evidence.rb`、ブロックの実験には `block_evidence.rb` を使います。後者に `--without-block-grants` を付けると、同じ入力で `lookup`、`lookup/1`、`lookup/0/kw/id` だけを許可した結果が得られます。工程 10b の版での再現には `block_evidence.rb` だけをその版の `tool/cop_audit` にコピーし、同じオプションを付けます。

`inputs` は順に、修正前、修正後、呼び出し元、RBS の SHA-256 です。`modes` の両方に現れる組も 1 件です。`prism_guards` は外部の前提を使わずに通った組、`prism_scoped` は指定した出典の前提を使った組です。最後の行の `ms` は一時ディレクトリを用意してから、RuboCop の提案の生成、型の照合、検査器の終了と後片付けまでの実時間です。`peak_rss_kib` は Linux の `/proc` で採取した Ruby 本体と `Process::Waiter` で待つ直接の子プロセスの RSS の合計の最大値です。開始、終了と約 10 ms ごとに測ります。共有ページはプロセスごとに数え、短時間のピークと孫プロセスは取りこぼすことがあります。

### 一つのファイルにある複数の修正

[mixed_evidence.rb](mixed_evidence.rb) は `Lint/RedundantSafeNavigation` の `-a` と `-A` を同じ元コードから実行し、`-A` がファイル内の対象をすべて直したことを確認してから採否を測ります。`none` は型連携なし。`pair` は `rbs:Session#lookup/1/block:non-nil` と `typeprof:Directory#find/0/kw/key:non-nil` を許可します。`extra` では `rbs:Guarded#lookup/1/block:non-nil` も許可します。[観測と判断の境界](../../doc/mixed-evidence.ja.md)

```sh
checker=tool/flow_check/.lake/build/bin/flow-check
out=$(mktemp -d)
for policy in none pair extra; do
  file="$out/$policy.jsonl"
  bundle exec ruby tool/cop_audit/mixed_evidence.rb "$checker" "$policy" > "$file" || exit 1
  jq -c 'select(.id) | [.id,.modes,.inputs]' "$file" | sha256sum
  jq -c 'select(.id) | [.id,.matched_by,.reason,.evidence.internal,
    [.evidence.conditions[]? | [.site.record,.owner,.grant.origin,.reason]]]' "$file"
  tail -1 "$file"
done
bundle exec ruby test/lean_mixed_check.rb
```

同じファイルの複数の修正を合わせて 1 組と数えます。`edits` は置き換えた `&.` の数です。`inputs` の順番は引数の実験と同じです。

通常の CLI は、まとめて直せないファイルでも修正を個別に試します。[mixed_history.rb](mixed_history.rb) は同じ入力で `--stdin` が選ぶ行と、`--commit=cop` と `--commit=all` で実際にコミットできる変更を比べます。各入力を一時リポジトリに置き、二つのコミット方式を同じ初版から別ブランチで試します。作成したコミットが標準出力と異なるときや、対応する `--verify` の説明が違うときは失敗します。

```sh
for policy in none pair extra; do
  file="$out/history-$policy.jsonl"
  bundle exec ruby tool/cop_audit/mixed_history.rb "$checker" "$policy" > "$file" || exit 1
  jq -c '[.id,.input,.selected,.decisions,.commits.cop,.commits.all]' "$file"
done
```

`input` は修正前の Git ツリー、`selected` は変更した行番号、`decisions` は各周の判定と残った修正箇所の数です。`commits` の `unchanged` は変更なし、`held` は選んだ変更をまとめて検証できずブランチを作らなかった場合です。成功時は履歴から再検証した `matched_by` を返します。

工程 10c で再現するには、`2cb7697` の別のチェックアウトに `tool/cop_audit/mixed_evidence.rb` と `tool/cop_audit/mixed_history.rb` を同じパスに置き、その版の Ruby 側のコードと Lean の検査器を使います。`test/lean_mixed_check.rb` は工程 11 の検査器用です。

### 同名メソッドの署名と許可を入れ替える

[mixed_subsets.rb](mixed_subsets.rb) は、同じ名前のメソッドを呼ぶ 3 か所と命令から証明できる 2 か所を一つのファイルに置きます。`-a` では変更がなく、`-A` で 5 か所すべてを直せることを確認してから、空集合を除く 31 通りの変更を試します。3 件の RBS 署名と 3 件の許可を独立に切り替えます。

```sh
bundle exec ruby tool/cop_audit/mixed_subsets.rb tool/flow_check/.lake/build/bin/flow-check
```

期待する採否は、各変更に必要な署名と許可の組を使って別に計算します。採用時は、命令から証明した位置、外部の根拠を使った位置、クラス名、実際に使った許可も照合します。想定と違う組があればその場で停止し、条件を出力します。[測定結果](../../doc/mixed-evidence.ja.md#同じ名前の呼び出しを区別できるか)

### インストールした gem で再検査する

[check_installed.sh](check_installed.sh) は `git archive HEAD` から gem を作り、一時ディレクトリにインストールします。ビルド元との内容の一致と、検査器の入力がすべて含まれることを調べます。RubyGems から依存 gem、RBS と TypeProf が使える環境と、Lean、Bash、Git、jq が必要です。対象の gem 以外はインストールしません。

```sh
XDG_CACHE_HOME=$(mktemp -d) bash tool/cop_audit/check_installed.sh
```

空のキャッシュを指定すると、インストール先のソースから Lean の検査器を組み立てます。実行時は Bundler を外し、同じ `mixed` に対して標準入力、二つのコミット方式、作業ツリーの署名と呼び出し元を変えた状態での履歴検証、許可を一つ外した場合の拒否を調べます。測定用のリポジトリとログは最初に表示したディレクトリに残ります。

別のリポジトリでは、親の変数を使う多重代入と、分岐を含む `return` の削除をまとめます。標準入力と `--commit=all` の結果、`--verify=all` で得た命令位置と根拠を照合します。`Interrupt` を捕捉する範囲が変わる `return` が残ることも確認します。

続いて、`length` の戻り値を代入する箇所と、別々のメソッドで同じ名前のブロック引数を使う 2 か所を含むファイルを試します。代入と許可した一方の引数だけで修正を採用し、許可を外すと検証に失敗することを確かめます。

同じ実行ファイルで、`length` の結果を使う数値比較に別メソッドの `return` の削除と分岐の変更をそれぞれ組み合わせます。作成時と `--verify=all` の証明を照合し、分岐の例では割り込み確認を除く位置が数値比較のメソッドに含まれないことを検査します。

最後に同じソースの `lib/prime.rb` と `other/prime.rb` を使います。一方にだけ `file-number:` を指定して修正し、履歴の説明と照合します。検証時にもう一方のファイル名に替えると保留になることも確認します。
