# 配布時のコードで何を測るか

[工程 12〜15 の計画](plan.ja.md#工程-12-から-15-の計画) · [工程 11 の検証結果](proof-coverage.ja.md#工程-11-履歴と配布物での再検査)

**`rubocop -a` をかける前のコードから比べる。** これまでの 347 件からは、`-a` が先に書き換えた箇所で Queneau がどう判断するか分からない。型の利用についても、どの修正にどの回答が必要だったかを調べてから、複数の根拠を組み合わせる実装を選ぶ。

以下は MRI 4.1.0preview2、RuboCop 1.93.0、Queneau [38476d9](https://github.com/hanachin/queneau/commit/38476d9fd05dc558116fe7d72898e860ee498796) での予備調査。採用率の測定は工程 12 で行う。

## 配布時の候補

MRI の `lib/*.rb` 35 ファイルのうち、`erb.rb`、`mkmf.rb`、`securerandom.rb` は US-ASCII 指定のため抽出器が除外した。残る 32 ファイルで、同じ初期版に各指摘を一つずつ適用した。

| RuboCop が指摘に付けた `correction_safe` | 指摘数 | ファイル数 |
| --- | ---: | ---: |
| `true` | 2,828 | 32 |
| `false` | 349 | 24 |
| 全体 | 3,177 | 32 |

指摘 ID は 3,177 個。修正前後のファイルの組は 3,175 組だった。`pathname.rb` で二つの Cop が同じ差分を作り、`forwardable.rb` では同じ Cop の二つの指摘が同じ差分を作った。初期候補の属性だけでは、`-a` や `-A` を実行して収束したときの修正数は分からない。`-a` 後の 347 件との差をそのまま採用数に換算できない。

例えば `pp.rb` の 203 行目では `::Delegator === obj` を `obj.is_a?(::Delegator)` に変える。`BasicObject` には `is_a?` がなく、[配布物のテストで例外が出た](stdlib-observations.ja.md#ruby-同梱のテストでの確認)。この指摘と 290、315 行目の計 3 件はすべて `correction_safe` が `true`。元のファイル全体に 1 件ずつ適用すると、既定の Queneau と追加前提なしの `--lean --sources=iseq,flow,guards` はどちらも 3 件を保留した。実行差を確認したのは 203 行目の例。

## 実行差を見つけるための対照例

[ea97271](https://github.com/hanachin/queneau/commit/ea97271b1af98f72362181a9bb744445e405cfc2) で、測定の前に判定の分かれる 2 ファイルを試した。`38476d9` からの変更は文書のみ。[追加調査の入力と出力](stdlib-observations.ja.md#配布時のコードから始めた追加調査)に再現手順がある。

- **`pp.rb`**　最初の指摘を 1 件だけ直したときはテストが通っても、同じ Cop が次に作る修正で読み込みに失敗した。初期候補に加え、収束中に生じた修正と最終版を調べる。ファイルの読み込みに失敗した版はテスト未実行として数える。
- **`optparse.rb`**　多重代入を分けると、変数への代入結果が同じでも `search` が返す値が変わる。1488 行と 1490 行を別々に直すと、登録できなくなるオプションも異なった。両方の修正を含む `-a --only Style/ParallelAssignment` でも再現した。

## 多重代入のどこまでを証明できるか

初期 3,177 件のうち `Style/ParallelAssignment` は `optparse.rb` 13 件、`pp.rb` 1 件、`resolv.rb` 2 件。どれも `correction_safe` が `true` で、既定と追加前提なしの `--lean --sources=iseq,flow,guards` がそれぞれ 16 件すべてを `ISeq` の差で保留した。元のファイルに各指摘を単独で適用した結果である。

最小の検証候補は、同じ MRI 配布物の `tool/test-coverage.rb` 91 行目にある `a, b = base_dir, cur_dir`。35 ファイルの外にあるため別に数える。対象のファイルを実行せず、[抽出器](../tool/cop_audit/initial_offenses.rb)で `Style/ParallelAssignment` の最初の指摘を適用し、両版を `RubyVM::InstructionSequence.compile` でコンパイルした。

| 版 | 変更区間の命令。変数名はオペランドに対応 |
| --- | --- |
| 配布時 | `getlocal_WC_0 base_dir` → `getlocal_WC_0 cur_dir` → `swap` → `setlocal_WC_0 a` → `setlocal_WC_0 b` |
| 修正後 | `getlocal_WC_0 base_dir` → `setlocal_WC_0 a` → `getlocal_WC_0 cur_dir` → `setlocal_WC_0 b` |

両版とも次の命令は `jump`。右辺の 2 番目の変数と最初の書き込み先が違う。読み書きの対象はすべて同じフレームにあり、[Lean の命令の定義](../tool/flow_check/Machine.lean)を使える。修正後は行イベントが増えるため、`--compare=trace-events` を指定した場合も保留することを確かめる。

一方、`lib/optparse.rb:Style/ParallelAssignment:12`（1767 行）の `has_arg, val = eq, rest` は `rest` の読み出しと `val` の書き込みが外側のフレームを参照する。`getlocal_WC_1` と `setlocal_WC_1` を同じフレームの命令として処理できない。1488 行と 1490 行ではさらにブロックの戻り値が変わる。これらは現時点で証明の対象を決めるための材料である。

## 型の回答を使うまで

[Navigation の調査](../tool/cop_audit/README.md#複数の配布物で-navigation-の修正案を調べる)の 405 件を再集計した。MRI の `lib` と `test`、gem の `lib` を含み、対象の Cop と設定も上の調査と異なる。両方に入るソースがあるため件数は足さない。

| 追加前提なしの判定 | 指摘数 | 次に調べること |
| --- | ---: | --- |
| 採用 | 2 | 同じ入力で維持できるか |
| 保留、`unsupported` | 368 | どの命令や制御フローまで扱えば条件が分かるか |
| 保留、読み直しの仮説のみ | 4 | 呼び出しの回数が変わるときに必要な条件 |
| 保留、呼び出しに対する条件あり | 31 | 修正前後で対象を特定し、その性質を確認できるか |

31 件のうち、[Lean の許可条件](../tool/flow_check/Evidence.lean)にある引数の個数と呼び出し形式を満たし得るのは 15 件。14 件は `flags = 16`、2 件は引数を転送した証拠がなく対象外だった。残った 15 件は `lstat!` が 14 件、RDoc の `in_tidylink_label?` が 1 件。後者の条件は真であること。その場合はメソッド冒頭で戻り、書き換えた式に到達しない。**条件が出た件数から、型で採用できる件数は推定できない。**

別に、指摘があった 28 個の gem のインストール先を一つずつプロジェクトのルートにして索引の作成を試した。成功は 0 件。最初に止まった理由は動的ディスパッチまたは refinement が 21 件、module が 4 件、特異メソッド、動的なスーパークラス、規模の上限が各 1 件。これは配布物単位の入力検査で、利用者のプロジェクトや個々の修正での失敗率は測っていない。

## fileutils.rb の 7 件

14 件の `lstat!` は MRI 本体と Bundler 同梱版に同じ形が 7 件ずつある。`-a` 後の 347 件にも本体の 7 件が含まれる。例えば `FileUtils::Entry_#file?` は次のように変わる。

```ruby
s = lstat!
s and s.file?  # 修正前
```

```ruby
s = lstat!
s&.file?       # 修正後
```

`nil` なら両方とも `nil`。`false` なら修正前は `false`、修正後は `NoMethodError` になる。[再定義したときの反例](guard-laws.ja.md)がある。`lstat!` を再度呼び出す [`stat!` の割り込み確認](semantics.ja.md)は別の問題。

`-a` 後の 7 件は測定用の `--assume=non-false:lstat!` だけを加えるとすべて採用した。同じ 35 ファイルで宣言を外し、`--types=rbs` で参照すると 7 件とも `lib/bundled_gems.rb:3: unsupported module` で保留。型解析の起動は 0 回だった。さらに[許可の指定](../lib/queneau/types/options.rb)は `FileUtils::Entry_` のような名前空間を受け付けず、RBS 4.2.0 の `stdlib/fileutils` に `Entry_` や `lstat!` の宣言はなかった。索引を作れるようにするだけでは 7 件の根拠はそろわない。

## 再現手順

リポジトリのルートで `mri` を MRI の展開先に設定する。`initial_offenses.rb` は修正前後の全文を出力するので、ここではハッシュだけ残す。

```sh
set -eo pipefail
export BUNDLE_GEMFILE="$PWD/Gemfile"
tool="$PWD/tool/cop_audit"
work=$(mktemp -d)
mkdir -p "$work/pristine/lib"
cp "$mri"/lib/*.rb "$work/pristine/lib/"
printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n' > "$work/pristine/.rubocop.yml"
(
  cd "$work/pristine"
  bundle exec ruby "$tool/initial_offenses.rb" |
    ruby -rjson -rdigest -ne '
      r = JSON.parse($_)
      r.fetch("versions").map! { |v| Digest::SHA256.hexdigest(v) }
      puts JSON.generate(r)
    ' > "$work/pristine.jsonl"
)
jq -sc 'group_by(.safe) | map([.[0].safe, length, (map(.path) | unique | length)])' "$work/pristine.jsonl"
jq -sc 'group_by(.versions) | map(select(length > 1) | map(.id))' "$work/pristine.jsonl"
jq -c '[.id,.versions[]]' "$work/pristine.jsonl" | LC_ALL=C sort | sha256sum
```

最後のハッシュは `ff94c819b8120c5965f448f57ab8f6c439634d3fa7db4c7d152320a419cfef91`。`pp.rb` の単独判定には同じ抽出器の `versions` の両版を `VerificationPool` に 1 件ずつ渡す。`fileutils.rb` では[従来の固定入力](../tool/cop_audit/README.md#同じ入力で二つの検査器を比較する)の `stdlib/inputs.jsonl` から `lib/fileutils.rb:Style/SafeNavigation:2` 〜 `:8` を使う。作業ディレクトリは `-a` 適用済みの `audit/base`、Git のツリーは `ec37ad9861b2d1080bf618978057e7048badf0f0`。`--lean --sources=iseq,flow,guards --types=rbs` で [型の計測と同じ手順](../tool/cop_audit/type_evidence.rb)で `evidence` と `type_processes` を確認する。

上記の Navigation の手順で作った `navigation.jsonl` を使う。`gemdir` は配布物のインストール先。複数ある場合は `"$gemdir/gems"` と同様に引数を足す。

```sh
jq -sc 'group_by([.status,.proof.status,.proof.conditions != null]) |
  map([.[0].status,.[0].proof.status,(.[0].proof.conditions != null),length])' navigation.jsonl
jq -sc 'map(select(.proof.conditions) | .proof.conditions[].site) |
  group_by([.method,.argc,.flags,.forwarded]) | map([.[0].method,.[0].argc,.[0].flags,.[0].forwarded,length])' navigation.jsonl
bundle exec ruby -r./lib/queneau -r./lib/queneau/types/site - navigation.jsonl "$gemdir/gems" <<'RUBY'
names = File.foreach(ARGV.shift).map { |line| JSON.parse(line).fetch("path").split("/").first }.uniq
results = (names.sort - ["ruby-4.1.0-preview2"]).map do |name|
  root = ARGV.map { |base| File.join(base, name) }.find { |d| File.directory?(d) }
  raise name unless root
  Dir.chdir(root) { Queneau::Types::Project.directory.index }
  "ok"
rescue Queneau::Types::Unavailable => e
  e.message.split(": ").last
end
p results.tally
RUBY
```
