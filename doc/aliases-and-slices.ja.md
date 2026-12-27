# 別名の読み出しと末尾までの切り出し

[Queneau](../README.ja.md) · [元の 125 件の内訳](after-laws.ja.md) · [実行結果が変わった例](stdlib-observations.ja.md#別名と切り出しの前提が崩れる例) · [例外生成との合成](composition.ja.md)

`rubocop -a` 後の標準ライブラリで、この 3 種類の前提を加えると **5 ファイルの 12 件** を追加で採用できました。既定からなら 118 件から 130 件へ、[独自例外や変数名も宣言した条件](assumption-laws.ja.md#標準ライブラリでの結果)なら 222 件から 234 件に増えます。分母はどちらも Unsafe の候補 347 件です。

```sh
queneau --assume=program-name-alias,hash-key-alias,endless-slice --diff
```

それぞれ単独で指定できます。既定ではどれも使いません。指定した前提は対象ファイルの該当箇所すべてに及びます。

| 指定 | 検査対象 | 実行時に必要な前提 | 追加採用 |
| --- | --- | --- | ---: |
| `program-name-alias` | `$0` と `$PROGRAM_NAME` の読み出しを交換 | 読み出す時点で同じ保存先を参照する | 4 |
| `hash-key-alias` | `h.has_key?(k)` と `h.key?(k)` を交換 | 同じ Hash の実装に解決され、呼び出し名で結果や副作用が変わらない | 3 |
| `endless-slice` | `a[i..-1]` → `a[i..]` | 通常の Array または String に整数の開始位置を使う。範囲の生成に副作用がなく、`[]` は切り出す位置と長さだけを見る | 5 |

[ほかのグローバル変数の別名を指定する場合](global-aliases.ja.md)は、読み出しだけを変更する 12 件も追加で検査できます。グローバル変数への代入や `require "English"` の追加は対象外です。この表の `program-name-alias` だけを選ぶと、`Style/SpecialGlobalVars` 22 件のうち残る 18 件は、`English` が定義する別名を使う 12 件と読み込みも追加する 6 件です。Hash の検査は通常の 1 引数の呼び出しに限り、ブロック、キーワード引数、引数の展開は扱いません。切り出しでは `a[i...-1]` や `a[0..-1]` から `a` への変更は保留します。

## Lean で確認すること

Prism で両方のファイルを `specialized_instruction: false` でコンパイルし、`ISeq#to_binary` を Lean 4 に渡します。検査器に Cop 名は渡しません。

- [命令と定数の参照](../tool/flow_check/SiteProgram.lean)を対応付けます。`i..-1` は実行時に範囲を作る場合と、`2..-1` のようにコンパイル時に凍結済みの Range ができる場合があります。後者は開始位置が即値の整数であることを確認し、終端が `-1` の定数と `nil` の定数に別々の番号を割り当てます。別の場所や配列の中にある Range の変更も区別できます。
- [命令の照合](../tool/flow_check/SiteLaws.lean)では `getglobal` の参照名、`send` のメソッド名、または `[]` に直接渡す範囲の終端を検査します。実行時に作る範囲は開始位置の読み出しや呼び出しを保ち、`putobject -1` と `putnil` の直後に、両側で `newrange 0` と 1 引数の `[]` が続くことを要求します。区間の途中への分岐を拒否し、残りの命令、例外処理表、最大スタック深さなどを照合します。
- [`Site.same_slice`](../tool/flow_check/SiteMeaning.lean) は、任意の長さと整数の開始位置について、両方の範囲から計算する位置と長さ、または範囲外という結果が一致することを示します。負の開始位置、空の配列、末尾ちょうどの開始位置も含みます。[MRI の `rb_range_component_beg_len`](https://github.com/ruby/ruby/blob/30054fe83a/range.c#L1914-L1948) では終端が `nil` なら `-1` として扱います。
- `Site.binary_windows` は、各変更が指定した規則に対応し、各区間の入口でその前提が成り立てば抽象状態の実行結果が一致することを示します。[命令列全体の検査](whole-iseq.ja.md)では、この条件を実行時にその区間に入るたびに要求します。実行時のクラス、別名の付け替え、メソッドの再定義は推論しません。[実際の 3 箇所で前提を外した例](stdlib-observations.ja.md#別名と切り出しの前提が崩れる例)では、例外や戻り値が変わりました。

## 標準ライブラリでの測定

MRI 4.1.0preview2（`30054fe83a`、Prism 2.1.0）、Linux x86_64、RuboCop 1.93.0、Lean 4.24.0 で測定しました。配布物の `lib/*.rb` 35 ファイルのうち、US-ASCII 指定の 3 ファイルを除いた 32 ファイルが集計対象です。

| 指定 | 元の候補から採用 | 個別に保留 | 全 Cop 収束後の Unsafe |
| --- | ---: | ---: | ---: |
| 既定 | 118 / 347（34.0%） | 229 | 229 |
| 既定に上の 3 種類を追加 | 130 / 347（37.5%） | 217 | 217 |
| 4 種類の前提と名前の宣言 | 222 / 347（64.0%） | 125 | 123 |
| 上の条件に 3 種類を追加 | **234 / 347（67.4%）** | **113** | **111** |

[一覧](after-laws.csv)の ID 67–69 は `open-uri.rb`、158–162 は `fileutils.rb`、`optparse.rb`、`resolv.rb`、`rubygems.rb`、167、168、176、177 は `optparse.rb` です。113 件の内訳は ISeq 102 件、コメント 11 件です。収束後の差 2 件は、同じ式に対する[別提案が消えたもの](after-laws.ja.md#125-件と-123-件の関係)です。

222 件を採用したコピーから全 Cop を実行すると、2 周で収束しました。`--commit` の 3 コミットは `--verify` でも `--verify=all` でも通りました。`--commit=all` の 1 コミットも `--verify=all` で通り、最終ツリーは一致しました。`optparse.rb` では別名と切り出しを同時に照合し、`matched_by` が `prism_combined` になります。指定していない前提はこの照合でも使いません。

既定で収束したコピーから名前の宣言と上の 3 種類を一緒に指定した場合は、3 周で同じツリーに収束しました。8 コミットすべてが `--verify` を通り、8 コミット全体の `--verify=all` も通りました。

MRI に同梱された `optparse` と `fileutils` のテストも、12 件の適用前と適用後で実行しました。どちらも 667 テスト、5,085 アサーションが通りました。変更された 5 ファイルのうち 2 ファイルが対象です。Unix ソケットと所有者の変更を制限した環境では、両方で同じ 3 件が失敗したため、この比較は制限を外した環境で実行しました。

## 234 件を 1 コミットで検証

`rubocop -a` が 6,208 件を直し、もう一度実行して修正が 0 件になったところを起点にしました。ここから `queneau --commit=all` を 1 回実行し、別のプロセスで `queneau --verify=all HEAD^..HEAD` を実行しました。**18 ファイルの差分全体が検証を通り、段階ごとに修正した場合と Git のツリーが一致しました。** どちらの検査でも、途中のコミットや修正案を使わずに親と最終版を比較します。

| 対象 | 結果 |
| --- | --- |
| `-a` 直後の Unsafe | 347 件 |
| 採用した Unsafe | 234 件（既定の 118 件、前提と名前による 104 件、別名と切り出しの 12 件） |
| 収束後の Unsafe | 111 件。差の 2 件は同じ式に対する別提案 |
| 変更を採用した Cop | 1 周目に 10、2 周目に Safe の `Layout/CommentIndentation` と `Style/RedundantParentheses`、3 周目に 0 |
| 直接比較で複数の前提を使ったファイル | `fileutils.rb`、`open-uri.rb`、`optparse.rb`、`resolv.rb`、`shellwords.rb`、`time.rb` |
| 計測用リポジトリの最終ツリー | `1ab01d5bdd2a2abc7c2dd7e4961c205ee0acc480` |

234 件は元の Unsafe の指摘を単位にした数です。`--verify=all` が数える単位はファイルで、検証結果の `matched_by` は複数の前提を使った 6 ファイルで `prism_combined` でした。7 種類の前提を 1 種類ずつ、依存する名前の宣言と一緒に外すと、同じコミットの検証は 7 通りすべてで失敗しました。

### 重なった修正と分岐をどう検査するか

`resolv.rb` では例外の作り方と引数の文字列が同時に変わりました。

```ruby
raise ArgumentError.new('IPv4 address with invalid value: ' + arg)
raise ArgumentError, "IPv4 address with invalid value: #{arg}"
```

[命令列の照合](../tool/flow_check/SiteLaws.lean)では、まず引数の連結と補間を `string-concatenation,string:arg` の下で検査します。区間の外から値を取り出さず結果を 1 個積む式だけを、検査済みの引数として外側の `exception-construction` に渡せます。例外クラスやメッセージの本文が変わると保留します。スタックの最大深さは、その本体で実際に使った規則の範囲でのみ差を許します。

`fileutils.rb` は数値判定、切り出しと次の分岐を含みます。

```ruby
s = lstat!
s and s.file?  # 修正後は s&.file?
```

[分岐の検査](../tool/flow_check/SiteGuard.lean)では命令列から局所的な制御フローグラフを作り、`non-false:lstat!` の下で、呼び出し、割り込みの確認、区間を出るときの状態を含めて照合します。分岐先が区間の末尾に合流しない場合や、外から区間の途中に入る経路がある場合は保留します。`string-conversion` もほかの前提と併用できますが、この 234 件には使っていません。

同じファイルではコメント移動によって `module_eval` に渡す `__LINE__` が 3 箇所で 1 行ずつ増えました。既定では通常の ISeq 比較と同様に、修正前の行番号に揃えた組と修正後の行番号に揃えた組を作り、両方で一致を要求します。`--compare=line-numbers` を加えるとこのファイルの検証は失敗します。`--lean` も行番号の一致を要求します。

Lean の証明は検査した各区間について、そこで必要な前提が成り立つ場合のものです。実行時の型や再定義、異なる規則をまたぐプログラム全体の振る舞いまでは証明していません。

## RuboCop の公式 spec での測定

[同じ条件で `-a` と `-A` をかけ直した入力](assumptions.ja.md#rubocop-をかけ直した結果)について、修正前と最終出力の組を数えました。1 組に複数の指摘を含む場合があります。

| モード | 変更された組 | 既定で採用 | 3 種類を指定して採用 |
| --- | ---: | ---: | ---: |
| `-a` | 6,885 | 3,428 | 3,428 |
| `-A` だけで変更 | 3,347 | 92 | 99 |
| `-A` 全体 | 10,232 | 3,520 | 3,527 |

追加の 7 組は `Style/SpecialGlobalVars` が 3 組、`Style/PreferredHashMethods` が 1 組、`Style/SlicingWithRange` が 3 組です。別に保管している [RuboCop 本体](safe-autocorrection.ja.md)と[拡張](extensions.ja.md)の反例と対照例 58 組では判定の変化はありませんでした。

## 再現手順

### 234 件を一括で検査する

`root` は Queneau のディレクトリ、`mri` は MRI 4.1.0preview2 の配布物を展開したディレクトリです。両方とも絶対パスを使います。下の名前の宣言は測定用です。

```sh
export BUNDLE_GEMFILE="$root/Gemfile"
basic='exception-construction,non-false:lstat!,numeric-predicates,string-concatenation'
classes='exception:ResolvError,exception:Config::NXDomain,exception:Config::OtherResolvError,exception:RequestError,exception:DecodeError,exception:EncodeError'
numbers='number:s,number:@addr,number:addr,number:prefixlen,number:i,number:priority,number:b,number:%,number:off,number:seconds,number:fraction_digits'
strings='string:pack,string:s,string:pretty_head,string:arg,string:line'
extra=program-name-alias,hash-key-alias,endless-slice
laws="$basic,$classes,$numbers,$strings,$extra"
audit=$(mktemp -d)
(
  set -e
  mkdir "$audit/repo"
  cd "$audit/repo"
  mkdir lib
  cp "$mri"/lib/*.rb lib/
  printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n' > .rubocop.yml
  git init -q -b main
  git config user.name 'Queneau audit'
  git config user.email 'audit@localhost'
  for pass in 1 2; do
    bundle exec rubocop -a --no-parallel --cache false --format json > "$audit/pass-$pass.json" || test $? -eq 1
  done
  git add .rubocop.yml lib
  git commit -qm input
  bundle exec "$root/exe/queneau" --commit=all -j3 --assume="$laws"
  bundle exec "$root/exe/queneau" --verify=all HEAD^..HEAD -j3 --assume="$laws"
  git rev-parse 'HEAD^{tree}'
  bundle exec rubocop --no-parallel --cache false --format json > "$audit/final.json" || test $? -eq 1
  jq '[.files[] | select(.path | test("/(erb|mkmf|securerandom)\\.rb$") | not)
      | .offenses[] | select(.correction.safe == false)] | length' "$audit/pass-2.json" "$audit/final.json"
)
```

### 別名と切り出しの 12 件だけを追加する

[4 種類の前提の再現手順](assumption-laws.ja.md#再現手順)の `root`、`sample`、`out`、`real.jsonl`、`named.path` を使います。次の例は 229 件の個別検査と、222 件を採用した版から 12 件を 1 コミットで検証する手順です。

```sh
export BUNDLE_GEMFILE="$root/Gemfile"
extra=program-name-alias,hash-key-alias,endless-slice
bundle exec ruby "$root/tool/cop_audit/assumptions.rb" --assume="$extra" \
  "$out/real.jsonl" > "$out/aliases.jsonl"
jq -r .after "$out/aliases.jsonl" | sort | uniq -c

after=$(mktemp -d)
(
  cd "$after" || exit 1
  from=$(cat "$out/named.path")
  cp -R "$from/lib" "$from/.rubocop.yml" .
  git init -q -b main
  git config user.name 'Queneau audit'
  git config user.email 'audit@localhost'
  git add .
  git commit -qm input
  base=$(git rev-parse HEAD)
  bundle exec "$root/exe/queneau" --commit=all -j3 --assume="$extra"
  bundle exec "$root/exe/queneau" --verify=all "$base..HEAD" -j3 --assume="$extra"
  bundle exec rubocop --no-parallel --cache false --format json > "$out/aliases-lint.json" || test $? -eq 1
  jq '[.files[] | select(.path | test("/(erb|mkmf|securerandom)\\.rb$") | not)
      | .offenses[] | select(.correction.safe == false)] | length' "$out/aliases-lint.json"
)
```

Cop ごとに作る場合は `--commit` と `--verify` を使います。既定からの追加だけを測るときは `from=$sample` に替えます。名前の宣言も含めて最初から測るときは `from=$sample` とし、`--assume="$basic,$classes,$numbers,$strings,$extra"` を使います。公式 spec の測定は[再実行手順](../tool/cop_audit/README.md)の `assumptions.rb --replay` に `--assume="$extra"` を追加します。

同梱テストには展開した MRI のソースディレクトリ `mri` と、上の一括コミットで作成したコピーのディレクトリ `after` を使いました。

```sh
for source in "$(cat "$out/named.path")" "$after"; do
  (
    dir=$(mktemp -d)
    cp "$source/lib/optparse.rb" "$source/lib/fileutils.rb" "$dir/"
    cp -R "$mri/lib/optparse" "$dir/"
    cd "$dir" || exit 1
    ruby --disable-gems -I"$dir" -roptparse -rfileutils "$mri/test/runner.rb"       --color=never --tty=no --ruby "$(command -v ruby)" --seed 12345 optparse fileutils
  )
done
```
