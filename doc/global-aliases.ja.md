# グローバル変数の別名と読み出し

`$!` と `$ERROR_INFO` のように、二つの名前が**読むたびに同じ保存先を指す**と仮定できる場合に、読み出しの名前だけを変える修正を検査します。

```sh
queneau --assume='global-alias:$!:$ERROR_INFO' --diff
```

既定でこの対応を使うことはありません。シェルで `$` が展開されないよう、例では指定全体を単一引用符で囲んでいます。

`program-name-alias` は組を `$0` と `$PROGRAM_NAME` に限定する指定です。`global-alias:$a:$b,global-alias:$b:$c` で `$a` と `$c` の読み出しも相互に検査できます。`$:` は `global-alias:$::$LOAD_PATH`、`$,` は `global-alias:$,:$OFS` と書けます。

## 別名が有効な期間

次の例で、`ruby --disable-gems` のときは `nil`、`ruby --disable-gems -rEnglish` のときは `"example"` を得ました。両方とも `$!.message` は `"example"` です。

```ruby
begin
  raise "example"
rescue RuntimeError
  p $ERROR_INFO&.message
end
```

この違いがあるため、`English` を読み込む前に別名を使えるという仮定は一般には成り立ちません。RuboCop が一緒に提案する `require 'English'` の追加は別の操作です。Queneau が提案を分けて調べる場合、**明示した別名の置換だけが採用され、読み込みの追加が保留されることがあります**。[読み込みの有無で同梱テストの結果が変わった例](stdlib-observations.ja.md#ruby-同梱のテストでの確認)があります。

一度対応が成立しても、後で別名を変更できます。

```ruby
$source = 4
$different = 5
alias $alias_name $source
p [$source, $alias_name]  # [4, 4]
alias $alias_name $different
p [$source, $alias_name]  # [4, 5]
```

この場合、ファイル全体に `global-alias:$source:$alias_name` を適用すると二度目の読み出しで前提が崩れます。未初期化の変数名を含む警告など、どちらの名前を使ったかに依存する観測も前提から外れます。

## Lean 4 が確認すること

1. [`Site.Globals.path`](../tool/flow_check/SiteGlobals.lean) は、前後の命令が参照した別々のシンボルを、指定した組をたどって結べることを示します。大域的にシンボルを置換しないので、例えば `[$!, :$!]` の両方が変わると保留されます。
2. [`Aliases.global`](../tool/flow_check/BodyAliases.lean) は、現在の状態で保存先を求め、同じ保存先に対して同じ読み出し処理が呼ばれることを示します。入れ子の `rescue` で `$!` が変わるなど、時点ごとに値や保存先が異なっても構いません。読み出し処理は状態を変更したり例外を投げたりできます。
3. [`Shared.binary`](../tool/flow_check/BodyGlobals.lean) は、別名の読み出しだけが変わったファイルの各入口からの実行を、共通の保存先を使うモデルで検証します。他の規則を含むときは[ファイル全体の条件](entry-conditions.ja.md)が必要です。現実のプログラムがどの別名を有効にしているかを推論する機能はありません。

命令は `getglobal` に限定します。代入する `setglobal`、`defined?`、`$&` などの `getspecial`、`require` の追加には使いません。[計測用 MRI](../tool/flow_check/mri/globals.rb)では `English` を先に読み込む場合と読み込まない場合について、マッチの成否、入れ子の例外処理、別名の付け替えを含む 152 回の `getglobal` を観測し、各実行結果を確認しました。

## 標準ライブラリでの実測

MRI 4.1.0preview2（`30054fe83a`）、RuboCop 1.93.0、Prism 2.1.0、Lean 4.24.0。`rubocop -a` 後の標準ライブラリ 35 ファイルのうち、対象は 32 ファイルです。`Style/SpecialGlobalVars` の 22 件を 1 件ずつ調べると次の結果になりました。

| 内容 | 採用 | 保留 |
| --- | ---: | ---: |
| `$0` と `$PROGRAM_NAME` | 4 | 0 |
| `$~` と `$LAST_MATCH_INFO` | 4 | 0 |
| `$!` と `$ERROR_INFO` | 7 | 0 |
| `$>` と `$DEFAULT_OUTPUT` | 1 | 0 |
| `require 'English'` の追加を伴う | 0 | 6 |

[前提付きで 242 件を採用した測定](repeated-reads.ja.md#標準ライブラリで強い前提を試す)に上の 3 組を追加し、全 Cop を適用すると、5 周で収束しました。採用は元の Unsafe 347 件中 **254 件** です。12 件の増加は `ipaddr.rb` の 3 件、`optparse.rb` の 7 件、`pp.rb` と `shellwords.rb` の各 1 件です。重複で 2 件の指摘が消え、新たに 1 件出たため、再集計の残りは 92 件でした。

変更された 18 ファイルの `--commit=all` と `--verify=all` に成功しました。3 組を 1 組ずつ外して同じコミットを検証すると、それぞれ `ipaddr.rb`、`optparse.rb`、`pp.rb` で失敗しました。前提付きの 12 ファイルでは、変更された 93 本の ISeq の 137 箇所に対し、条件を列挙できました。ハンドラが変わったため条件を必要とする未変更の親も 3 本あります。

`-A` の候補が無条件に安全である割合を表す数値ではありません。[`false` や `nil` を渡せる例や、読み込みの前提を外した実験](stdlib-observations.ja.md)で、測定に使った条件を満たさない場合を記録しています。

[公式 spec の再実行](../tool/cop_audit/README.md)でも、`program-name-alias` と、同じ MRI の `lib/English.rb` で定義される組のうち両側が `getglobal` となる 20 組だけを指定しました。`--lean --sources=iseq,flow,guards` の `-a` は 6,885 組中 3,404 組で変わらず、`-A` は 10,232 組中 3,500 → 3,504 組でした。増加は `$0` の 3 組と、両側の冒頭に `require 'English'` がある `puts $$` → `puts $PROCESS_ID` の 1 組です。

### 再現手順

[標準ライブラリの一括検査](semantic-coverage.ja.md#再現手順)で実行前の `laws` に[追加の前提 `extra`](repeated-reads.ja.md#標準ライブラリで強い前提を試す)と以下の `aliases` を加え、同じ手順で検査しました。

```sh
aliases='global-alias:$~:$LAST_MATCH_INFO,global-alias:$!:$ERROR_INFO,global-alias:$>:$DEFAULT_OUTPUT'
laws="$laws,$extra,$aliases"
```

入力の Git tree は `ec37ad9861b2d1080bf618978057e7048badf0f0`、出力は `b01b5cb8d8df03a611f122241caf613732bb06ed` です。
