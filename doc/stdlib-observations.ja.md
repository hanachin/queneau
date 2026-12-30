# 標準ライブラリで修正前後の実行結果が異なった例

[保留 125 件の内訳と公理の候補](after-laws.ja.md) · [`rubocop -a` の検証記録](safe-autocorrection.ja.md) · [検証コード](../tool/cop_audit/stdlib_observations.rb)

[配布時のコードから始めた追加調査](#配布時のコードから始めた追加調査)で、`optparse.rb` のオプション登録と `pp.rb` の読み込みを確認しました。[数値の前提を外した 25 件](number-intervals.ja.md)には、年を文字列で返すと `Time.parse` の結果が変わる例があります。どちらも以下の 42 件とは別の集計です。

2026 年 12 月 27 日に MRI 4.1.0preview2（`30054fe83a`、Linux x86_64）、Prism 2.1.0、RuboCop 1.93.0 で調べました。**修正を採用するために必要な前提を調べる実験**です。通常の使用でどのくらいの頻度で差が生じるかは、この記録からは分かりません。

主な対象は RuboCop が `correction.safe: false` と報告した修正案です。`rubocop -a` と既定の Queneau が収束した版で、指摘ごとに RuboCop の Corrector が作るファイルを取り出し、前後を別々のプロセスで読み込みました。`-A` が一括で行う修正を分割すると、途中の版だけで結果が異なる場合があります。その場合は一括適用も調べています。`-a` の観測は末尾に分けました。

[一覧](after-laws.csv)の ID で選んだ 42 件のうち、41 件で記載の入力に対する出力、例外、状態のいずれかが変わりました。差が出そうな例を選び、通常の入力に加えて、型の制約を外した入力や内部 API も使っています。1 件は `nil` の対照例です。

## raise が正常に戻る場合

以下は上の 42 件と別に、[233 件の測定](semantic-coverage.ja.md)で使った修正前後の `lib/ipaddr.rb` を同じ環境で比べた例です。`Style/NumericPredicate` による `prefixlen < 0` から `prefixlen.negative?` への変更を含みます。`number:prefixlen` と宣言しても、すべての実行で実際に数値になるとは限りません。

```ruby
# ruby example.rb /path/to/lib/ipaddr.rb
require File.expand_path(ARGV.fetch(0))
ip = IPAddr.new("127.0.0.1")
def ip.raise(*) = nil

begin
  ip.send(:mask!, "01")
rescue NoMethodError => e
  p [e.receiver, e.name]
end
```

| 実行条件 | 修正前 | 修正後 |
| --- | --- | --- |
| 上のコード | `[nil, :<]` | `[nil, :negative?]` |
| `def ip.raise(*) = nil` の行を除く | `IPAddr::InvalidPrefixError` | `IPAddr::InvalidPrefixError` |

この入力では先頭のゼロを検出して `raise` を呼びます。正常に戻るようにした場合は `prefixlen` が未代入のまま比較に進みます。`mask!` は内部メソッドです。[代入をたどる検査](whole-iseq.ja.md#数値の条件をどこまで入口に戻せるか)では、代入を通らずに合流できる経路で例外が起きることを別の条件として記録します。

## 例外クラスの `exception` を上書きした場合

`Style/RaiseArgs` は調べたバージョンでは `Safe: false` です。`-A` で提案される形を比べました。クラスの `exception` を別に定義すると、作る例外と初期化の副作用がともに変わり得ます。

```ruby
class Problem < StandardError
  def initialize(*args)
    puts 'initialize'
    super
  end

  def self.exception(*)
    RuntimeError.new('another exception')
  end
end

raise Problem.new('bad') # initialize が出力され、Problem が発生
raise Problem, 'bad'     # 別に実行すると、出力なしで RuntimeError が発生
```

前者は生成したインスタンスを `raise` に渡します。後者は `raise` がクラスに `exception` を送ります。[再現用のコード](../tool/flow_check/mri/factory_fixtures.rb)では、`Problem` に相当する定数とメッセージの取得までは両方で同じ順に記録されました。この例は [1 引数の `raise` が `to_str` を試す例](guard-laws.ja.md)とは別に、[例外生成に必要な前提](whole-iseq.ja.md#例外クラスの値はどこから来るか)を確認するものです。

## 一緒に適用する必要がある修正

### 分岐の末尾を共有する

`Style/IdenticalConditionalBranches` の対象は `pp.rb` の `MatchData#pretty_print` です。両方の分岐の末尾にある `q.pp self[i]` を、分岐の後に 1 回置く修正です。

```ruby
PP.singleline_pp(/(a)/.match("a"), +"")
```

| 適用した指摘 | 表示 |
| --- | --- |
| なし | `#<MatchData "a" 1:"a">` |
| 687 行だけ（ID 30） | `#<MatchData "a" 1:"a""a">` |
| 695 行だけ（ID 31） | `#<MatchData "a" 1:>` |
| 2 件を一括で適用 | `#<MatchData "a" 1:"a">` |

最初の指摘に分岐の後への挿入が含まれています。もう一方は削除だけです。Queneau が一括の提案を保留してから個々の指摘を試すときにも、検証対象は実際に書き込むファイル全体になります。

### 特殊変数の別名が利用可能になる時点

`Style/SpecialGlobalVars` の 22 件のうち 12 件は、指摘を単独で取り出すと `require 'English'` が含まれません。別名を使う 4 件を新しいプロセスで試しました。

| ID | 対象と入力 | 修正前 | 1 件だけ適用し `English` 未読み込み | 1 件だけ適用し `-rEnglish` を指定 |
| ---: | --- | --- | --- | --- |
| 164 | `IPAddr.new("::ffff:127.0.0.1").to_s` | `"::ffff:127.0.0.1"` | `NoMethodError`（`[]`） | 元と同じ |
| 171 | `OptionParser.new.parse!(["--no-such-option"])` | `OptionParser::InvalidOption` | `NoMethodError`（`set_option`） | 元と同じ |
| 180 | `PP.singleline_pp(1).class` | `IO` | `NoMethodError`（`<<`） | 元と同じ |
| 183 | `Shellwords.split(%q{"})` | `ArgumentError` | `NoMethodError`（`[]`） | 元と同じ |

`$LAST_MATCH_INFO`、`$ERROR_INFO`、`$DEFAULT_OUTPUT` は [English.rb](https://github.com/ruby/ruby/blob/30054fe83a/lib/English.rb) が定義する別名です。未読み込み時の上の例では `nil` を読みます。読み込みの追加を含む指摘も合わせた結果は[同梱テストの記録](#ruby-同梱のテストでの確認)に示します。

### 一括で検証した版と English の読み込み

[工程 21 の一括コミット](mixed-frames.ja.md)で、上の 171 と 180 に相当する呼び出しをもう一度試しました。入力は MRI 4.1.0preview2（`30054fe83a`）の配布時のソースです。各版を新しいプロセスで読み込みました。[配布物のテスト](../tool/cop_audit/distribution_tests.rb)と同じ方法で、`RUBYOPT` と `RUBYLIB` を外し、`--disable-gems` を指定しました。先に対象のファイルを読み込み、絶対パスが `$LOADED_FEATURES` に含まれることを確認してから、`test/runner.rb` を `--seed 12345` で実行しました。

| 版 | `PP.singleline_pp(:queneau)` | `OptionParser.new.parse!(["--missing"])` | `test_pp.rb` の失敗 | `test/optparse` の失敗 |
| --- | --- | --- | ---: | ---: |
| 配布時 | `:queneau` と表示 | `OptionParser::InvalidOption` | 0 / 36 | 0 / 239 |
| 対象 3 Cop、2 宣言 | `NoMethodError`（`<<`） | `OptionParser::InvalidOption` | 0 / 36 | 0 / 239 |
| 全 Cop、59 宣言 | `NoMethodError`（`<<`） | `NoMethodError`（`set_option`） | 0 / 36 | 63 / 239 |
| 全 Cop、`global-alias:` の 3 宣言を外した 56 宣言 | `:queneau` と表示 | `OptionParser::InvalidOption` | 0 / 36 | 0 / 239 |

表は `English` を事前に読み込まなかったときの結果です。全 Cop の 56 宣言のうち、一括の検証で使った 9 個だけを指定しても、初版から同じツリーを作れました。`-rEnglish` を付けると、どの版もこの 2 例は配布時と同じ結果になり、テストの失敗は 0 件でした。`pp.rb` のテストだけでは出力先を省いたときの差を検出できませんでした。

2 ファイルを同じプロセスで先に読み込み、二つのテストをまとめて実行したときも失敗件数は同じでした。全 Cop の 9 宣言の版は `English` の読み込みの有無にかかわらず 275 件、3,140 アサーションが通りました。11 宣言の版は事前に `English` を読み込んだときに全件が通り、読み込まなかったときは 63 件が失敗しました。

[同じテストの再現手順](../tool/cop_audit/README.md#2-ファイルの変更を-mri-のテストで確認する)では、`optparse.rb` のほかに `lib/optparse/` のコピーも使います。これを省いた対照実験では、インストール済みの `optparse/ac.rb` などが `require_relative '../optparse'` で元の `optparse.rb` を読み直しました。275 件すべてが通りましたが、テスト終了時に `OptionParser#parse_in_order` の `source_location` を照合すると検証対象とは別のファイルでした。

59 宣言の版と 56 宣言の版の差は、`$>` を `$DEFAULT_OUTPUT` で読む 1 か所と、`$!` を `$ERROR_INFO` で読む 7 か所です。`$~` の別名を許す宣言は、この 2 ファイルの結果に使いませんでした。59 宣言の版で失敗した 63 件はいずれも、処理中の例外の代わりに `nil` に対して `set_option` を呼びました。

同じ入力で RuboCop 1.93.0 に `-A --only Style/NumericPredicate,Style/ParallelAssignment,Style/SpecialGlobalVars` を渡すと、両ファイルに `require 'English'` が追加されました。Queneau が選んだ版にはこの追加がありません。別名から同じ値を読めると宣言しても、ライブラリを読み込む動作まで等価と判定する根拠にはなりません。Queneau が別名の有効性を実行環境で確かめることもありません。

### 4 ファイルで別名を一つずつ有効にした結果

[工程 22](ordered-predicates.ja.md)では、35 ファイルの配布時の版から全 Cop で一括コミットを作りました。59 宣言で初版と最終版の検証に成功した 32 ファイルのうち、`global-alias:` の宣言を使ったのは次の 4 ファイルでした。4 ファイルを一緒に読み込み、先ほどの 4 種類の呼び出しと MRI 同梱テストを実行しました。2026 年 12 月 29 日、MRI 4.1.0preview2（`30054fe83a`、Linux x86_64）、RuboCop 1.93.0、`TargetRubyVersion: 4.1`、`NewCops: disable` です。

| ファイル | 別名への変更 | `English` を先に読み込まなかった場合 | 同梱テスト |
| --- | --- | --- | --- |
| `ipaddr.rb` | `$~` → `$LAST_MATCH_INFO` が 3 か所 | IPv4 を含む IPv6 アドレスの変換中に `nil.[]` | 44 件中 1 件失敗、10 件エラー |
| `optparse.rb` | `$!` → `$ERROR_INFO` が 7 か所 | 未知のオプションで `nil.set_option` | 239 件中 63 件失敗 |
| `pp.rb` | `$>` → `$DEFAULT_OUTPUT` が 1 か所 | 出力先を省略すると `nil.<<` | 36 件すべて成功 |
| `shellwords.rb` | `$~` → `$LAST_MATCH_INFO` が 1 か所 | 閉じていない引用符で `nil.[]` | 12 件中 3 件失敗 |

4 種類の呼び出しはすべて `NoMethodError` になりました。`-rEnglish` を指定すると、配布時の版と 4 種類の結果が一致し、331 件すべてが成功しました。テストは `--seed 12345` で、種類別に起動した場合と一度に実行した場合で失敗・エラーの内訳が一致しました。テストの前後でメソッドの定義元と `English.rb` の読み込みの有無を確認しました。

続いて、同じ修正済みの版に対し、`English` を読み込まずに次の 3 行を使うかどうかを個別に切り替えました。組み合わせごとに新しいプロセスで実行しました。

```ruby
alias $ERROR_INFO $!
alias $LAST_MATCH_INFO $~
alias $DEFAULT_OUTPUT $>
```

| `$ERROR_INFO` | `$LAST_MATCH_INFO` | 331 件中の失敗 | エラー |
| --- | --- | ---: | ---: |
| なし | なし | 67 | 10 |
| あり | なし | 4 | 10 |
| なし | あり | 63 | 0 |
| あり | あり | 0 | 0 |

`$DEFAULT_OUTPUT` の有無で表の件数は変わりませんでした。**最後の行でも `$DEFAULT_OUTPUT` がなければ `PP.singleline_pp(:queneau)` は例外になります。** 各呼び出しで表の対応する別名を定義した場合に限り、配布時と結果が一致しました。[parallel 1.28.0](global-aliases.ja.md#parallel-で例外を呼び出し元に伝える) では、`$ERROR_INFO` の有無で、例外を呼び出し元に伝えるかどうかまで変わりました。

そこで、親子の証明に現れた 41 個から `global-alias:` を 3 個とも外し、38 個の宣言で配布時の版から直し直しました。59 個で作った版とのコードの差は表の 12 か所だけです。**`English` を読み込まない場合も、読み込む場合も、4 種類の結果が配布時と一致し、331 件のテストすべてが成功しました**（3,971 アサーション）。初版と最終版の検証はどちらの設定でも 32 ファイルすべてで成功しました。

ここで外したのは実行時に成立しなかった前提です。`require 'English'` を追加する提案の採用や、別名が既に有効かどうかの自動判定はしていません。[4 ファイルの再現手順](../tool/cop_audit/README.md#別名の定義を切り替えて-mri-のテストを実行する)

### コールバックの arity が整数を返さない場合

`optparse.rb` の `OptionParser#callback!` では、`Style/NumericPredicate` によって `(arity = cb.arity) < 0` が `(arity = cb.arity).negative?` になります。この修正は上の 3 Cop での `-a` には含まれず、`-A` に含まれます。Queneau では `numeric-predicates` を明示したときに採用しました。[`file-number:lib/optparse.rb:arity` で前提を絞った場合](standalone-numbers.ja.md#pprb-と-optparserb-の修正で使う場合)にも、この比較は採用されました。

通常の `Proc#arity` は整数を返します。次の例では、このコールバックだけ `arity` の戻り値を意図的に変えています。`<` と `>` に応答しても `negative?` には応答しない値です。

```ruby
require "optparse"

class Count
  def <(other) = false
  def >(other) = false
end

callback = ->(value = nil) { p [:callback, value] }
def callback.arity = Count.new

parser = OptionParser.new
parser.on("-x[VAL]", &callback)
parser.parse!(["-x"])
```

配布時の版と多重代入だけを分けた版では `[:callback, nil]` と表示しました。数値比較だけを変更した版と両方を変更した版では、コールバックに入る前に `NoMethodError`（`negative?`）が発生しました。`def callback.arity` を外すと、いずれも `[:callback, nil]` と表示しました。この差は `English` の読み込みには依存しません。

[3 Cop の履歴](../tool/cop_audit/README.md#pprb-と-optparserb-の一括検証)の `moves/both/base/lib` と `moves/both/all/work/lib` には、それぞれ配布時と一括修正後のファイルがあります。上の例を `callback.rb` として `ruby --disable-gems -I "$lib" callback.rb` で実行し、`lib` を切り替えて比較できます。

## 別名と切り出しの前提が崩れる例

[3 種類の前提](aliases-and-slices.ja.md)で採用できた修正から 1 件ずつ選び、前提が成り立たない入力を作りました。いずれも `-A` の候補で、既定では保留します。

| ID | 対象 | 修正前 | 修正後 |
| ---: | --- | --- | --- |
| 168 | `OptionParser#program_name` が `$0` から `$PROGRAM_NAME` を読む形に変わる | `"-e"` | `"renamed"` |
| 67 | `OpenURI.open_uri` が `has_key?(:encoding)` から `key?(:encoding)` に変わる | `ArgumentError` | `TypeError` |
| 160 | `OptionParser::Switch#parse_arg` の `arg[s.length..-1]` が `arg[s.length..]` に変わる | `-1` | `nil` |

ID 168 では `ruby -e` で実行し、`optparse` の読み込み後に `$PROGRAM_NAME` の参照先を変えました。通常は `English` を読み込まなくても両方で同じ値が取れます。

```ruby
$other = "renamed"
alias $PROGRAM_NAME $other
OptionParser.new.program_name
```

ID 67 では Hash の `key?` だけを再定義しました。元のコードは無効なモード `"w"` を検出し、修正後はそれより先に `key?` が例外を送出します。ファイルを開く処理には到達しません。

```ruby
opts = {}
def opts.key?(_k) = raise(TypeError)
OpenURI.open_uri("file:///example", "w", opts)
```

ID 160 では文字列の `[]` を差し替え、内部メソッドが渡した Range の終端を観測しました。組み込みの `String#[]` はどちらでも `"bc"` を返します。開始位置にも条件があり、[独自の `to_int` を持つオブジェクト](guard-laws.ja.md#ほかの修正を保留した理由)では範囲を作る時点で例外の有無が変わります。

```ruby
arg = +"abc"
def arg.[](r) = r.end
OptionParser::Switch.new(/a/).send(:parse_arg, arg) {}.first
```

## 定数を凍結する時点と同一性

`Style/MutableConstant` の 11 件すべてで観測できる差がありました。

| ID | 定数 | 修正前 | 修正後 |
| --- | --- | --- | --- |
| 36、39、40 | `FileUtils::OPT_TABLE`、`OptionParser::ArgumentStyle`、`OptionParser::Officious` | ファイルの読み込み完了 | 読み込み中の代入で `FrozenError` |
| 35 | `Gem::BUNDLED_GEMS::WARNED` | `warning?("csv", specs: {})` が文字列を返す | 書き込み時に `FrozenError` |
| 41 | `Resolv::DNS::RequestID` | `allocate_request_id("example", 53)` が整数を返す | 書き込み時に `FrozenError` |
| 38、42、43、44、45 | `OpenURI::Options`、`Resolv::DNS::Resource::ClassInsensitiveTypes`、`Resolv::MDNS::Addresses`、`UN::VERSION`、`YAML::LOADER_VERSION` | `frozen?` が `false` | `true` |
| 37 | `Forwardable::VERSION` | `[true, false]` | `[true, true]` |

ID 37 には元から代入の直後に `VERSION.freeze` があります。次の観測で、どちらも凍結済みでも参照先の共有に差が出ました。

```ruby
[Forwardable::VERSION.frozen?, Forwardable::VERSION.equal?(-"1.4.0")]
```

## 文字列の内容、エンコーディング、参照

### `+` を補間に変える

`Style/StringConcatenation` は、各項が通常の文字列でも結果のエンコーディングに差が出る場合があります。

| ID | 対象 | 修正前 | 修正後 |
| --- | --- | --- | --- |
| 185、186 | `Gem::BUNDLED_GEMS::LIBDIR` と `ARCHDIR`。このビルドの `RbConfig::CONFIG` のパスに `"/"` を追加 | ASCII-8BIT | UTF-8 |
| 189、190、191 | `IPAddr#reverse`、`ip6_arpa`、`ip6_int`。[入力と式](assumption-laws.ja.md#文字列の連結を補間にする) | US-ASCII | UTF-8 |
| 203 | 下記のバイナリのオプション名。候補の内容は `"--name="` | ASCII-8BIT | UTF-8 |

```ruby
parser = OptionParser.new
sw = parser.define("--name=STR") {}
sw.long[0] = sw.long[0].b
parser.candidate("--name").map { |s| [s, s.encoding.name] }
```

ここではスイッチの内部の名前をバイナリに変えています。`sw + '='` から `"#{sw}="` への変更は Queneau で `--assume=string-concatenation,utf8:sw` を指定すると通ります。この入力は宣言に反します。宣言を名前の一致だけで広げると、このような値も対象に含まれます。

ID 204 の `PP.new(out).object_group(Class.new.new) {}` で `out = +""` とすると、匿名クラスの `name` は `nil` です。`'#<' + nil` は `TypeError` を投げ、補間した版は `out` に `"#<>"` を残しました。

### IPAddr が IPv6 アドレスを解析するときの文字コード

[配布時と `-a` 後の個別比較](unsafe-baseline.ja.md)で、`IPAddr#in6_addr` の 2 件を調べました。上の 42 件とは別の試験です。配布時の式は `$1 + ':'` と `$3 + '0:0'` です。`-a` 後は `::Regexp.last_match(1)` と `::Regexp.last_match(3)` を使います。後者の版では `string-concatenation,utf8:last_match` の下で補間への修正が通りました。

MRI 4.1.0preview2（`30054fe83a`）で、`IPAddr.new` に次の 2 種類のアドレスを渡しました。配布時と `-a` 後のそれぞれで、該当する 1 件だけを直す前後のファイルを別プロセスで読み込みました。`TracePoint` で `l = left.split(':')` の実行直前に変数を読みました。

| 入力 | 読んだ変数 | 修正前後に共通する内容 |
| --- | --- | --- |
| `0:0:0:0:0:ffff:127.0.0.1` | `left` | `0:0:0:0:0:ffff::` |
| `::ffff:127.0.0.1` | `right` | `ffff:0:0` |

どちらのアドレスでも、連結で作った変数の文字コードは入力と同じ UTF-8、ASCII-8BIT、US-ASCII のいずれかでした。補間で作った変数はすべて UTF-8 でした。**24 回とも `IPAddr.new(input).to_s` は `"::ffff:127.0.0.1"` を返しました。** 途中の値について `utf8:last_match` が成立しない入力があります。今回、最終的な表示には差がありませんでした。

次の例で `-a` 後のファイルを読み、同じ正規表現で取り出した値の文字コードを確認できます。

```ruby
require File.expand_path(ARGV.fetch(0))
[[IPAddr::RE_IPV6ADDRLIKE_FULL, 1, "0:0:0:0:0:ffff:127.0.0.1"],
 [IPAddr::RE_IPV6ADDRLIKE_COMPRESSED, 3, "::ffff:127.0.0.1"]].each do |pattern, index, addr|
  [addr, addr.b, addr.encode("US-ASCII")].each do |input|
    raise unless pattern === input
    p [input.encoding.name, Regexp.last_match(index).encoding.name]
  end
end
```

### 補間を `to_s` に変える

`Style/RedundantInterpolation` の ID 134 は `OptionParser::Switch#compsys` の `yield("#{opt}", ...)` を `yield(opt.to_s, ...)` に変えます。

```ruby
s = +"-a"
OptionParser::Switch.new(nil, nil, [s]).compsys({}, {}) { |v, *| v << "!" }
p s
```

元の版の `s` は `"-a"`、修正後は `"-a!"` でした。通常の `String#to_s` が自分自身を返すことが、ここでは差の原因になります。

## 補間の途中で一時オブジェクトを観測した場合

[測定した版](semantic-coverage.ja.md)の `un.rb` にある `'-' + s.tr(':', ' ')` から `"-#{s.tr(':', ' ')}"` への変更をもとに、左側の文字列を探しやすくした例です。冒頭の 42 件とは別の実験です。標準ライブラリの `String#tr` がこの処理を行うという意味ではありません。

```ruby
# frozen_string_literal: false
PREFIX = 'tagged literal 83440957 '.freeze
class Probe
  def tr(*)
    seen = ObjectSpace.each_object(String).any? { |s| !s.frozen? && s == PREFIX }
    seen ? 'seen' : 'missing'
  end
end
def value(x)
  'tagged literal 83440957 ' + x.tr(':', ' ')
end
GC.start
p value(Probe.new)
```

`--only Style/StringConcatenation` を付けて比較しました。`rubocop -a` では元の式が残り、`rubocop -A` で `"tagged literal 83440957 #{x.tr(':', ' ')}"` になりました。[修正前後を別々に実行](../test/lean_body_check.rb)すると、前者が `"tagged literal 83440957 seen"`、後者が `"tagged literal 83440957 missing"` を出力しました。

元の式では `tr` を呼ぶ前に、凍結されていない接頭辞を作ります。補間ではそのコピーがありません。どちらの `tr` も通常の文字列を返します。Queneau の既定値と `--lean` 単独では保留し、`--lean --assume=string-concatenation` で採用しました。この入力では[一時オブジェクトが観測されないという前提](entry-conditions.ja.md#補間の前に作る文字列)が成立しません。

### 2 回目の文字列の連結を観測する

RuboCop 1.93.0 の `Style/StringConcatenation`（`Safe: false`）が `-A` で提案する変更です。MRI 4.1.0preview2（`30054fe83a`）で確認しました。Queneau は `--lean --assume=string-concatenation` でこの例を採用し、宣言を外すと保留します。

```ruby
# frozen_string_literal: false
def wrapped(i)
  'start[' + i.to_s + ']'
end
# 修正後の式は "start[#{i.to_s}]"

trace = TracePoint.new(:c_call) do |event|
  next unless event.defined_class == String && event.method_id == :+
  raise IOError if event.self == 'start[42'
end
p wrapped(42)
p trace.enable { wrapped(42) }
```

1 回目の出力は両方とも `"start[42]"` です。2 回目は、元の式では `'start[42' + ']'` の呼び出しを観測して `IOError` が出ます。補間では `String#+` を呼ばないので `"start[42]"` が返ります。ここで例外を投げているのは観測用の処理です。`to_s` はどちらも文字列を返しています。

[30 gem の修正結果](ordered-predicates.ja.md#配布時から全-cop-で修正を繰り返す)でも二つのメソッドで試しました。次の表は配布時の版と 59 宣言での最終版の比較です。7 宣言に絞って作り直した版でも同じ結果でした。

| 対象と入力 | 入力数 | 例外を注入しないときに差が出た数 | 2 回目の `String#+` で `IOError` を投げ、差が出た数 |
| --- | ---: | ---: | ---: |
| Matrix 0.4.3 の `Vector#to_s`。空、整数、`nil`、複数の文字コード、変換中の例外など | 13 | 0 | 10 |
| BigDecimal 4.1.3 の `Jacobian.dfdxi`。線形関数、定数関数、例外を投げる関数で添字 0 と 1 | 6 | 0 | 2 |

観測をしない場合と呼び出し回数だけ数えた場合の両方で、戻り値または例外のクラスとメッセージ、引数の変化、変換の記録を比べました。文字列ではバイト列、文字コード、`valid_encoding?` と `frozen?` を比べました。専用命令が有効でも無効でも結果は同じでした。

定数関数の例では `values` を 100 回呼び、`"Singular Jacobian matrix. No change at x[0]"` などのメッセージを作って `RuntimeError` を投げます。例外を注入すると、配布時の版ではメッセージの作成中に `IOError` が出て、補間した版は `RuntimeError` のままでした。これらは [`+` や一時的なコピーを外部から観測しないという前提](entry-conditions.ja.md#末尾の文字列をコピーする場合)が成り立たない例です。[再現手順](../tool/cop_audit/README.md#連結と補間の実行を比べる)

## 同名の変数に一つの数値の前提を使う場合

[全 Cop をかけた履歴](ordered-predicates.ja.md#宣言を一つずつ外す)で `number:s` を外すと、最終版で変わるのは `s == 0` が 2 か所、`s > 0` が 2 か所でした。同じ名前でも、入る値は異なります。

- [`FileUtils.compare_stream`](guarded-numbers.ja.md#独自のストリームで比較する) は、`stat.blksize` が返す値を使います。`to_int` を持つ値を返す独自のストリームでは、内容が同じなら `true`、異なれば `false` だったところが、`s.zero?` への変更後はどちらも `NoMethodError` になりました。
- [`Matrix#normal?`](number-stores.ja.md#実行して確かめた境界) は、ブロックの中で行列の要素を使って `s` を更新します。次の要素を使うと、`s.zero?` への変更後だけ `NoMethodError` になりました。

```ruby
require 'matrix'

class Cell
  def conj = self
  def *(_n) = self
  def -(_n) = self
  def coerce(_n) = [self, self]
  def +(_n) = Object.new
end

p Matrix[[Cell.new]].normal?
```

宣言を外して作り直した版では、これらの入力で配布時の結果に戻りました。両方とも、通常とは異なるオブジェクトを渡して `s` が数値という前提を崩した例です。残りの 2 か所は `matrix/eigenvalue_decomposition.rb` と `bigdecimal/math/gamma.rb` の `s.positive?` への修正です。この観測から、その 2 か所でも同じ差が出るとは言えません。

[時刻の解析でハッシュのキーを変えた例](guarded-numbers.ja.md#同じ呼び出しでキーを変える)では、変数名と呼び出すメソッド名が同じでも、`:seconds` では数値、`:zone` では文字列が入りました。どの呼び出しがどの値を返したかまで区別する必要があります。

## 二つのブロックが同じ引数名を使う場合

MRI 4.1.0preview2（`30054fe83a`）の配布時の `open3.rb` 1365 行と `pp.rb` 648 行に、RuboCop 1.93.0 の `Style/NumericPredicate` が `i == 0` を `i.zero?` にする修正を提案しました。[両方の修正](unsafe-baseline.ja.md#名前を使う段階で通った-85-件)が `--lean --sources=iseq,flow,guards --assume=numeric-predicates,number:i` で通りました。宣言を外すと両方が保留になります。

`open3.rb` の `i` は `cmds.each_with_index` が渡す値です。`pp.rb` の `MatchData#pretty_print` では、引数のプリンターが `seplist` を通して値を渡します。下の例では、一つのプリンターで `seplist` の動作を変え、`to_int` はあるが `zero?` はないオブジェクトを渡しました。

```ruby
require File.expand_path(ARGV.fetch(0))
match = /a/.match("a")
p PP.pp(match, +"")
index = Object.new
def index.to_int = 0
def index.pretty_print(q) = q.text("index")
out = +""
q = PP.new(out)
q.define_singleton_method(:seplist) { |*_, &block| block.call(index) }
begin
  q.guard_inspect_key { match.pretty_print(q) }
  q.flush
  p out
rescue NoMethodError => e
  p [e.class, e.name, e.receiver.equal?(index)]
end
```

配布時の `pp.rb` と 648 行だけを直した版を、それぞれ `ruby --disable-gems -I "$mri/lib" example.rb /path/to/pp.rb` で読み込んだ結果です。通常の `PP.pp` は両方とも同じ文字列を返しました。

| プリンター | 修正前 | 修正後 |
| --- | --- | --- |
| 通常の `PP.pp` | `#<MatchData "a">` と改行 | 同じ |
| `seplist` を変更 | `#<MatchData index:"a">` | 渡したオブジェクトの `zero?` で `NoMethodError` |

この入力では `number:i` が成立しません。`open3.rb` の同名の引数が常に数値であるかは、この試験からは分かりません。

## 例外、型と分岐

| ID | 変更と入力 | 修正前 | 修正後 |
| --- | --- | --- | --- |
| 1 | `Lint/InheritException`。`Timeout::ExitException` の親を `StandardError` に変更。下記の例 | `Timeout::Error` | `:caught` |
| 2 | `Lint/Loop`。`FileUtils.compare_stream` に `read` が `StopIteration` を投げるオブジェクトを渡す | `StopIteration` | `false` |
| 4 | `Lint/Loop`。`Time.parse("12:00", v)` で `v.year` は 2021、`v.mon` は `StopIteration` を投げる | `StopIteration` | `strftime("%F %H:%M")` が `"2021-01-01 12:00"` |
| 16 | `Style/CaseLikeIf`。文字列の代わりに `Time.httpdate(nil)` | `NoMethodError`（`match?`） | `ArgumentError` |
| 27 | `Style/HashEachMethods`。内部メソッド `OpenURI.check_options([[:encoding, "UTF-8"]])` に配列を渡す | 渡した配列 | `NoMethodError`（`each_key`） |
| 29 | 同じ Cop。`Resolv::DNS::Requester::UnconnectedUDP.new.lazy_initialize`。可変長引数を受けた配列を列挙 | 初期化したオブジェクト | `NoMethodError`（`each_key`） |
| 66、228 | `Timeout.timeout(Complex(1, 2)) { 0 }`。数値判定または左右交換の修正を別々に適用 | `NoMethodError`（`>`） | `NoMethodError`（`negative?` または `<`） |

ID 1 は内部の例外処理を同期的に呼び出した例です。親クラスにより、引数を省略した `rescue` が例外を捕捉するかが変わります。

```ruby
Timeout::Error.handle_timeout("x") do |ex|
  begin
    raise ex
  rescue
    :caught
  end
end
```

ID 2、4 では `Kernel#loop` が `StopIteration` を捕捉します。ID 16、27、66、228 には通常の引数の範囲を外した入力を使っています。ID 48 の `casecmp` については、Linux では対象の分岐に入らず、[式を取り出して `nil` を確認](held-assumptions.ja.md#実際のファイルで結果が変わった例)しました。42 件には含めていません。

### `false` と `nil` を区別する

`Style/SafeNavigation` の 5 件で、文字列や配列を期待する箇所に意図的に `false` を渡しました。

- ID 150〜153 では `OptionParser::Switch.new(nil, nil, false, [])` と、末尾 2 引数を `[], false` とした場合を試しました。`summarize {}` と `compsys({}, {}) {}` は元の版では `nil` を返し、修正後は `false.each` で `NoMethodError` になりました。
- ID 155 の `OptionParser.new.getopts([], false)` は `{}` から `NoMethodError`（`scan`）に変わりました。
- ID 157 は対照例です。`Time.parse("2020-02-02", nil).strftime("%F")` は前後とも `"2020-02-02"` でした。

### ブロックの後とメソッドの入口で値を変える

2026 年 12 月 28 日、MRI 4.1.0preview2 `30054fe83a` と RuboCop 1.93.0 で追加確認しました。ここで試したのは `-A` による変更です。[固定した 3 版](../tool/cop_audit/local_inputs.rb)は、`-a` 適用直後、`Style/SafeNavigation` のコミット直後、[測定用の 66 宣言を使った履歴](proof-coverage.ja.md#工程-8-実コードで前提を外す)の末尾です。値が通常とは異なる場合に、検査で残った宣言が何を除外しているかを調べました。

`lib/optparse.rb` の `OptionParser#make_switch` では `not_style` を初期化した後、オプションの配列を `each` で列挙します。

```diff
-(not_style.new(not_pattern, not_conv, sdesc, ldesc, nil, desc, block) if not_style),
+(not_style&.new(not_pattern, not_conv, sdesc, ldesc, nil, desc, block)),
```

次は最後の列挙が終わった時点で、受け取ったブロックの `Binding` を介して変数を更新する入力です。

```ruby
class Options < Array
  def each(&work)
    super
    work.binding.local_variable_set(:not_style, false)
  end
end

p OptionParser.new.make_switch(Options['--flag'])[3]
```

初版は `nil`、後の 2 版では `false.new` で `NoMethodError` になりました。代入する値を `nil` にすると 3 版とも `nil` でした。通常の配列で同じ結果になるとは限りません。

`lib/time.rb` では `Time.parse('2001-01-01', now)` から渡された `now` を調べます。初版の `and` は、途中で `Style/AndOr` により `&&` になります。その後、`Style/SafeNavigation` と `Lint/RedundantSafeNavigation` が順に次の変更を提案しました。

```ruby
if now && now.respond_to?(:getlocal)
if now&.respond_to?(:getlocal)
if now.respond_to?(:getlocal)
```

`TracePoint` で対象ファイル内の `now.respond_to?` の回数を数えました。標準の `FalseClass` と `NilClass` では、結果の年はすべて 2001 でした。別に、それぞれに例外を送出する `getlocal` を定義し、同じ入力で試しました。

| 入力と観測 | 初版 | `Style/SafeNavigation` の後 | 履歴の末尾 |
| --- | --- | --- | --- |
| `false` での呼び出し回数 | 0 | 1 | 1 |
| `nil` での呼び出し回数 | 0 | 0 | 1 |
| `false` に `getlocal` を定義 | 2001 年 | 例外 | 例外 |
| `nil` に `getlocal` を定義 | 2001 年 | 2001 年 | 例外 |

最初の変更は `now` が `false` でも呼び出すようになり、次の変更は `nil` でも呼び出すようになります。先の ID 157 と同じく、通常の `nil` を渡して日付だけを比べると違いは出ません。クラスの変更は例ごとに独立した子プロセスに閉じています。

### 引数と添字の読み直しで実行回数が変わる

上の 42 件とは別に、`Style/SafeNavigation` の 4 件を [`read_observations.rb`](../tool/cop_audit/read_observations.rb) で個別に比較しました。`-A` が提案した修正です。ここでは `pure` の仮定が崩れる入力を選びました。

| ID | 入力 | 修正前 | 修正後 |
| --- | --- | --- | --- |
| 137、138 | `FileUtils` の内部メソッド `fu_get_uid` と `fu_get_gid` に、`to_str` で名前を返すオブジェクトを渡す | `to_str` は 3 回 | 2 回 |
| 148、149 | `URI::FTP#buffer_open` に、`:content_length_proc` または `:progress_proc` の読み出しごとに新しい Proc を作る Hash を渡す | 2 回読み、2 個目を呼ぶ | 1 回読み、1 個目を呼ぶ |

最初の 2 件では、現在のプロセスの利用者名とグループ名で、それぞれ同じ ID を取得しました。`Etc.getpwnam(user) ? Etc.getpwnam(user).uid : nil` が `Etc.getpwnam(user)&.uid` に変わると、再取得に伴う引数の文字列変換も一つ減ります。通常の文字列にカウンターはありません。また、名前を直接二度検索した場合も、この環境では内容が `==` で等しく、取得した二つのオブジェクトの `equal?` は偽でした。

後の 2 件では、FTP を 3 バイト返すテスト用の実装に置き換えました。通信はありません。次の Hash を使うと、`events` は `[:read, :read, [2, 3]]` から `[:read, [1, 3]]` に変わります。どちらの Proc も同じ長さを受け取ります。

```ruby
events = []
options = Hash.new do |_, name|
  next unless name == :progress_proc

  events << :read
  index = events.size
  ->(length) { events << [index, length] }
end
```

`pure:[]/1` は、同じ引数で再び呼んでも同じ値を返し、観測できる副作用がないという利用者の前提です。この Hash はどちらも満たしません。一般の Hash でオプションが未指定の場合も、`{}[:progress_proc]` は `nil` なので `truthy:[]/1` の前提は成り立ちません。

### 同じ値を返すキャッシュでも割り込みの機会が変わる

2026 年 12 月 27 日の計測用 MRI 4.1.0preview2 で、次の 2 式を比較しました。`compute` は 1 度だけ記録を残して整数の `3` を返すものとします。

```ruby
def fetch
  @cached ||= compute
end

def probe
  fetch && fetch.succ # 比較した式は fetch&.succ
rescue Interrupt
  :interrupt
ensure
  record
end
```

`@cached` が空なら、どちらも `compute` を 1 回呼び、割り込みがなければ `4` を返します。元の式では 2 度目の `fetch` で `@cached` が `3` になっています。`||=` の `branchif` が分岐し、スタックに `3` が 2 個ある状態で割り込みを確認します。変更後にはこの呼び出しがありません。

| 観測した範囲 | `fetch && fetch.succ` | `fetch&.succ` |
| --- | --- | --- |
| 呼び出し側での分岐時の確認回数 | 0 | 0 |
| `fetch` の中も含めた分岐時の確認回数 | 1 | 0 |
| その確認で `Interrupt` を送出させたとき | `:interrupt` | `4` |

両側で `ensure` は実行されました。確認回数は分岐命令に絞った記録です。メソッドを抜ける時点などにも割り込み確認があります。実験用の [固定した 32 回の実行](../tool/flow_check/mri/cache.rb)では、初めからキャッシュがある場合、`nil` を返す場合、初回の計算が例外を投げる場合も調べています。

[`unobserved-repeat:fetch`](repeated-reads.ja.md#最初の読み取りで状態が変わる場合) を指定すると、その 2 回目の呼び出し内部を観測しないという条件が入ります。Ruby のメソッドが結果をキャッシュすることだけからは、この条件を導けません。

## Ruby 同梱のテストでの確認

`test_ipaddr.rb`、`test_pp.rb`、`test_prettyprint.rb`、`test/optparse` を同じテストランナーで実行しました。各行は 354 テストです。[試算](after-laws.ja.md#組み合わせた場合の試算)の途中の版からこの 4 ライブラリだけを切り出しています。件数は全 32 ファイルでの累計適用数です。

| 版 | 失敗 | エラー |
| --- | ---: | ---: |
| MRI 配布時 | 0 | 0 |
| 配布時の `pp.rb` に `-a --only Style/CaseEquality` だけを適用 | 0 | 1 |
| `-a` と既定の Queneau が収束した版 | 0 | 1 |
| 名前まで指定した版、試算の 22 件時点、59 件時点 | 各 0 | 各 1 |
| 71 件時点。別名だけを適用し、`English` の読み込み追加は保留 | 64 | 11 |
| 同じ 71 件時点で `-rEnglish` を指定 | 0 | 1 |
| 77 件時点。読み込みの追加も適用 | 0 | 1 |
| 59 件時点の 4 ファイルに `rubocop -A --only Style/SpecialGlobalVars` を一括適用 | 0 | 1 |

**71 件時点は指摘を分割した実験用の版です。** `-A` を一括適用した 4 ファイルの内容は 77 件時点と一致しました。読み込みを外すと増えた 64 件の失敗と 10 件のエラーは、`-rEnglish` を付けると再現しませんでした。

共通の 1 件は `PPTestModule::PPInspectTest#test_basic_object` です。配布時の `pp.rb` 203 行に対する `Style/CaseEquality` の修正は `corrected: true`、`correction.safe: true` でした。`::Delegator === obj` が `obj.is_a?(::Delegator)` に変わり、`BasicObject` に `is_a?` がないため `NoMethodError` になりました。[`-a` での関連例](safe-autocorrection.ja.md#stylecaseequality)と[以前の単独検査](control-flow.md#反例と実行確認)にも記録があります。

## 配布時のコードから始めた追加調査

MRI 4.1.0preview2（`30054fe83a`）、RuboCop 1.93.0、Queneau [ea97271](https://github.com/hanachin/queneau/commit/ea97271b1af98f72362181a9bb744445e405cfc2) での試行です。`TargetRubyVersion: 4.1`、`NewCops: disable` を指定しました。配布時のファイルから始め、各版を別のプロセスで読み込みました。

### optparse.rb で多重代入の値を返すブロック

`rubocop -a --only Style/ParallelAssignment lib/optparse.rb` で 13 件が修正され、すべて `correction.safe: true` でした。`OptionParser#make_switch` の 1488 行と 1490 行は、`next if search(:atype, o) do |pat, c| ... end` のブロックの末尾にあります。

```diff
 if not_style and not_style != Switch::NoArgument
-  not_pattern, not_conv = pat, c
+  not_pattern = pat
+  not_conv = c
 else
-  default_pattern, conv = pat, c
+  default_pattern = pat
+  conv = c
 end
```

変換ブロックを渡さず `parser.accept(Token, /.+/)` とすると `c` は `nil` です。代入後の変数の値は同じですが、`search` が返すブロックの値は `[pat, nil]` から `nil` に変わります。修正後は `next` で処理を終えず、`unsupported argument type: Token` に到達しました。差が出るのは `on` の呼び出し時です。

| 適用した修正 | `on("--foo=VAL", Token) {}` | `on("--no-foo=VAL", Token) {}` |
| --- | --- | --- |
| 配布時 | 登録できた | 登録できた |
| 1488 行だけ | 登録できた | `ArgumentError` |
| 1490 行だけ | `ArgumentError` | 登録できた |
| 同じ Cop の 13 件 | `ArgumentError` | `ArgumentError` |

1 件ずつ適用した版は [初期候補の抽出器](../tool/cop_audit/initial_offenses.rb)で `lib/optparse.rb:Style/ParallelAssignment:3` と `:4` の `versions` の後者を使いました。既定の Queneau と追加の前提なしの `--lean --sources=iseq,flow,guards` は、配布時のファイル全体と各修正後のファイルを比較すると、いずれの修正も保留しました。

### optparse.rb の補完中に代入の途中を観測する

2026 年 12 月 29 日、MRI 4.1.0preview2（`30054fe83a`）、RuboCop 1.93.0、[Queneau の検査器](https://github.com/hanachin/queneau/commit/18d7f7d155b8800131716bbde7b5c79ef2ed1fce)で調べました。**行イベントでローカル変数を変更する場合**の観測です。フックを付けずに補完すると、以下の入力では結果が一致します。

`OptionParser::Completion#complete` のブロックで、次の候補が見つかったときに、外側のメソッドの変数を更新します。`rubocop -a --only Style/ParallelAssignment` と `-A` で配布時の `lib/optparse.rb` の 13 件が修正されました。485 行目は `correction.safe: true` の次の変更でした。

```diff
-              canon, sw, cn = k, v, kn
+              canon = k
+              sw = v
+              cn = kn
```

次の例は、`canon` に新しいキーが入り、`sw` がまだ古い値を指すときだけ、次に読み出すブロック引数 `v` を変えます。行番号は条件に使っていません。各版を `ruby --disable-gems sample.rb /path/to/optparse.rb` で別々に読み込みました。

```ruby
require File.expand_path(ARGV.fetch(0))

sample = { abc: :symbol, 'abc' => :string }.extend(OptionParser::Completion)
p sample.complete('ab')
trace = TracePoint.new(:line) do |event|
  next unless event.method_id == :complete

  scope = event.binding
  next unless scope.local_variable_defined?(:v)

  canon, k, sw, v = %i[canon k sw v].map { |name| scope.local_variable_get(name) }
  if canon.equal?(k) && !sw.equal?(v) && v == [:string]
    scope.local_variable_set(:v, [:changed])
  end
end
p trace.enable { sample.complete('ab') }
```

| 読み込んだ版 | フックなし | フックあり |
| --- | --- | --- |
| 配布時 | `["ab", :string]` | `["ab", :string]` |
| 485 行目だけを分割 | `["ab", :string]` | `["ab", :changed]` |
| 同じ Cop の 13 件を分割（`-a`、`-A`） | `["ab", :string]` | `["ab", :changed]` |
| 対照例として 485 行目を `canon = k; sw = v; cn = kn` に変更 | `["ab", :string]` | `["ab", :string]` |

[計測用 MRI の検査](../tool/flow_check/mri/parent_stores.rb)では、同じブロックを 2 回通り、2 回目にだけ介入する場合も確認しました。途中の状態を読むだけなら戻り値は両版で同じです。フックで `IOError` や `Interrupt` を明示的に投げると、分割後だけ例外になりました。これは通常の実行でこの位置に割り込み確認が増えたことを意味しません。[命令と観測の対応](frame-moves.ja.md#外側の変数への書き込みをどこまで証明できるか)

#### Queneau が行イベントの差を許す場合

485 行目の多重代入だけを分割した版は、Queneau の既定と `--lean --sources=iseq,flow,guards` の両方で保留しました。同じ Cop で 13 件を試したときに Lean が採用したのは、別の 1767 行目だけでした。

一方、上表の最後の **1 行に三つの代入を書いた対照例** から始めると、命令を変えずに行イベントだけを増やせます。`rubocop -a --only Style/Semicolon` と `-A` はファイル全体でセミコロン 6 個を改行に変え、485 行目の 2 個も対象になりました。上のフックを付けると `:string` が `:changed` に変わりました。

同じ対照例で `queneau --commit=all --only=Style/Semicolon` を実行しました。既定では `prism_ast`、Lean では `prism_iseq` で採用し、両方で `--verify=all` が成功しました。結果のファイルも RuboCop と一致しました。**どちらも既定では行イベントの一致を求めません。** `--compare=trace-events` を加えるとどちらも変更はなく、コミットも作りませんでした。表の最後の版と 485 行目だけを分割した版の直接比較でも同じ判定になりました。

### pp.rb でクラス定義を二段階に分けて直す

配布時の `pp.rb` だけを対象にした結果です。各コマンドを再度実行して内容が変わらないことを確認しました。Queneau の 2 通りは同じファイルを出力しました。

| 版 | `test_pp.rb` の結果 |
| --- | --- |
| 配布時 | 36 テスト成功 |
| `rubocop -a` | 36 テスト中、[`test_basic_object`](#ruby-同梱のテストでの確認) で `NoMethodError` |
| `rubocop -A` | `require "pp"` で `TypeError`。テスト開始前に終了 |
| 既定の Queneau | 36 テスト成功 |
| `queneau --lean --sources=iseq,flow,guards` | 36 テスト成功 |

`-A --only Style/ClassAndModuleChildren` に絞ると、665 行目が 2 回修正されました。どちらも `correction.safe: false` です。次の表は外側から順に定義の冒頭を示します。

| 版 | 定義 | 結果 |
| --- | --- | --- |
| 配布時 | `class RubyVM::AbstractSyntaxTree::Node` | 36 テスト成功 |
| 最初の指摘を 1 件適用 | `module RubyVM::AbstractSyntaxTree` → `class Node` | 36 テスト成功 |
| さらに 1 件適用 | `module RubyVM` → `module AbstractSyntaxTree` → `class Node` | `TypeError: RubyVM is not a module` |

MRI の `RubyVM` はクラスです。中間版に同じ Cop を再適用したファイルは、配布時から同じ Cop で一括修正した結果とバイト単位で一致しました。初期候補だけを実行しても 2 回目の読み込みエラーは現れません。

### GetoptLong で長いオプションを省略する

2026 年 12 月 29 日、MRI 4.1.0preview2（`30054fe83a`、Prism 2.1.0、Linux x86_64）、getoptlong 0.2.1、RuboCop 1.93.0 で確認しました。`TargetRubyVersion: 4.1`、`NewCops: disable` です。35 ファイルとは別に測った [30 gem の一つ](ordered-predicates.ja.md)です。

`GetoptLong#get` は登録した名前の先頭と入力が一致するかを調べます。配布時の `lib/getoptlong.rb` 741 行目で、`Style/NumericPredicate` が次の変更を提案しました。この版の Cop の設定は `Safe: false` です。

```diff
-          if key.index(pattern) == 0
+          if key.index(pattern).zero?
```

`--alpha` と `-a` を同じオプションの名前として登録し、長い方を `--al` と省略します。

```ruby
# ruby --disable-gems sample.rb /path/to/getoptlong.rb --al
require File.expand_path(ARGV.shift)
options = GetoptLong.new(['--alpha', '-a', GetoptLong::NO_ARGUMENT])
p options.get
```

`"--alpha".index("--al")` は `0` です。続いて調べる `"-a".index("--al")` は `nil` です。`nil == 0` は `false` になりますが、`nil.zero?` は `NoMethodError` になります。クラスやメソッドの再定義はしていません。

| 配布時のファイルから始めた操作 | `options.get` の結果 |
| --- | --- |
| 変更なし、または `rubocop -a` | `["--alpha", ""]` |
| `rubocop -A --only Style/NumericPredicate` | `NoMethodError`。受け手は `nil`、メソッドは `zero?` |
| `rubocop -A --only Style/NumericPredicate,Style/YodaCondition` | 同じ例外 |
| `rubocop -A` | 同じ例外 |
| Queneau で二つの Cop を指定し、`numeric-predicates,integer-order:length` を宣言 | `["--alpha", ""]`。`index` の比較は元のまま |

最後の版で `Style/NumericPredicate` をもう一度実行すると、残る提案は表の前の 1 か所です。`-a` では変わらず、`-A` では上の 1 行だけが変わり、同じ例外になりました。

Queneau の検査では `--lean --sources=iseq,flow,guards` を使いました。`number:index` も宣言すると、その 1 行の変更を採用し、`--verify=all` も成功しました。証明に使ったのは `numeric-predicates` と `number:index` です。この入力では「`index` が正常に戻ったら数値」という前提が成り立ちません。`number:index` を外して同じコミットを再検査すると保留になりました。[再現用の検査](../tool/cop_audit/README.md#getoptlong-で一つの比較を二度直す)では、`short` に配布時、採用した版、さらにこの 1 行を変えた版の結果が順に出ます。

### 2 回目の length が整数を返さない場合

同じ GetoptLong で、`-a` という短いオプションを 1 個渡し、`ARGV.length` の 2 回目だけ挙動を変えました。`0 < ARGV.length` を `ARGV.length.positive?` に変えた場合の対照実験です。

| 2 回目の `ARGV.length` | 配布時 | 一括コミット後 |
| --- | --- | --- |
| `IOError` を投げる | `IOError` | `IOError` |
| `Interrupt` を投げる | `Interrupt` | `Interrupt` |
| `nil` を返す | `ArgumentError` | `NoMethodError` |

いずれも呼び出しは 2 回で、`ARGV` は `["-a"]` でした。最初の 2 行は正常に戻っていないので、整数を返すという条件を破りません。最後の行は `integer-order:length` が要求する条件に反します。[実験コード](../tool/cop_audit/getoptlong_observations.rb)

[もう一つの対照例](../tool/flow_check/mri/order_fixture.rb)では、2 回目だけ `coerce` が `[0, 17]` を返し、`positive?` が `false` を返すオブジェクトを `length` の結果にしました。初版は `0 < 17` で真、最終版は偽の分岐を通りました。これも正常に戻った値が整数ではない例です。

### 追加調査の再現

リポジトリのルートで `mri` を MRI の展開先、`checker` をビルド済みの `flow-check` の絶対パスにします。次のコードは配布物のコピーを実行します。各テストの終了状態を個別に表示します。

```sh
root=$PWD
export BUNDLE_GEMFILE="$root/Gemfile"
work=$(mktemp -d)
mkdir -p "$work/orig/lib"
printf 'AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: disable\n' > "$work/orig/.rubocop.yml"
cp "$mri/lib/pp.rb" "$work/orig/lib/"
for tag in safe all default lean middle nested; do cp -R "$work/orig" "$work/$tag"; done
(
  cd "$work/orig" || exit 1
  bundle exec ruby -r"$root/tool/cop_audit/initial_offenses.rb" -e '
    path = "lib/pp.rb"
    audit = CopAudit::InitialOffenses.new(only: ["Style/ClassAndModuleChildren"])
    rows = audit.enum_for(:each_source, path, File.read(path)).to_a
    raise unless rows.size == 1
    File.write("../middle/lib/pp.rb", rows.first.fetch(:versions).last)
  '
)
for tag in orig safe all default lean middle nested; do
  (
    cd "$work/$tag" || exit 1
    case "$tag" in
      safe) bundle exec rubocop -a --cache false --no-parallel lib/pp.rb ;;
      all) bundle exec rubocop -A --cache false --no-parallel lib/pp.rb ;;
      default) bundle exec "$root/exe/queneau" -j1 lib/pp.rb ;;
      lean) bundle exec "$root/exe/queneau" -j1 --lean="$checker" --sources=iseq,flow,guards lib/pp.rb ;;
      nested) bundle exec rubocop -A --only Style/ClassAndModuleChildren lib/pp.rb ;;
    esac
    sha256sum lib/pp.rb
    ruby --disable-gems -I"$PWD/lib" -rpp "$mri/test/runner.rb" --color=never --tty=no \
      --ruby "$(command -v ruby)" --seed 12345 test_pp.rb
    echo "$tag test status $?"
  )
done
cmp "$work/default/lib/pp.rb" "$work/lean/lib/pp.rb"
(
  cd "$work/middle" || exit 1
  bundle exec rubocop -A --only Style/ClassAndModuleChildren lib/pp.rb
  cmp lib/pp.rb ../nested/lib/pp.rb
)
```

同じ `work` に `optparse.rb` の比較用ディレクトリを作ります。

```sh
mkdir -p "$work/before/lib"
cp "$work/orig/.rubocop.yml" "$work/before/"
cp "$mri/lib/optparse.rb" "$work/before/lib/"
cp -R "$work/before" "$work/after"
(cd "$work/after" && bundle exec rubocop -a --only Style/ParallelAssignment lib/optparse.rb)
for tag in before after; do
  (
    cd "$work/$tag" || exit 1
    ruby --disable-gems -Ilib -roptparse -e '
      raise unless $LOADED_FEATURES.include?(File.realpath("lib/optparse.rb"))
      class Token; end
      %w[--foo=VAL --no-foo=VAL].each do |switch|
        parser = OptionParser.new
        parser.accept(Token, /.+/)
        parser.on(switch, Token) {}
        p [switch, :ok]
      rescue ArgumentError => e
        p [switch, e.class, e.message]
      end
    '
  )
done
```

## 再現手順

[標準ライブラリのコピーと試算の手順](after-laws.ja.md#再現手順)で使った `sample`、`named_sample`、`root`、`out` と、Ruby 配布物を展開した `mri` を使います。次の実験は MRI 配布物から作ったコピーの Ruby コードを実際に読み込みます。Queneau の通常の検査はこの処理を行いません。

```sh
export BUNDLE_GEMFILE="$root/Gemfile"
(
  cd "$sample" || exit 1
  bundle exec ruby "$root/tool/cop_audit/stdlib_observations.rb" > "$out/observations.jsonl"
  bundle exec ruby "$root/tool/cop_audit/read_observations.rb" > "$out/reads.jsonl"
)
jq -r '[.id, .before, .after, .batch, .preloaded] | @tsv' "$out/observations.jsonl" "$out/reads.jsonl"
```

同梱テストで試算の 71 件時点を比較する例です。`limit` を 0、22、59、77 にすると別の段階を取り出せます。`trial.jsonl` は自分で上の手順で生成したものを使います。

```sh
limit=71
named_sample=$(cat "$out/named.path")
dir=$(mktemp -d)
for lib in ipaddr prettyprint pp optparse; do cp "$named_sample/lib/$lib.rb" "$dir/"; done
cp -R "$mri/lib/optparse" "$dir/"
ruby -rjson -e '
  total = 0
  File.foreach(ARGV[0]) do |line|
    row = JSON.parse(line)
    total += row.fetch("count", 1)
    break if total > ARGV[2].to_i
    file = File.join(ARGV[1], File.basename(row.fetch("path")))
    File.write(file, row.fetch("versions").last) if File.file?(file)
  end
' "$out/trial.jsonl" "$dir" "$limit"
(
  cd "$dir" || exit 1
  for preload in '' -rEnglish; do
    ruby --disable-gems -I"$dir" $preload -roptparse -ripaddr -rprettyprint -rpp \
      "$mri/test/runner.rb" --color=never --tty=no --ruby "$(command -v ruby)" --seed 12345 \
      test_ipaddr.rb test_prettyprint.rb test_pp.rb optparse
  done
)
```
