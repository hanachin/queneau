# MRI 4.1.0preview2 で Prism と parse.y の ISeq の判定が分かれた例

[English](iseq-parsers.md) · [Queneau](../README.ja.md) · [計測条件と結果](../docs/validation.md)

**2026 年 12 月 24 日**に、RuboCop 1.93.0 の公式 spec から抽出した修正前後 12,657 組を調べました。**77 組で、一方のパーサーでコンパイルしたときだけ、修正前後の命令列（ISeq）が Queneau の比較条件で一致しました。** たとえば、メソッド末尾の `return` を省いたとき、Prism では `leave` の後にあった 2 命令が消え、parse.y では命令列が変わらない例があります。

| 修正前後の ISeq | 組数 |
| --- | ---: |
| 両方で一致 | 4,493 |
| parse.y だけで一致 | 74 |
| Prism だけで一致 | 3 |
| どちらでも採用に至らず | 8,087 |

同じパーサーで修正前と修正後をコンパイルして比較し、その判定がパーサーによって変わるかを調べました。Prism と parse.y が同じソースから異なる命令を生成する例をすべて数えたものではありません。最後の行は共通の検査で保留した組や対象外の 91 組も含みます。

77 組はすべて RuboCop の Safe に分類されていました。命令が違っても、実行したときの結果が同じ場合があります。以下では、実行して差を確認した例と、コンパイル結果だけを調べた例を分けています。

## 実行して差を確認した例

### バッククォート付きヒアドキュメントの文字列

[Layout/HeredocIndentation の spec](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/heredoc_indentation_spec.rb#L148) をもとに、文字列を受け取るメソッドを定義しました。バッククォートはこのメソッドを呼び、外部コマンドは実行しません。

```ruby
class Example
  def `(text)
    [text, text.frozen?]
  end

  def run
    <<-`TEXT`
hello
world
TEXT
  end
end

p Example.new.run
```

`rubocop -a --only Layout/HeredocIndentation` と `queneau --parsers=prism,parse.y --only Layout/HeredocIndentation` は、どちらも `run` を次の形にしました。

```ruby
  def run
    <<~`TEXT`
      hello
      world
    TEXT
  end
```

| 実行コマンド | 修正前の出力 | 修正後の出力 |
| --- | --- | --- |
| `ruby --parser=prism example.rb` | `["hello\nworld\n", true]` | `["hello\nworld\n", false]` |
| `ruby --parser=parse.y example.rb` | `["hello\nworld\n", true]` | `["hello\nworld\n", true]` |

文字列の内容は同じです。Prism では `putobject` が `dupchilledstring` に変わり、メソッドに渡された文字列の `frozen?` が変わりました。parse.y ではどちらも `putobject` でした。本文を 1 行にした追加実験では、両方とも修正前後で `true` でした。

この修正は 2 段階でした。両パーサーを上記の順で指定すると、まず `<<-` を `<<~` に変えた段階で parse.y の AST が一致し、次に字下げを変えた段階で Prism の AST が一致しました。ログの `matched_by: "prism_ast"` は最後の段階を表します。既定の Prism 単独では最初の段階で保留し、ファイルは変わりませんでした。

### ヒアドキュメントを変更したときの警告

[Layout/TrailingWhitespace の spec](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/trailing_whitespace_spec.rb#L229) に、文字列への追記と出力を加えました。`Layout/TrailingWhitespace` の `AllowInHeredoc` は `false` です。以下の `·` は半角空白 1 文字を表します。

```ruby
x = <<~EXAMPLE
  has trailing····
  no trailing
EXAMPLE
x << "!"
p x
```

`rubocop -a` と `queneau --parsers=prism,parse.y` は、この Cop を単独で指定すると 2 行目を `  has trailing#{'    '}` に変更しました。いずれも標準出力は `"has trailing    \nno trailing\n!"` です。

| `ruby -W:deprecated` での実行 | 修正前 | 修正後 |
| --- | --- | --- |
| `--parser=prism` | `dupchilledstring`、警告あり | `dupstring`、警告なし |
| `--parser=parse.y` | `dupchilledstring`、警告あり | `dupchilledstring`、警告あり |

警告は `x << "!"` を実行したときの `literal string will be frozen in the future` です。Queneau の `--compare=warnings` が調べるのは構文解析時に Prism が報告した警告です。`--parsers=prism,parse.y` では `--compare=warnings` を付けても採用されました。既定の Prism 単独では AST と ISeq の両方が異なるため、修正は保留されました。

## コンパイル結果に現れた差

以下は元の spec の修正前後をコンパイルした結果です。コードを実行した場合の挙動は調べていません。命令の抜粋では位置情報、イベント、変化のない部分を省略しています。

### Prism だけで一致した 3 組

[Lint/LiteralInInterpolation](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_in_interpolation_spec.rb#L337) の 1 組です。

```diff
-%I[this #{"interpolation"} is not significant]
+%I[this interpolation is not significant]
```

Prism では前後とも `duparray` と `leave` です。parse.y の修正前には `dupstring "interpolation"`、`intern`、`newarray 5` があり、修正後は `duparray` と `leave` です。

[Style/SymbolArray](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/symbol_array_spec.rb#L336) の 2 組です。

```diff
-%I(#{foo} #{foo}bar foo#{bar} foo)
+[:"#{foo}", :"#{foo}bar", :"foo#{bar}", :foo]

-%I(#@foo bar)
+[:"#{@foo}", :bar]
```

最初の要素で、Prism は修正前後とも `putobject ""` と `concatstrings 2` を生成しました。parse.y でこの 2 命令があるのは修正前だけです。

### parse.y だけで一致した 74 組の例

[Style/RedundantReturn](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L25) でメソッド末尾の `return` を省いた例です。

```diff
 def Test.func
-  return something
+  something
 end
```

| `something` の呼び出しに続く命令 | 修正前 | 修正後 |
| --- | --- | --- |
| Prism | `leave` → `putnil` → `leave` | `leave` |
| parse.y | `leave` | `leave` |

[Style/TernaryParentheses](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L151) では、命令名が同じでもオペランドが変わる例がありました。

```diff
-foo = defined?(bar) ? a : b
+foo = (defined?(bar)) ? a : b
```

Prism では `defined func, :bar, true` が `defined func, :bar, "method"` に変わりました。parse.y ではどちらも最後のオペランドが `true` でした。

[Lint/RedundantSplatExpansion](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L343) では配列の作り方が変わりました。

```diff
-[1, 2, *[3, 4, 5], 6, 7]
+[1, 2, 3, 4, 5, 6, 7]
```

Prism の修正前には `newarray 2`、`concattoarray`、`pushtoarray 2` があり、修正後には `duparray` がありました。parse.y ではどちらも `duparray` でした。

[Naming/BlockForwarding](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/naming/block_forwarding_spec.rb#L299) では外側のスコープへの参照を記録する表に差がありました。

```diff
-def foo(&block)
+def foo(&)
   block_method do
-    bar(&block)
+    bar(&)
   end
 end
```

どちらのパーサーでもブロック内に `getblockparamproxy` があります。MRI がバイナリに保存する [outer_variables](https://github.com/ruby/ruby/blob/v4_1_0_preview2/compile.c#L13964) を見ると、Prism では外側の仮引数への参照が 1 件から 0 件に変わりました。parse.y では前後とも 1 件です。

## 比較方法

Linux x86_64、MRI 4.1.0preview2（`30054fe83a`）、組み込み Ruby::Prism 2.1.0、RuboCop 1.93.0、rubocop-ast 1.54.0 を使用しました。実行例の RuboCop 設定は `TargetRubyVersion: 4.1`、`NewCops: disable` です。文字列の凍結を指定するマジックコメントはありません。

集計では各組の元のソースと最終版を比較し、`--sources=iseq --parsers=prism` と `--sources=iseq --parsers=parse.y` を別々に指定しました。Queneau の既定条件で位置情報、ノード番号、行トレースイベント、ローカル変数表の名前などを除いて比較します。77 組については `Queneau::Bytecode.capture` でも同じ結果を確認しました。

命令名を子 ISeq まで順に調べると、不一致だった側で命令名の列が変わったのは 60 組です。残り 17 組のうち 13 組は文字列などのオペランドに差があり、4 組は外側の変数への参照の表にだけ差がありました。

```ruby
require "queneau"

before = "def Test.func\n  return something\nend\n"
after = before.sub("return ", "")

%i[prism parsey].each do |parser|
  images = [before, after].map do |source|
    Queneau::Bytecode.capture(source, "example.rb", parser: parser)
  end
  p [parser, images.first == images.last]
  [before, after].each do |source|
    puts RubyVM::InstructionSequence.public_send(:"compile_#{parser}", source).disasm
  end
end
# [:prism, false]
# [:parsey, true]
```

## 77 組の出典

各リンクは修正例を含む RuboCop v1.93.0 の spec を指します。同じ行の共有 example から複数の入力を取得した場合があります。

| Cop | Prism だけ | parse.y だけ | spec の行番号 |
| --- | ---: | ---: | --- |
| `Layout/HeredocIndentation` | 0 | 1 | [148](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/heredoc_indentation_spec.rb#L148) |
| `Layout/LineContinuationLeadingSpace` | 0 | 4 | [152](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_continuation_leading_space_spec.rb#L152), [165](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_continuation_leading_space_spec.rb#L165), [336](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_continuation_leading_space_spec.rb#L336), [349](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_continuation_leading_space_spec.rb#L349) |
| `Layout/LineLength` | 0 | 10 | [921](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L921), [1274](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1274), [1288](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1288), [1301](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1301), [1315](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1315), [1329](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1329), [1343](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1343), [1403](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1403), [1426](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1426), [1440](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/line_length_spec.rb#L1440) |
| `Layout/RedundantLineBreak` | 0 | 1 | [342](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/redundant_line_break_spec.rb#L342) |
| `Layout/TrailingWhitespace` | 0 | 2 | [229](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/trailing_whitespace_spec.rb#L229), [270](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/layout/trailing_whitespace_spec.rb#L270) |
| `Lint/LiteralAsCondition` | 0 | 7 | [18](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L18), [79](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L79), [95](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L95), [116](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L116), [159](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L159), [192](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L192), [207](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_as_condition_spec.rb#L207) |
| `Lint/LiteralInInterpolation` | 1 | 0 | [337](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/literal_in_interpolation_spec.rb#L337) |
| `Lint/RedundantSplatExpansion` | 0 | 5 | [259](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L259), [343](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L343), [354](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L354), [365](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L365), [450](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/redundant_splat_expansion_spec.rb#L450) |
| `Lint/TripleQuotes` | 0 | 1 | [82](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/triple_quotes_spec.rb#L82) |
| `Lint/Void` | 0 | 2 | [768](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/void_spec.rb#L768), [1209](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/lint/void_spec.rb#L1209) |
| `Naming/BlockForwarding` | 0 | 4 | [299](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/naming/block_forwarding_spec.rb#L299), [319](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/naming/block_forwarding_spec.rb#L319), [341](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/naming/block_forwarding_spec.rb#L341), [364](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/naming/block_forwarding_spec.rb#L364) |
| `Style/HashSyntax` | 0 | 1 | [211](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/hash_syntax_spec.rb#L211) |
| `Style/IfWithSemicolon` | 0 | 1 | [26](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/if_with_semicolon_spec.rb#L26) |
| `Style/OneLineConditional` | 0 | 4 | [116](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/one_line_conditional_spec.rb#L116) × 3, [284](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/one_line_conditional_spec.rb#L284) |
| `Style/ParenthesesAroundCondition` | 0 | 2 | [408](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/parentheses_around_condition_spec.rb#L408), [427](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/parentheses_around_condition_spec.rb#L427) |
| `Style/RedundantReturn` | 0 | 14 | [25](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L25), [40](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L40), [181](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L181), [239](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L239), [260](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L260) × 2, [287](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L287), [302](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L302), [317](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L317), [336](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L336), [355](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L355), [371](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L371), [387](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L387), [444](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/redundant_return_spec.rb#L444) |
| `Style/SymbolArray` | 2 | 0 | [336](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/symbol_array_spec.rb#L336), [347](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/symbol_array_spec.rb#L347) |
| `Style/TernaryParentheses` | 0 | 15 | [118](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L118), [151](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L151), [162](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L162), [173](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L173), [184](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L184), [273](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L273), [318](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L318), [533](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L533), [800](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L800), [811](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L811), [822](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L822), [857](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L857), [970](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L970), [981](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L981), [992](https://github.com/rubocop/rubocop/blob/v1.93.0/spec/rubocop/cop/style/ternary_parentheses_spec.rb#L992) |
