# 文字列の変換を省いたときの同一性と凍結状態

[呼び出し箇所の調査](effects.ja.md)で見つかった 389 組を検証しました。RuboCop 1.93.0 の公式 spec から取り出した `Lint/RedundantTypeConversion` の 63 組と `Lint/LiteralInInterpolation` の 326 組です。いずれも `to_s` の呼び出し情報が減り、`--lean --sources=iseq,flow,guards` が `ISeq` の違いで保留した修正です。

**明示的な `to_s` を省く 31 組で、呼び出し先に条件を置くと一致を証明できました。** 文字列補間では、190 組で結果の文字列を変更したときの挙動が変わり得ます。[`--assume=string-conversion`](assumptions.ja.md#string-conversion) を指定すると最初の 31 組を採用します。補間で生成される文字列は、[`--assume=literal-interpolation` での検証](interpolation.ja.md)で別に扱います。

## 明示的な `to_s` の削除

`'abc'.to_s` と `'abc'` は、組み込みの [`String#to_s`](https://github.com/ruby/ruby/blob/30054fe83a/string.c#L9661-L9667) を通常の `String` に対して使うと、同じオブジェクトを返します。文字列を作り直さないので、凍結状態も維持します。

| 修正前の形 | 組数 | 確認できた範囲 |
| --- | ---: | --- |
| `'abc'.to_s`、`'abc'&.to_s` など | 29 | 呼び出し先が組み込みなら参照も終了状態も一致 |
| `'abc'.to_s.bar`、`'abc'&.to_s.bar` | 2 | 同じ条件で `bar` への入力も一致。`bar` が例外を投げる場合を含む |
| `String.new(...)` や `String(...)` の戻り値への呼び出し | 20 | オブジェクトを作るメソッドや変換の結果が未確認 |
| `foo.to_s.to_s`、`inspect.to_s`、`to_json.to_s` など | 12 | 直前のメソッドが何を返すか未確認 |

前半の 31 組も、IBF だけでは実際の呼び出し先を特定できません。たとえば [`refine String` の例](safe-autocorrection.ja.md#refinements-と-to_s)では、`rubocop -a` と `-A` のどちらでも出力が `"HELLO"` から `"hello"` に変わりました。呼び出し自体を `TracePoint` で観測する場合にも差が出ます。

レシーバーの型にも条件があります。組み込みの `String#to_s` でも、サブクラスのインスタンスからは `String` のコピーを作ります。

```ruby
class Label < String
end

s = Label.new("abc").freeze
t = s.to_s
p [t == s, t.equal?(s), t.class, t.frozen?]  # [true, false, String, false]
```

## 文字列補間をリテラルに変える場合

`"#{1}"` も `"1"` も中身は `1` です。次の表は、同じ式を 2 回評価して得た文字列を `equal?` で比較し、初回の追記も試した結果です。警告は `-W:deprecated` を有効にした場合です。

| 式 | `frozen_string_literal` | `frozen?` | 同じ参照を再利用 | `<< "!"` |
| --- | --- | --- | --- | --- |
| `"#{1}"` | 指定なし、`false`、`true` | `false` | しない | 成功 |
| `"1"` | 指定なし | `false` | しない | 警告を出して成功 |
| `"1"` | `false` | `false` | しない | 成功 |
| `"1"` | `true` | `true` | する | `FrozenError` |

指定なしのリテラルは MRI が `chilled` と呼ぶ状態です。`frozen?` と `equal?` の両方を調べても、[最初の変更で生じる警告](https://github.com/ruby/ruby/blob/30054fe83a/error.c#L4337)は区別できません。この警告は実行時に発生します。コンパイル時の警告比較では検出できません。

### 326 組での内訳

修正前後を同じオプションでコンパイルし直し、正常に終了した場合にどの命令が返り値を作るか調べました。修正案は 3 通りとも同じものです。

| コンパイル設定 | 通常の可変文字列同士 | 可変から `chilled` | 可変から凍結済み | 分類外 |
| --- | ---: | ---: | ---: | ---: |
| 指定なし | 126 | 190 | 0 | 10 |
| `frozen_string_literal: true` | 126 | 0 | 190 | 10 |
| `frozen_string_literal: false` | 316 | 0 | 0 | 10 |

190 組のうち、186 組は式の値をそのまま返し、4 組はローカル変数にも代入します。分類外は配列、正規表現、シンボル、バッククォートを使う例です。表は文字列を生成する命令の分類です。利用者のプログラムが実際に追記するかは分かりません。同じ列に入った 2 式でも、文字列の中身、変換の副作用、例外が一致するとは限りません。

### 補間時の `to_s`

補間には [`objtostring`](https://github.com/ruby/ruby/blob/30054fe83a/vm_insnhelper.c#L6647-L6699) と [`anytostring`](https://github.com/ruby/ruby/blob/30054fe83a/string.c#L1963-L1968) が使われます。すでに文字列であれば、サブクラスも含めて `to_s` の探索をせず元の参照を使います。`String` のサブクラスで `to_s` を上書きした場合も、明示的な呼び出しだけがその実装を使いました。

326 組で `objtostring` は修正前 515 箇所、修正後 126 箇所でした。差の 389 は命令の個数で、この調査の対象となった 2 Cop の合計組数とは別の数です。修正前に、直前の生成命令からすでに文字列だと判別できたのは 1 箇所です。`"this is #{"#{1}"} silly"` の外側の変換でした。内側には整数の変換が残るため、外側の変換の省略だけでは修正全体を証明できません。

## Lean が検査したこと

[開発用の検査器](../tool/flow_check/experiments/StringEffects.lean)は、Ruby から修正前後の `ISeq#to_binary` を受け取ります。Cop 名や Ruby 側の分類は証明に使いません。

- `checked` と `conditional` は、単一の文字列リテラルへの `.to_s` または `&.to_s` と、その後に引数なしの呼び出しが最大 1 個続く形を対象にします。両側の命令と辺、文字列のバイト列、エンコーディング、文字列の状態、メソッド名、フラグを照合します。対象の `to_s` が通常の `String` の組み込み実装に解決されるという前提で、6 ステップ以上の実行で割り込み確認、返り値または例外、参照、外部状態の一致を示します。31 組はコンパイル設定 3 通りすべてでこの条件付き証明の対象でした。
- `reuse_iff` と `observations` は、同じ場所を 2 回評価したときの参照の再利用、凍結状態、初回の追記の結果を表すモデルについての定理です。`different` は、返り値の生成方法の分類が異なると、このモデルで少なくとも一つの観測が異なることを示します。追記は通常の警告処理を仮定しています。
- `string_coercion` は、スタックの先頭が文字列なら `dup; objtostring; anytostring` が元の参照と状態を保つことを、後続の処理を限定せずに示します。後続の [`concatstrings`](https://github.com/ruby/ruby/blob/30054fe83a/string.c#L4034-L4058) による新規割り当てまでは省略できません。

これらは MRI の C 実装を参考にした実行モデルの定理です。割り当ての失敗、呼び出しのトレース、モデルと C 実装の一般的な対応は証明の範囲外です。既知の文字列に対する補間の局所的な証明と、明示的な `to_s` の削除を同じ規則で扱うことはできません。

## 測定と再現

2026 年 12 月 26 日、MRI 4.1.0preview2（`30054fe83a`、Prism）、Lean 4.24.0 で測定しました。対象を [前の調査](effects.ja.md)と同じ入力全体に広げると、`to_s` の呼び出し情報が減った保留分は RuboCop 本体で 454 組、rubocop-rspec 3.11.0 で 5 組、rubocop-rails 2.38.0 で 4 組、標準ライブラリの保留 229 件では 0 件でした。条件付き証明に一致したのは上記の 31 組だけでした。

[公式 spec の抽出結果](../tool/cop_audit/README.md)を読み、対象の Ruby コードは実行しません。[MRI のテスト](../test/lean_strings_check.rb)では固定した短いコードだけを実行します。

```sh
(
  cd tool/flow_check
  lake build flow-check array-effects string-effects
  lake env lean experiments/StringEffectsTests.lean
)
bundle exec ruby test/lean_strings_check.rb
audit=tool/flow_check/experiments/strings.rb
bundle exec ruby "$audit" "$out"/{parser,index-parser}_{prism,whitequark}.jsonl > strings.jsonl
bundle exec ruby "$audit" "$out"/rspec-{prism,whitequark}.jsonl > strings-rspec.jsonl
bundle exec ruby "$audit" "$out"/rails-{prism,whitequark}.jsonl > strings-rails.jsonl
bundle exec ruby "$audit" "$out/real.jsonl" > strings-stdlib.jsonl
```

標準エラーに Cop ごとの集計、標準出力に各組の結果を出します。`sites` は指定なしでの修正前後の静的な集計です。`explicit` は明示的な送信、その他は補間時の直前の生成命令から読んだ型で、型を推定できないときは `unknown` です。`output` は各設定での返り値の生成方法を示し、`-` は分類外です。`conditional` は呼び出し先に条件を置いた証明の対象かどうかを示し、`status` は Queneau 自身の判定です。
