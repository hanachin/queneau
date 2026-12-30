<p align="center">
  <img src="queneau.svg" alt="Queneau" width="156" height="156">
</p>

# Queneau

[日本語](README.ja.md)

Queneau is an alternative to `rubocop -a` for MRI 4.1. It compares Ruby code before and after each proposed edit, so it can accept unsafe corrections from `rubocop -A` too.

[What Queneau checks](#what-queneau-checks) · [Install](#install) · [RuboCop configuration](#rubocop-configuration) · [Preview changes](#preview-changes) · [Edit files](#edit-files) · [Create commits](#create-commits) · [Verify commits](#verify-commits) · [Comparison options](#comparison-options)

## What Queneau checks

`rubocop -a` applies corrections that RuboCop classifies as safe. **Queneau can accept one correction from a cop and hold back another from the same cop.**

By default, Queneau compares the Prism syntax trees first. If they differ, it compares the Ruby bytecode. Either match is enough when the [shared checks](#default-checks) also pass. Each accepted edit becomes the starting point for the next comparison.

<details>
<summary>How Queneau tries fixes, with examples</summary>

```mermaid
flowchart TD
    A["Try all fixes for one cop<br/>in a single file"] --> B{"Do the checks pass?"}
    B -->|Yes| C["Use the edited file<br/>for the next comparison"]
    B -->|No| D["Try one offense at a time"]
    D -->|Pass| C
    D -->|Fail| G["Check further proposals from that cop<br/>against the last accepted version"]
    G -->|Pass| C
    G -->|No match| E["Keep the current version<br/>and log the reason"]
    C --> F["Check the updated file<br/>for more fixes"]
```

Queneau first tries all fixes from one cop in a file. If the checks fail, it tries individual fixes from the top of the file. After accepting one fix, it asks RuboCop for a fresh list. Individual checks resume at the same position in that list and wrap around to revisit earlier fixes.

RuboCop may take several passes to fix one expression. If neither the batch nor any individual fix matches, Queneau compares [later proposals from that cop](doc/repeated-reads.ja.md#途中案を採用できなくても完成案が通る例) directly with the last accepted version. Rejected intermediate versions stay off disk.

Queneau moves to the next cop when the current one can make no further changes. It repeats the full set until a pass makes no changes.

- Queneau allows differences that are usually incidental to formatting. For example, removing a blank line can change the value of `__LINE__`.
- Queneau checks details that are likely to affect behavior. For example, it holds back an edit that removes `# frozen_string_literal: true`, which freezes string literals.

[62 examples from RuboCop 1.93.0](doc/safe-autocorrection.md) show how `rubocop -a` affected return values, exceptions and tool output, including changes Queneau accepted. The [RSpec and Rails results](doc/extensions.md) cover both `-a` and `-A` for the two plugins.

</details>

## Install

```sh
bundle add queneau --group=development --require=false
```

or

```sh
gem install queneau
```

## RuboCop configuration

**Queneau uses your existing `.rubocop.yml`.** No additional configuration file is required.

Settings in subdirectories and exclusions inherited from `.rubocop_todo.yml` apply. Queneau respects disabled cops, `Exclude`, `AutoCorrect: false` and inline `# rubocop:disable` directives, even with `--only`.

- File edits, `--stdin` and `--diff` use your local configuration by default.
- `--head` uses the configuration stored in HEAD. `--commit` uses the configuration on the target branch.
- `--verify` compares code stored in Git directly and skips RuboCop configuration.

## Preview changes

`--diff` leaves files untouched. It writes the patch to stdout and the decision log to stderr.

```sh
queneau --diff
```

`queneau --head --diff` shows what would change in the committed version at HEAD.

An empty patch can still leave offenses unresolved. Even a correction marked safe can fail Queneau’s checks.

### See why a correction passed or was held

```sh
queneau --preview --explain
```

`--explain` adds an `explanation` to the decision log. Each step shows which comparison passed or where the check stopped. With `--lean`, it can also show facts established by branches and which assumptions the proof used. With `--diff` or `--stdin`, the log goes to stderr. [Examples and field reference](doc/explain.md)

<details>
<summary>Decision logs, exit codes and troubleshooting</summary>

`queneau --preview > decisions.jsonl` records decisions without editing files. `--dry-run` is an alias. The log has one JSON object per line.

- `complete` reports file, skip, step and commit counts. `changed` counts files in working file and stdin runs. Git runs report the final `tree` ID.
- Each `decision` covers one cop in one file. `matched` means all proposed fixes passed, `partial` means some passed and `held` means none passed. `pending` counts remaining corrections. `reason` identifies the difference, such as `ISeq`, `AST`, `comments` or `warnings`. `unsafe: true` reflects RuboCop’s classification.
- `matched_by` shows which comparison passed for the last edit accepted in that decision. The first match is recorded as `prism_ast`, `parsey_ast`, `prism_iseq` or `parsey_iseq`. With `flow` enabled, you may also see `prism_flow` or `parsey_flow`. For `--verify`, the log lists the result for each file.
- Exit status `0` means the run completed, even with skipped files or pending edits. Invalid arguments, processing errors and failed verification return `2`. `QUENEAU_DEBUG=1` adds error details.
- `skipped` records explain why a file could not be checked. Queneau expects UTF-8 Ruby files with LF endings, no BOM, no NUL and no `__END__`. It skips symlinks and embedded templates and refuses to replace hard links. A write failure can leave earlier files updated.
- A cycle or limit stops the run before a new branch is created. `--max-passes` defaults to 20 including the final check. `--max-attempts` defaults to 4096 candidates per file and cop per pass.

RuboCop configuration, plugins, Git filters and hooks can run code.

</details>

## Edit files

By default, `queneau` rewrites files in place. With no paths, it checks the current directory and its subdirectories, including uncommitted changes and untracked files.

```sh
queneau lib/user.rb
```

Queneau also accepts multiple files and directories.

```sh
queneau lib spec
```

`--only` limits corrections to the named cops. It accepts full cop names separated by commas.

```sh
queneau --only Style/AndOr,Style/StringLiterals
```

### Standard input

`--stdin PATH` reads source from stdin and writes the corrected source to stdout. The decision log goes to stderr.

```sh
printf '%s\n' 'p "hello"' | queneau --stdin lib/user.rb
```

The path selects the settings and exclusions. Queneau never writes to that path, and the file need not exist. Excluded or unsupported input passes through unchanged. `queneau -` uses `stdin.rb` as the path.

### Parallel runs

The default number of jobs is the CPU count. `queneau -j4` or `queneau --jobs 4` processes up to four files at once.

## Create commits

`--commit` groups accepted edits into **one commit per cop** on the current branch.

```sh
queneau --commit
```

Queneau checks committed code across the entire repository. It leaves out staged changes, unstaged changes and untracked files.

| Option | Result |
| --- | --- |
| `--commit` or `--commit=cop` | Group fixes from the same cop across all affected files into one commit. |
| `--commit=all` | Combine all accepted edits into one commit. |
| `--branch NAME` | Choose a local branch with either mode. New branches start at HEAD. Existing branches start at their own tip. |

On the current branch, Queneau updates the checkout after verification. It stops if a file it would change has local edits. A different branch, as in `queneau --commit --branch queneau/style`, leaves the checkout untouched.

Queneau also checks each commit’s full diff against its parent using the same options. If [the individual edits pass but the combined diff fails](doc/number-validation.ja.md#65-宣言で履歴を作り直した場合), Queneau stops before updating the branch.

A later cop can make more fixes possible for an earlier cop. In `--commit=cop` mode, the additional fixes go into a separate commit.

## Verify commits

`--verify` reads committed changes without modifying files, the index or branches. It runs separately from `--commit`.

| Command | What it checks |
| --- | --- |
| `queneau --verify` | HEAD against its parent |
| `queneau --verify main` or `queneau --verify=cop main` | Each commit in `main..HEAD` against its parent, newest first |
| `queneau --verify=all main` | The combined diff from `main` to HEAD |
| `queneau --verify main..cleanup` | Each commit on `cleanup` after `main`, without switching branches |

The base is excluded. The range must be a straight line of commits with no merges. To check just one commit, `queneau --verify REV^..REV` compares it with its parent. `--verify HEAD` is shorthand for checking the latest commit.

Each commit can pass on its own while the combined diff fails. One edit might preserve the syntax tree and the next might preserve bytecode. Conversely, a later edit can undo a change that failed an earlier check. After squashing, Git only retains the combined diff in that commit, so both modes check the same pair of versions.

Successful verification produces one JSON line per pair of commits with both IDs and the result for each file. Verification stops at the first failure with exit status `2`. When using Lean, Queneau prints success records only after the entire range passes. Add `--explain` to see the evidence checked against the stored versions of each file.

## Comparison options

`--verify` uses the comparison options supplied at verification time. For example, `queneau --verify --sources=ast,iseq,flow` checks the latest commit with `flow` added to the default sources.

### Default checks

| Comparison | What must match | What can change |
| --- | --- | --- |
| Comments (all comparisons) | Text, count and order of nonempty comments, magic comment keys and values, and the leading `#!` line | Positions, empty `#` comments and whitespace at the edges of comment text |
| Abstract syntax tree (AST) | Structure of expressions and statements, variable names and literal values, including the sign of floating-point zero | Source positions and node IDs |
| Instruction sequences (ISeq) | Instructions and operands, including those in methods and blocks, literal values, exception handlers and call flags | `source_hash`, line and column positions, node IDs, line trace events and names in the local variable table |

Parser warnings and the values of `__LINE__` can also change by default.

### Adding checks with `--compare`

If any of the specified values change, Queneau holds back an edit it would otherwise accept.

```console
$ echo 'p proc { |price| 0 }.parameters' | queneau -
p proc { |_price| 0 }.parameters

$ echo 'p proc { |price| 0 }.parameters' | queneau --compare=local-variable-names -
p proc { |price| 0 }.parameters
```

Multiple checks are comma-separated, as in `--compare=warnings,line-numbers`.

| Check | What must match | Example held back with this check |
| --- | --- | --- |
| `warnings` | Type, level, message, count and order of Prism warnings. Positions can change. | Aligning an `end` clears an indentation warning. |
| `empty-comments` | Count and order of comments, including empty `#` comments | Removing a line containing only `#` |
| `comment-whitespace` | Leading and trailing whitespace in comment text. Combine with `empty-comments` to include empty comments. | Changing `#hello` to `# hello` |
| `line-numbers` | Values of `__LINE__` in source order | Removing a blank line before `puts __LINE__` |
| `local-variable-names` | Local variable names, including parameters and variables that hold rescued exceptions | Renaming the unused parameter `x` in `def f(x) = 1` to `_x` |
| `node-ids` | The `node_id` of each instruction sequence and the `node_ids` of its instructions | Changing `p (1)` to `p 1` changes the node IDs. |
| `trace-events` | Line trace events on each instruction. Line numbers can change. | Rewriting a multiline `if` as a modifier can reduce `TracePoint` line events from two to one. |

`node-ids` and `trace-events` check bytecode metadata. Either one restricts comparison to `iseq`. Omitting `iseq` from an explicit `--sources` list in that case is an error.

### Skipping a bytecode check with `--ignore`

If only the specified values change, Queneau accepts an edit it would otherwise hold back.

```console
$ echo 'price()' | queneau -
price()

$ echo 'price()' | queneau --ignore=vcall -
price
```

| Check | What Queneau skips | Example allowed with this option |
| --- | --- | --- |
| `vcall` | Only the `VCALL` flag in bytecode. The checks for method names, arguments, other flags and syntax trees stay the same. | Changing `price()` to `price`. If the method is undefined, the exception changes from `NoMethodError` to `NameError`. |

### Choosing sources and parsers

An edit can [leave behavior unchanged under parse.y and still change it under Prism](doc/iseq-parsers.md). That’s why Queneau defaults to Prism alone, matching MRI 4.1’s standard parser.

| Option | Available values | Default |
| --- | --- | --- |
| `--sources` | Syntax tree `ast`, bytecode `iseq`, control flow `flow` | `ast,iseq` |
| `--parsers` | `prism`, `parse.y` | `prism` |

Both options take comma-separated lists. Queneau tries each source in order, testing the listed parsers in order for each source. It stops at the first match. For example, `--sources=iseq,ast` checks bytecode first. With `--parsers=prism,parse.y`, a match with **either parser** is enough.

### Compare control flow (experimental)

```sh
queneau --sources=ast,iseq,flow --diff
```

Putting `flow` last adds a check for fixes that fail both the syntax tree and bytecode comparisons. For example, changing `return 42` to `42` at the end of a method can remove unreachable instructions. Queneau can accept this change if the instructions and operands match along every reachable path.

Queneau checks jumps and branch directions too. It holds back changes to instruction sequences with exception handlers or unsupported operations. Using `--sources=flow` alone requires a control-flow match. [Measurements and limitations (Japanese)](doc/control-flow.md#双模倣による比較)

### Check every edit with Lean 4

```sh
queneau --lean --diff
queneau --lean --verify
```

`--lean` sends the two byte strings from MRI’s `ISeq#to_binary` directly to Lean 4. Lean checks that it can reconstruct each input byte for byte before normalizing and comparing the bytecode. It uses Prism and tries `iseq,flow` in that order. It also preserves local variable names, `__LINE__` values and the distinction between `price` and `price()`. AST, parse.y and `--ignore` are unavailable in this mode.

This mode supports 64-bit little-endian systems. The first run uses Lake from [Lean 4.24.0](https://lean-lang.org/install/) to build and cache the checker from the gem. `--lean=PATH` uses an existing checker executable. If the checker fails, Queneau stops before writing files or updating a branch.

The proofs cover reconstruction of accepted binaries, the fields preserved by normalization and execution paths through the bytecode model. Code that reads its own source or observes locations can still behave differently. [What Lean checks and what it assumes](doc/design.md#scope-of-the-lean-4-checker)

### Compare branches using known values (experimental)

```sh
queneau --lean --sources=iseq,flow,guards --diff
```

`guards` tracks what each branch tells us about a value. For example, immediately inside `if x`, Queneau can accept `x.foo` in place of `x&.foo` when both reads refer to the same local variable. It also checks some changes to [parallel assignments and trailing `return` statements](doc/frame-moves.ja.md). It makes no assumptions about the return value of a Ruby method. The model excludes changes to locals from line tracing. [Conditions and measurements (Japanese)](doc/guard-flow.ja.md)

### Consult type information (experimental)

```sh
queneau --lean --types=rbs --preview --explain
queneau --lean --trust=rbs:Session#current_user:non-nil --diff
```

`--types` asks RBS, Spinel or TypeProf about conditions left open by the bytecode check. Looking up a type alone never authorizes an edit.

`--trust` grants permission for a specific provider, method and return property. The second command assumes that calls to `current_user` on `self` inside `Session` reach the declared implementation and return a non-`nil` value on normal completion. The grant covers zero-argument calls in that class only. A call that passes on one required parameter, such as `lookup(id)`, needs a separate grant such as `rbs:Session#lookup/1:non-nil`. [Supported versions, signature examples and limits (Japanese)](doc/type-evidence.ja.md#使い方と適用範囲)

### Make assumptions about Ruby behavior (experimental)

With `--assume`, Lean 4 rechecks edits that the usual comparisons held back. All assumptions are off by default.

```sh
queneau --assume=exception-construction,numeric-predicates --diff
queneau --assume='non-false:lstat!' --diff
queneau --assume=string-concatenation,utf8:path --diff
```

| Option value | Assumption | Example edit |
| --- | --- | --- |
| `exception-construction` | The supported exception classes and `raise` follow Ruby’s standard exception protocol | `raise ArgumentError.new(msg)` → `raise ArgumentError, msg` |
| `non-false:lstat!` | A zero-argument call to `lstat!` may return `nil` but never `false` | After `s = lstat!`, `s && s.file?` → `s&.file?` |
| [`non-nil:fetch/1`](doc/repeated-reads.ja.md#引数とブロックを区別する) | A call to `fetch` with one positional argument and no block never returns `nil` | `x.fetch(k)&.run` → `x.fetch(k).run` |
| [`non-nil:one/0/block`](doc/repeated-reads.ja.md#引数とブロックを区別する) | A call to `one` with a literal block and no positional arguments never returns `nil` | `x.one { work }&.run` → `x.one { work }.run` |
| [`non-nil:one/0/blockarg`](doc/repeated-reads.ja.md#先にある分岐の飛び先が変わる場合) | A call to `one` with an explicit `&` argument, including `&nil`, and no positional arguments never returns `nil` | `x.one(&callback)&.run` → `x.one(&callback).run` |
| `sync-yield:map,yield-non-false:map:x` | `map` yields synchronously and the block argument `x` is never `false` | `x && x.foo` → `x&.foo` |
| `sync-yield:map,yield-truthy:map:x` | `map` yields synchronously and `x` is neither `nil` nor `false` | `x.foo if x` → `x&.foo` |
| [`integer-order:mon`](doc/integer-order.ja.md) | `mon` is an integer and comparisons with an integer literal follow ordinary integer ordering | `12 < mon` → `mon > 12` |
| [`numeric-predicates`](doc/number-stores.ja.md) | In every file, calls such as `size` return numbers. External code leaves the assigned locals unchanged. | `n = xs.size` followed by `n > 0` → `n.positive?` |
| [`numeric-predicates,integer-order:sec`](doc/timeout-comparison.ja.md) | At this comparison the local `sec` holds an integer. The comparison and predicate use ordinary integer operations. | `0 > sec` → `sec.negative?` |
| [`numeric-predicates,file-number:lib/prime.rb:%`](doc/file-numbers.ja.md) | The additional assumption that `%` returns a number applies only to `lib/prime.rb` | `n % 7 == 0` → `(n % 7).zero?` |
| [`numeric-predicates,block-number:lib/a.rb:run:xs.each_with_index:2:i`](doc/number-scope.ja.md) | This block's second parameter `i` receives a number on every call and external code leaves it unchanged | `i == 0` → `i.zero?` |
| `string-concatenation,utf8:path` | `path` is a UTF-8 string and interpolation preserves the result and effects of concatenation | `path + "/"` → `"#{path}/"` |
| `program-name-alias` | `$0` and `$PROGRAM_NAME` read the same global variable | `File.basename($0)` → `File.basename($PROGRAM_NAME)` |
| [`global-alias:$!:$ERROR_INFO`](doc/global-aliases.ja.md) | Both names already read the same global at every access. This does not permit adding `require 'English'` | `warn($!)` → `warn($ERROR_INFO)` |
| `hash-key-alias` | `has_key?` and `key?` call the same Hash implementation and the method name is unobserved | `h.has_key?(k)` → `h.key?(k)` |
| [`method-alias:Integer:day:days`](doc/extensions.md#declaring-method-aliases) | On an integer literal, both names select the same method and the called name has no effect | `1.days.ago` → `1.day.ago` |
| [`identity:Integer:to_i`](doc/identity.ja.md) | On an exact `Integer`, `to_i` returns its receiver with no effects, exceptions or interrupt checks | `42.to_i` → `42` |
| [`returns:to_i:Integer,identity:Integer:to_i`](doc/identity.ja.md) | A successful `to_i` returns an exact `Integer`, so the second call has the property above | `x.to_i.to_i` → `x.to_i` |
| [`returns:Hash.new/1:Hash,identity:Hash:to_h`](doc/identity.ja.md#戻り値の宣言を絞る) | With one positional argument, `Hash.new` returns an exact `Hash`, and `to_h` returns it unchanged without effects | `Hash.new(0).to_h` → `Hash.new(0)` |
| [`truthy:local:x`](doc/repeated-reads.ja.md) | The local variable `x` is neither `nil` nor `false` at the guard | `x.run if x` → `x&.run` |
| [`pure:source,non-false:source`](doc/repeated-reads.ja.md) | Repeating `source` has no effects and returns the same value. The result may be `nil` but cannot be `false` | `source && source.run` → `source&.run` |
| [`pure:[]/1,truthy:[]/1`](doc/repeated-reads.ja.md#引数を含む呼び出しを読み直す場合) | A one-argument lookup has no side effects, returns the same value each time and never returns `nil` or `false` | `x[k].run if x[k]` → `x[k]&.run` |
| [`preserved-stack`](doc/guard-flow.ja.md#合流点に届く値) | If an interrupt handler returns normally, suspended operands are unchanged. Locals may change. | After `y = x ? false : 1`, `y&.name` → `y.name` |
| [`unobserved-branch-polls`](doc/branch-polls.ja.md#真偽の両方があり得る場合) | [Selected branch polls](doc/branch-polls.ja.md#複数の条件を短絡評価する場合) are silent on either side. Extra copies of the tested value at paired polls are unobserved. Here `x` is a local variable | `x ? x : fallback` → `x \|\| fallback` |
| [`non-false:local:x,unobserved-branch-polls`](doc/branch-polls.ja.md#条件を省いた呼び出しを元の版と比べる) | Local `x` may be `nil` but cannot be `false`. The change to the branch polls has no observable effect | `x.run if x` → `x&.run` |
| [`nil-result:respond_to?/sym/work:false,unobserved-branch-polls`](doc/branch-polls.ja.md#nil-への呼び出しが増える場合) | `nil.respond_to?(:work)` returns `false` with no observable effects. The omitted branch poll has no effect | `if x&.respond_to?(:work)` → `if x.respond_to?(:work)` |
| [`boolean:ready?,unobserved-branch-polls`](doc/branch-polls.ja.md#条件式から真偽値を取り出す場合) | `ready?` returns exactly `true` or `false` on success. The omitted branch poll has no effect and its count is unobserved | `ready? ? true : false` → `ready?` |
| [`truthy:to_s,unobserved-branch-polls`](doc/branch-polls.ja.md) | `to_s` returns a truthy value on success. The omitted branch poll delivers no interrupt, leaves state unchanged and its count is unobserved | `x.to_s or fallback` → `x.to_s` |
| [`stable-read:@sum,unobserved-branch-polls,unobserved-forward-jumps`](doc/stable-reads.ja.md) | Reading `@sum` is silent, cannot raise and gives the same object across the test. | `if ready?` followed by `@sum +=` in each arm → `@sum += if ready? … end` |
| [`closed-captures,unobserved-forward-jumps`](doc/forward-jumps.ja.md#ローカル変数に代入する場合) | Only captures in the compiled file can expose reassignment when sharing a Proc. Extra forward jump checks are silent | `if c then x = 1 else x = 2 end` → `x = if c then 1 else 2 end` |
| [`unobserved-forward-jumps`](doc/forward-jumps.ja.md) | Unmatched interrupt checks at forward jumps neither deliver interrupts nor change state, and their count is unobserved | `if c then $x = 1 else $x = 2 end` → `$x = if c then 1 else 2 end` |
| [`unobserved-repeat:fetch,non-false:fetch`](doc/repeated-reads.ja.md#最初の読み取りで状態が変わる場合) | The first call may change state. After a truthy result the repeat returns the same object with no observable effects or internal interrupt checks | `fetch && fetch.succ` → `fetch&.succ` |
| [`nil-comparison,unobserved-branch-polls`](doc/repeated-reads.ja.md#false-も呼び出しの対象になる場合) | `nil?` has its usual effect-free behavior and the changed branch polls have no observable effect. Both versions call `run` on `false` | `x.run unless x.nil?` → `x&.run` |
| [`non-nil:local:x,nil-comparison,boolean-negation`](doc/repeated-reads.ja.md#条件にメソッド呼び出しがある場合) | Local `x` may be `false` but cannot be `nil`. Both tests have their ordinary behavior | `x.to_s if !x.nil?` → `x&.to_s` |
| `non-false:local:x` | Local `x` cannot be `false` at the read | `x && x.run` → `x&.run` |
| [`nil-comparison`](doc/predicate-observations.ja.md) | `nil?` and comparisons with `nil` on the right give the usual booleans without side effects | `x == nil` → `x.nil?` |
| `boolean-negation` | `!` inverts truthiness without side effects | `!work; done` → `work; done` |
| [`array-index`](doc/array-index.ja.md) | Ordinary Array indexing with stable length and no observable effects from computing the offset. The same positions must be selected at every array length | `a[0...a.size - 2]` → `a[0...-2]` |
| `endless-slice` | An Array or String is sliced from an integer index and building the range has no side effects | `a[i..-1]` → `a[i..]` |
| [`literal-interpolation`](doc/interpolation.ja.md) | Constants use ordinary Ruby formatting, temporary conversions have no visible effects and string encodings are compatible | `"#{name}/#{42}"` → `"#{name}/42"` |
| `string-conversion` | `to_s` returns a string and returns its receiver without side effects on plain strings | `x.to_s&.strip` → `x.to_s.strip`, `'hello'.to_s` → `'hello'` |

`sync-yield:map` assumes that `map` waits for each block call to finish, never lets the block escape and propagates exits and exceptions unchanged. The assumption applies to every call named `map`, including `xs.lazy.map`, where the assumption can fail. The argument condition must hold on every invocation. [Examples with ordinary blocks and with `rescue` and `ensure` (Japanese)](doc/repeated-yields.ja.md)

Assumptions can be combined within a single method, including [changes on both sides of a branch (Japanese)](doc/forward-jumps.ja.md#同じメソッド内で別の修正と組み合わせる場合). With `--lean --sources=iseq,flow,guards`, Queneau can also verify a split parallel assignment alongside an edit in another method. In [the `optparse.rb` example (Japanese)](doc/mixed-frames.ja.md#それぞれの変更に必要な前提), only the change from `< 0` to `.negative?` needs `numeric-predicates`.

Both `--commit=all` and `--verify=all` compare the original files directly with the final versions. [Verifying 234 standard library corrections in one commit (Japanese)](doc/aliases-and-slices.ja.md#234-件を-1-コミットで検証) · [What Lean proves across multiple edits (Japanese)](doc/whole-iseq.ja.md)

A named assumption applies to every matching use across the selected files. Queneau holds a fix when it can [detect a conflicting literal (Japanese)](doc/entry-conditions.ja.md#定数と前提が矛盾する場合), such as a `false` default that reaches a use declared `non-false`. Queneau cannot check runtime types or [changes introduced by refinements](doc/safe-autocorrection.md#refinements-and-to_s).

This works with or without `--lean` and uses the same Lake build on first use. `--verify` uses only the assumptions supplied on its own command line. [Named assumptions and standard library results (Japanese)](doc/assumption-laws.ja.md) · [Aliases and slices (Japanese)](doc/aliases-and-slices.ja.md) · [Examples where assumptions fail (Japanese)](doc/stdlib-observations.ja.md) · [`to_s` results (Japanese)](doc/assumptions.ja.md#string-conversion)

## Architecture

```mermaid
flowchart TD
    CLI["CLI"] --> R["Runner<br/>Repeat passes by cop"]
    R --> S["Selector"]
    S --> I["Inspector<br/>RuboCop proposals"]
    S --> V["VerificationPool<br/>and Verifier<br/>Compare candidates"]
    R --> W["WorkingFiles<br/>Files and stdin"]
    R --> G["GitRun and Repository<br/>HEAD and commits"]
    W -->|Recheck each edit| V
    G -->|Recheck edits and the commit diff| V
    V --> A["Compare syntax trees"]
    V --> B["Read bytecode"]
    B --> E["Compare instructions"]
    B --> F["With flow, build and check a relation between instructions"]
    V -->|--lean| L["Lean reads, normalizes and compares MRI binaries"]
    V -->|--assume| L
    G --> T["CommitTarget<br/>Update local branch"]
    CLI -->|--verify| H["CommitHistory and Repository"]
    H --> V
```

Parallel runs reuse RuboCop processes to generate corrections and MRI Ractors to check them. The Ractor API is experimental in MRI 4.1. Queneau keeps the order of decisions and commits stable. In a [35-file comparison](doc/validation.md), `-j1` and `-j4` produced identical decisions and final files.

[Research findings and verification design](doc/design.md)

## Development

Queneau does not accept pull requests. [CONTRIBUTING.md](CONTRIBUTING.md) covers local setup, testing and releases in Japanese.

[Validation results (Japanese)](doc/validation.md) · [MIT License](LICENSE)
