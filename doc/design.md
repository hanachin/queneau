# Which corrections can Queneau accept?

[日本語](design.ja.md) · [Queneau](../README.md) · [Measurements in Japanese](validation.md) · [Semantics of Ruby expressions (Japanese)](semantics.ja.md)

**What do we have to believe to accept this edit?** We distinguish what follows from the VM model alone from what also depends on conventions Ruby programmers rely on.

This design draws on experiments through December 26, 2026, with MRI 4.1.0preview2 (`30054fe83a`), Prism 2.1.0 and RuboCop 1.93.0. Queneau currently defaults to Prism with `ast,iseq`. The `flow` check is experimental and opt-in. The optional `--lean` mode requires a separate Lean check for each accepted edit. A development experiment checks changes in library calls under explicit runtime assumptions.

## Which Ruby conventions does an edit rely on?

Changing `x.to_s&.strip` to `x.to_s.strip` keeps one call to `to_s` in the same place. Of the familiar promise that `to_s` returns a string, we need only one part here. A normal return must exclude `nil`. Both versions still allow the call to raise or have side effects.

Changing `'hello'.to_s` to `'hello'` removes the call. [A refinement that returns a string](safe-autocorrection.md#refinements-and-to_s) changes the output. To justify the edit in arbitrary surrounding code, we also need to preserve object identity and rule out losing side effects or exceptions.

The design treats **what to observe** and **which programs to consider** as separate choices. The first covers observations such as line numbers selected with `--compare`. The second covers Ruby conventions, class specifications and application contracts. We look for a sufficient condition on the actual edit, then check which declared assumptions imply it.

[`--assume=string-conversion` (measurements in Japanese)](assumptions.ja.md#string-conversion) admitted 31 additional pairs corrected by `-a` and two more corrected only by `-A` when we replayed inputs from RuboCop’s specs. [Four more kinds of assumptions (Japanese)](assumption-laws.ja.md) cover exception construction, return values, numeric tests and string concatenation. For example, `non-false:lstat!` applies to every matching call across the selected files, including calls outside `FileUtils`.

## What the experiments show

| Question | Observation | Design consequence |
| --- | --- | --- |
| Can we accept everything from `-a`? | [59 examples](safe-autocorrection.md) changed values, exceptions, instrumentation or other observable results. Queneau accepted 11. | Check Safe and Unsafe edits alike. Record differences among accepted edits too. |
| How much of `-A` remains available after `-a`? | In [32 eligible standard library files](validation.md), 118 of 347 offenses passed. `Style/AndOr` and `Lint/AssignmentInCondition` accounted for 110. | Two frequent cops dominate the total. Including three unsupported files gives 118 of 481. |
| What does control flow add? | [Starting with the original library](control-flow.md#標準ライブラリの収束と再検証), the final pass held 860 offenses, down from 924. All 64 were Safe. After `-a` the uptake stayed at 118. | Running `-a` first hides this gain and any changes in behavior introduced by `-a`. |
| Do the checks work for extensions? | [Replaying each cop with a fixed configuration](extensions.md) gave 79/401 for RSpec and 0/652 for Rails with `-a`. Among inputs changed only by `-A`, 0/74 and 0/929 passed. | The RSpec matches were formatting changes. Adding `flow` had no effect. Dispatch and side effects need separate checks. |

The library counts offenses. The replay counts distinct combinations of a cop and its input that the cop changed. The next experiment counts pairs of source revisions from upstream specs. These denominators answer different questions. We selected counterexamples to expose particular differences, so they cannot estimate the frequency of regressions in an application.

## Which checks change a decision?

We ran [the same verifier](../tool/cop_audit/README.md#同じ修正案で比較条件を変える) separately on 12,657 upstream pairs and 42 examples with observed differences. Each cell counts matches. A smaller number in the last column means fewer observed differences were accepted. The example with `__END__` was outside the input domain in every run.

| Checks | Safe (8,961) | Unsafe (3,696) | Total | Accepted among 42 observed differences |
| --- | ---: | ---: | ---: | ---: |
| Default | 4,325 | 171 | 4,496 | 11 |
| `ast` only | 2,610 | 49 | 2,659 | 1 |
| `iseq` only | 4,325 | 171 | 4,496 | 11 |
| Add `flow` | 4,390 | 173 | 4,563 | 11 |
| Compare local names | 4,218 | 171 | 4,389 | 6 |
| Compare `__LINE__` values | 4,325 | 171 | 4,496 | 10 |
| Compare names and `__LINE__`, add `flow` | 4,283 | 173 | 4,456 | 5 |
| Every `--compare` check | 2,861 | 86 | 2,947 | 1 |
| `--ignore=vcall` | 4,347 | 171 | 4,518 | 13 |

- Adding `flow` gained 67 matches and admitted no further observed differences. Ignoring `VCALL` gained 22 matches and also admitted two examples where `NoMethodError` became `NameError`.
- Comparing names and `__LINE__` with `flow` added **gained 67 and lost 107** compared with the default. The five remaining cases involved parsing the program's own source, tracing, coverage, exception display and RDoc. With every `--compare` check enabled, Queneau uses only ISeq. The [`Style/HashSyntax` example](safe-autocorrection.md#stylehashsyntax) still passed even though the program reads its own AST. The one match with `ast` alone moved `__LINE__`.
- All ten policies gave 82/563 for the upstream RSpec pairs and 0/1,751 for Rails. Those pairs retain the individual spec configurations. Among [16 separate examples](../test/fixtures/autocorrection/extensions.jsonl), only the RSpec blank line insertion passed under any of the policies.

### Comparing names and line numbers with flow on the standard library

We applied these options to separate copies of the original library and the version after `-a` using [the measurement configuration](validation.md#入力と手順).

```sh
queneau -j2 --sources=ast,iseq,flow --compare=local-variable-names,line-numbers
```

| Input | Passes | Held on final pass | Of which Unsafe | Initial vs final revisions of changed files |
| --- | ---: | ---: | ---: | --- |
| Original | 6 | 1,003 | 230 | 6 AST, 22 ISeq, 4 flow |
| After `-a` | 3 | 230 | 230 | 1 AST, 14 ISeq |

After `-a`, **117 of 347** offenses passed. The single difference from the default was a comment move in `fileutils.rb` that changed later `__LINE__` values passed to `module_eval`. Starting from the original left 143 more offenses than the 860 held with just `flow` added. Earlier edits can change subsequent proposals, so the difference between final passes cannot identify individual decisions.

We ran [the same subset of MRI tests](control-flow.md#標準ライブラリの収束と再検証) on the version obtained from the original library. With `no_proxy` and `NO_PROXY` set to `127.0.0.1,localhost` so the tests could use their local proxy, we saw 1,516 tests, 15,847 assertions, zero failures or errors and two skips.

In this measurement the optional name check follows [enclosing scopes and their local tables](../lib/queneau/syntax_tree.rb) in AST child order. The earlier breadth-first traversal could reorder two unrelated scopes after adding parentheses. [Regression tests](../test/local_variable_names_test.rb) cover both the unnecessary rejection seen in `optparse.rb` and a missed rename in declarations the compiler eliminated.

## Proposed decision process

**A match under a policy, an observed result from a run and a proof about a model are three distinct claims.** The unit of comparison is the complete source file before and after an edit at the same path. RuboCop supplies proposals and classifications for reporting.

```mermaid
flowchart TD
    R["RuboCop and extensions propose edits"] --> P["Parse both versions independently"]
    P --> G{"Input supported and required checks pass?"}
    G -->|No| H["Skip or hold"]
    G -->|Yes| E["Try selected sources and parsers in order"]
    E -->|Match| A["Record revisions and matching evidence"]
    E -->|No match| S{"Can Lean prove the edit under --assume?"}
    S -->|Disabled or unproved| H
    S -->|Yes| A
    A -->|Next edit| R
    A --> B["Recheck at each output boundary"]
    E -.->|Held for ISeq| D["Development only · find a sufficient condition on a retained call"]
    D -.-> T["Check which conventions imply the condition"]
    W["Declared assumptions"] -.-> T
    T -.-> C["Record the conditional result"]
```

1. **Apply required checks first.** Check input support, comments and the requested observations such as names and line numbers. A later match cannot override a failed requirement. Restrict eligible sources in advance when an observation such as `node-ids` or `trace-events` needs a specific representation.
2. **Keep the evidence for each match.** Preserve [the verifier's](../lib/queneau/verifier.rb) ordered search and stop at the first match. Distinguish matches, differences and unsupported comparisons. For example, encountering an unsupported exception table in `flow` is different from finding a different call target at corresponding positions. Hold edits without a match. Internal consistency failures stop the run.
3. **Check combinations at each boundary.** Start from the last accepted revision and consider both batches and individual corrections. In [the `pp.rb` example](control-flow.md#標準ライブラリ), moving just one branch's final call changed the number of calls. Moving both preserved the count. Check the surrounding program even when testing a batch.
4. **Make decisions reproducible.** Identify the path, input and output revisions, MRI build, policy and matching evidence. Today `decision.matched_by` records the last accepted step. The proposal separates each step's evidence from that for a combined diff. Keep exhaustive comparisons in the audit tool so regular runs can stop early.

### When matches compose

Start with `p __LINE__`, insert a blank line before it, then replace the expression on line two with `p 2`. Even with `--sources=iseq` alone or `--sources=flow` alone, [both steps pass and the endpoints fail](../test/commit_boundary_test.rb). The first comparison aligns line numbers on both sides. The second compares actual integer values. The normalization can depend on the pair of inputs even when using one source.

For files and standard input the claim covers each step. `--commit=cop` additionally checks the parent and child of each commit. `--commit=all` checks the starting and final versions directly. `--verify` recomputes its decision from Git contents for the selected range and options, independently of commit messages.

Proofs compose when every step preserves the same observations and the output of each step satisfies the next step's preconditions. For instance, reassignment can invalidate a claim that two references still denote the same object. A chain of successful comparisons alone does not establish these premises.

Each invocation chooses its assumptions explicitly. `--verify` rechecks the Git contents under the supplied options. The `Assumptions` commit trailer is informational. The checker cannot establish whether the runtime or intervening definitions satisfy those assumptions. Supporting scoped project contracts would require tracking versions and call sites and rechecking their scope after changes.

## Scope of the Lean 4 checker

In `--lean` mode, Lean constructs the graphs and [finds and checks the relation](../tool/flow_check/Images.lean) itself. The independent Ruby implementation still serves as a reference for regression tests. We proved stage 1 and a conditional result for stage 2. For any common deterministic interpreter that only sees a label and its state, the recorded effects and results agree for every step budget from the same initial state. Relations compose when the intermediate graph is identical.

| Stage | Property to establish | Remaining assumptions |
| --- | --- | --- |
| 1. Check the relation | Success implies related entry points, equal labels and arities, and closure under all ordered successor pairs. The labels agree along every finite path with the same branch choices. | The supplied graphs and the interpretation of labels and edges |
| 2. Model execution | Executing equal labels from related states preserves the state relation and corresponding returns, exceptions and external effects. Account for divergence in loops. | Semantics of each instruction, calls and exceptions |
| 3. Connect the model to MRI | Account for every ISeq, frame, literal, call record and control edge. | Fidelity of IBF decoding and normalization to MRI, the compiler and the runtime environment |

The [Lean IBF reader](../tool/flow_check/IBF.lean) takes the exact byte strings produced by `RubyVM::InstructionSequence#to_binary` and their `source_hash` values. It reads both tables of contents, decodes instructions, arguments and literals, and normalizes positions and object references. No normalized records or graph edges cross the process boundary. Ruby handles the source-level checks for comments, optional warnings, local names and `__LINE__`.

For the default `--lean` policy, the [binary_runs theorem](../tool/flow_check/Images.lean) starts from a positive decision on those inputs. Both parses must succeed, the literal tables must agree, and the sequences must have the same number of records. Each pair has equal frame data and either identical normalized bodies or equal bounded traces under the common interpreter. [The indexed implementation](../tool/flow_check/Indexed.lean) is proved equal to the list specification. When no body needs graph equivalence, `exact_sound` requires identical normalized images.

The optional [`guards` comparison](guard-flow.ja.md) uses a [separate theorem](../tool/flow_check/GuardIBF.lean). It proves equality of observable traces when redundant tests can be skipped. It retains calls and interrupt checks, allows a one-slot difference in the maximum stack depth, and assumes that successful VM allocations for the listed literals produce truthy values. It cannot account for a line tracer writing a local variable between reads.

The [Lean reader and writer](../tool/flow_check/Roundtrip.lean) check each input before comparison. Re-encoding must reproduce the original bytes. Every accepted encoding decodes to the same record and every accepted decoding encodes to the same bytes. This is a checked partial inverse. A valid MRI file outside the supported format can still be rejected. The [integer codecs](../tool/flow_check/Compact.lean) have unconditional round-trip proofs for all values that fit their respective widths.

Normalization removes the source hash, source coordinates, physical object numbering and the ordering of captured variables. It can also remove node IDs and the line-event bit. The two orderings must be permutations. `normalize_iff` specifies exactly which fields may differ. For any exact match, `exact_preserves` shows that the retained fields from one side and the omitted fields from the other reproduce the other side’s bytes in either direction. For graph matches each side has its own reconstruction guarantee.

We compared the Lean decoder with [snapshots of live MRI structures](../tool/flow_check/mri/probe.inc) taken before serialization. All 92,751 bodies, 1,846,730 instructions and 363,837 object entries from 2,466 files matched. This is a differential test on MRI 4.1.0preview2. The correspondence to MRI’s C implementation for all programs and the adequacy of the observation model remain assumptions. [Procedure and scope (Japanese)](lean-flow.md#mri-内部の-iseq-との照合)

[The linear decoder](../tool/flow_check/Linear.lean) reconstructs both input streams, including every keyword argument and unreachable instruction. `binary_programs` links an accepted comparison to direct execution of these streams. For each changed body, the graph and the direct interpreter agree at every instruction boundary. Branch targets use signed offsets relative to the next instruction.

[The executable model](../tool/flow_check/Machine.lean) implements stack operations, local slots, truthiness, safe navigation, jumps and interrupt checks. `binary_machine` proves equal traces for every common initial state and step limit. Dynamic dispatch and other unmodelled effects must use the same implementation on both sides. The interpreter cannot inspect physical PCs or source locations.

We compared 40,771 graphs with MRI’s internal instructions and 474,302 ordered edges. We also ran [160 synthetic methods](../tool/flow_check/mri/fixtures.rb) with 49 pairs of arguments each. All 7,840 results, 44,144 instruction positions and stack snapshots, and 12,552 interrupt checks matched. Only the test harness runs those fixtures. Queneau never executes the files it compares.

On 12,657 pairs from the upstream specs, exact bytecode equality with local names and `__LINE__` preserved accepted 4,389 pairs. `--lean` accepted 4,456, including 173 marked Unsafe. On 35 standard library files after `rubocop -a` it removed 117 of 347 remaining Unsafe offenses across 32 supported files. All 117 passed the exact comparison. Four files needed graph comparison when correcting the same library directly without `-a`. These samples measure acceptance under the stated policy.

For the separate graph-only experiment, the kernel rechecked all 67 additional matches from the upstream specs. The checker rejected all 835 one-pair deletions and all 51 weak-only witnesses. That experiment took graphs and changed indices from Ruby. The CLI preserves local names to catch cases where a parameter rename changes `local_variables`. Code observing source locations can still distinguish accepted inputs. [Results, trust assumptions and replay instructions (Japanese)](lean-flow.md)

## Extending checks to changes in calls

1. **How often and in what order do expressions run?** `Rails/Presence` reduced two `items.shift` calls to one. `Style/ConditionalAssignment` moved evaluation of the assignment target ahead of the condition. A comparison of return values alone can miss these effects.
2. **Which object does each reference denote at that moment?** With `RSpec/ExpectChange`, mutating an array in place passed, while replacing the array failed. A variable can keep its name while referring to a new object.
3. **What implementation and arguments does the call use?** In [the Rails `exist?` examples](extensions.md#three-calls-corrected-to-the-same-exist-expression), `Dir` and `File` gave different answers. Defining `to_path` on one `Pathname` instance also affected the result. Even the 202 pairs with equal `UnboundMethod` values in a test environment leave open redefinitions, refinements and `__callee__`.

The [call-site audit (Japanese)](effects.ja.md) distinguishes removing an unreachable call from dropping an operation that actually runs. The `guards` check can prove the first case for repeated tests of the same local. For three rewrites like `self[length - 1]` to `self[-1]`, the proof requires assumptions about the receiver, operations, exceptions and external state. The [string experiment (Japanese)](string-effects.ja.md) also found 31 pairs that agree if `to_s` resolves to the built-in implementation for an exact String. These 31 pairs pass with `--assume=string-conversion`.

**Evaluate a new comparison** by the matches gained and lost, any newly admitted counterexamples, the result after convergence across all cops and the elapsed time. Identify which observation changed for each new counterexample. A comparison intended to preserve existing requirements must account for those cases before wider adoption.
