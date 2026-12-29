# Why a correction passed or was held

[Queneau](../README.md#see-why-a-correction-passed-or-was-held) · [日本語](explain.ja.md)

```sh
queneau --preview --explain > decisions.jsonl
jq 'select(.event == "decision") | {cop, path, status, explanation}' decisions.jsonl
```

`--preview` keeps files unchanged. `--explain` by itself adds details to the log and leaves the usual file-writing behavior in place. With `--stdin` or `--diff`, Queneau writes the log to stderr so stdout contains just the resulting code or patch.

## Find the comparison that matters

A `decision` covers one cop on one file. Its `explanation` array follows each accepted version in order. The `before` and `after` fields are SHA-256 digests of the source bytes. Each accepted `after` becomes the next `before`.

If the status is `partial`, the final `held` step compares the remaining corrections as a group against the last accepted version. The log skips individual alternatives that Queneau tried while choosing the edit. The `attempts` count can therefore exceed the number of steps.

| `proof.kind` | What it tells you |
| --- | --- |
| `input` | An input check stopped the comparison. Look at `reason` for comment changes, local variable names or unsupported input. |
| `comparison` | For a match, `engine`, `parser` and `source` identify the successful comparison. |
| `internal` | Lean verified the control flow or derived a fact from the instructions. When present, `paths` shows the branches that establish the fact. |
| `scoped` | Both versions satisfied a condition using an explicit `--trust` grant for a particular call. |
| `conditional` | The comparison relied on `--assume`. The declarations in `assume` passed a second check. |
| `unresolved` | Lean held the edit. Look for `conditions`, a `hypothesis` or a `difference` in the normalized instructions. |
| `unavailable` | An extra diagnostic failed. The original verdict remains in `status`, `matched_by` or `reason`. |

`matched_by` names the selected check. For example, `--lean --sources=flow` can return `prism_flow` with `proof.source` set to `iseq`. The flow check first found equal instruction sequences. Supplying an assumption does not imply that the proof relied on it.

## Reading a signature and granting trust

Consider a directory with just `session.rb` and `sig/session.rbs`. RuboCop proposes removing `&` from the call to `respond_to?` on line 13.

```ruby
class User
  def name = "Ada"
end

class Session
  def initialize(user)
    @user = user
  end

  def current_user = @user
  def run = 42
  def label
    run if current_user&.respond_to?(:name)
  end
end

Session.new(User.new).label
```

```rbs
class Session
  def current_user: () -> User
end
```

```sh
queneau --preview --explain --lean --types=rbs --only Lint/RedundantSafeNavigation session.rb
queneau --preview --explain --lean --trust=rbs:Session#current_user:non-nil --only Lint/RedundantSafeNavigation session.rb
```

The first command holds the edit. The required property is `non-nil`. The two responses appear under `considered.rbs` with the reason `no applicable grant`.

The second command permits an assumption about this call. At runtime it must resolve to the identified method, and a normal return must agree with the signature and exclude `nil`. Here is part of `proof.conditions[0]` from that run.

```json
{
  "source": "signature",
  "version": "4.2.0",
  "owner": "Session",
  "caller": "label",
  "required": "non-nil",
  "site": { "record": 7, "pc": 1, "method": "current_user", "route": [0, 1] },
  "grant": { "origin": "rbs", "owner": "Session", "method": "current_user", "property": "non-nil" }
}
```

`record` identifies the instruction sequence in MRI’s binary. `pc` is the word offset within it. Both start at zero. The spans in `before` and `after` use one-based lines and zero-based byte columns. `definition` and `file` identify the method that the adapter found. Spinel and TypeProf produce `source: "inference"`.

The supported calls use `self` in an ordinary instance method of a uniquely defined top-level class. An unqualified method name covers only calls with no arguments. For a call such as `lookup(id)` the grant names `Session#lookup/1`. The `site.forwarded` field records the caller’s required inputs, their local slots in source order, and the candidate method’s parameters. The checker follows the reads in both versions. The keyword call `lookup(id: id)` needs `Session#lookup/0/kw/id`. The `0` counts positional arguments only. The `site.keywords` list follows the order of the call. Whether the return contract holds for the actual inputs remains an assumption. Other files can affect the result, even outside the paths selected for correction. A top-level method in another file, for example, can cause `non-member definition`. The check then stops before asking the provider. [Supported versions and limits (Japanese)](type-evidence.ja.md#どこで保留するか)

For `lookup(id) { :missing }`, the grant names `Session#lookup/1/block`. For `lookup(id: id) { :missing }`, it names `Session#lookup/0/block/kw/id`. The `site.block` field identifies the child instruction sequence. The `blockBefore` and `blockAfter` fields under `site.forwarded` identify the two block nodes. This grant covers the method’s normal return, regardless of how many times the method yields. [How the checker handles blocks (Japanese)](argument-evidence.ja.md#10c-ブロック)

## Combining evidence in one file

With `--sources=iseq,flow,guards`, Lean can prove some method changes from their instructions and ask for type evidence only where it still needs a condition. In [a file with four `&.` removals](../test/lean_mixed_check.rb), `proof.internal` is `[12, 14]`. The two entries in `proof.conditions` use RBS for record 9 and TypeProf for record 11. Records 12 and 14 require no external grant.

The `proof.internal` list appears only for a mix of local proofs and outstanding conditions. It can also appear in a held decision. If one condition is missing, the combined proposal fails. During correction, Queneau then tries individual edits. Without either grant in the example, it fixes records 12 and 14. The first `decision` has `status: "partial"` and `pending: 2`. When checking a history that already contains all four edits, `--verify=all` compares the endpoints directly and fails without the grants.

## When a return type is insufficient

```ruby
def label = current_user && current_user.name
```

```sh
queneau --lean --preview --explain --only Style/SafeNavigation repeat.rb
```

Changing the expression to `current_user&.name` removes the second call to `current_user` when the first result is truthy. Queneau holds this edit. In this case, `proof.hypothesis.sites[0]` describes a set of conditions under which the complete comparison passed.

- `requires` lists `non-false:current_user` and `unobserved-repeat:current_user`.
- `omission` lists `completes`, `reference`, `state` and `polls`. The second call must return normally, return the same value or object, leave the observed state unchanged and add no observable interrupt checks.

A hypothesis never authorizes a correction. This diagnostic currently covers repeated, argument-free calls to `self` involving a single method name. `unsupported` means the checker could not produce such a justification. `restricted` means the selected comparison settings excluded that check. A `difference` shows what changed in the normalized images. It cannot establish that runtime behavior differs.

## Which assumptions did the proof use?

```ruby
p x.has_key?(:id)
```

```sh
queneau --preview --explain --lean --assume=hash-key-alias,boolean-negation --only Style/PreferredHashMethods method.rb
```

Only `hash-key-alias` remains in `proof.assume`. An origin of `builtin` in `contracts` describes standard built-in behavior. An origin of `user` describes a user-supplied premise such as a return property. Both require explicit declarations. A site identifies half-open instruction ranges on both sides. A block obligation with `scope: "each-entry"` applies every time the block runs.

For `block-number`, `proof.sites[].block_number` identifies the file, enclosing method, receiver, call and formal parameter. `call_pc` and `read_pc` give the offsets before and after the edit. `argument` is zero-based in JSON and one-based on the command line. `assumes` lists what the user supplies. The value must be numeric on every invocation and external code must leave that slot alone.

When the checker traces a local back to its assignments, `proof.sites[].assigned_number` gives the `slot` and `read_pc`. Each entry in `stores` lists the offsets of the producer (`producer_pc`) and assignment (`write_pc`) before and after the edit. In `assumes`, `numeric-result` means the call returns a number if it succeeds. `private-slot` means external code leaves the slot unchanged. An immediate read (`immediate: true`) needs no slot privacy in the model. The `numeric-predicates` assumption still covers the comparison.

Queneau reruns the chosen comparison with fewer declarations to find one sufficient set. Other sets may work. When it checks both sets of line numbers for `__LINE__`, it verifies both projections with the same assumptions. A held `projection` identifies the failing set in `lines`. A status of `different-rules` means the two projections matched by different rules.

## Checking a history

```sh
queneau --lean --verify=cop --explain main..HEAD
queneau --lean --verify=all --explain main..HEAD
```

`cop` compares each commit with its parent. `all` checks the two endpoints directly. These commands use the comparison options given at verification time, including any `--sources`, `--assume` or `--trust` settings. They read the code and signatures from the corresponding Git trees. Old logs, commit messages and changes in the working directory cannot authorize a correction.

- `step.explanation` records the files checked together. `complete.explanation` for `--commit=all` records the direct check of the combined result. `verified.explanation` records the fresh check of a stored change. Each maps paths to arrays of comparisons.
- A type proof’s `contexts` identifies both analysis inputs and settings. When several files change together, the accepted batch can have a different context from the proposal for one file. Queneau checks the full batch again.
- A comparison failure produces a `verification_failed` event on stderr and exit status `2`. Errors that prevent the comparison, such as an invalid Git range, can occur before an explanation exists.

Detailed reports can take extra time. Lean runs diagnostic queries in a separate process after the verdict. If a path exceeds the reporting limit, Queneau can omit the details while keeping the verdict.

Examples were checked with MRI 4.1.0preview2, Prism 2.1.0 and RuboCop 1.93.0.
