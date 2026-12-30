import OrderedVisits
import experiments.Observation

namespace OrderedVisits.Tests
open Site

def terms := ["numeric-predicates","integer-order:sec"]

def expected (name : String) (reads : List Read) : Bool :=
  match name, reads with
  | "timeout", [r] =>
    (r.body,r.pc,r.target,r.slot) == (7,26,26,6) && decide (r.test = .positive)
  | "two", [x,y] =>
    x.body == y.body && x.slot == y.slot && x.pc < y.pc && x.target < y.target &&
    decide (x.test = .positive ∧ y.test = .negative)
  | "methods", [x,y] =>
    x.body != y.body && x.slot != y.slot && decide (x.test = .zero ∧ y.test = .positive)
  | "rescue", [x,y] => x.body != y.body && decide (x.test = .positive ∧ y.test = .negative)
  | _, _ => false

def check (name left right : String) : IO Unit := do
  let l ← Observation.input left
  let r ← Observation.input right
  let laws := if name == "extra" then terms ++ ["number:n"] else terms
  let pass ← IO.ofExcept (Site.Exec.verify 128 laws l r)
  let report ← IO.ofExcept (audit laws l r)
  let wanted := ["timeout","two","methods","rescue"].contains name
  unless pass.isSome == (wanted || name == "extra") do
    throw (IO.userError s!"unexpected production result at {name}")
  if wanted then
    let some reads := report | throw (IO.userError s!"missing obligations at {name}")
    unless expected name reads do
      let rows := reads.map (fun q => (q.body,q.pc,q.target,q.slot,q.test.op))
      throw (IO.userError s!"wrong reads at {name}: {rows}")
    for smaller in [terms.take 1,terms.drop 1,["numeric-predicates","integer-order:x"]] do
      unless (← IO.ofExcept (audit smaller l r)).isNone do
        throw (IO.userError s!"incomplete declarations passed at {name}")
  else unless report.isNone do
    throw (IO.userError s!"spurious coverage at {name}")

end OrderedVisits.Tests

def main (args : List String) : IO Unit := do
  let mut entries := args
  for name in ["timeout","two","methods","rescue","extra","wrong","capture","call","direct"] do
    let label :: left :: right :: rest := entries | throw (IO.userError s!"missing pair at {name}")
    unless label == name do throw (IO.userError s!"unexpected {label}")
    OrderedVisits.Tests.check name left right
    entries := rest
  unless entries.isEmpty do throw (IO.userError "unexpected pairs")
  IO.println "checked local order on visits"
