import FileNumberAudit
import ContractDetails
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF

/-! The selected numeric comparisons must have matching evidence in the
    JSON value returned to the worker. The proof follows the implementation
    of the nested loops in Site.Details.inspect, including extra rows for
    moves and polls. It does not assume the input is a truthful report. -/
namespace Site.Details
open Lean (Json toJson)
open Flow Exec Exec.Stack

private theorem withField (items : List (String × Json)) (i : Nat) (k : String) (v : Json)
    (other : compare "record" k ≠ .eq)
    (found : items.findSomeRev? (fun ⟨s, x⟩ => if compare s k = .eq then some x else none) = some v)
    (before : List (String × Json)) :
    ((Json.mkObj (before ++ items)).setObjVal! "record" (toJson i)).getObjVal? k = .ok v := by
  open Std.TreeMap.Raw in
    simp only [Json.mkObj,Json.setObjVal!,Json.getObjVal?,get?_eq_getElem?,
      getElem?_insert WF.ofList,other,ite_false]
    rw [ofList_eq_insertMany_empty,insertMany_append]
    have good : ((∅ : Std.TreeMap.Raw String Json).insertMany before).WF := WF.insertMany WF.empty
    rw [getElem?_insertMany_list good,found]
    rfl

-- Field lookup is on the actual JSON object with the record number added.
-- In particular, extra fields of a swap cannot shadow the final site data.
structure NumericFields (row : Json) (i : Nat) (t : Point) (u v : Nat) (rule : Rule)
    (name : String) (terms : List String) : Prop where
  record : row.getObjVal? "record" = .ok (toJson i)
  left : row.getObjVal? "before" = .ok (toJson [t.x,u])
  right : row.getObjVal? "after" = .ok (toJson [t.y,v])
  tag : row.getObjVal? "rule" = .ok (toJson rule.mode)
  operand : row.getObjVal? "subject" = .ok (toJson (some name))
  declarations : row.getObjVal? "requires" = .ok (toJson terms)

private theorem fileReport {args : List String} {a b : Image} {i first u v : Nat}
    {t : Point} {rule : Rule} {extra branch : Bool} {terms : List String} {name : String}
    (target : FileNumber.comparison rule)
    (named : (FileNumber.operand rule).bind (producer a.pool (atIndex a i)) = some name)
    (part : t.part = .law first rule u v)
    (allowed : authorized args a.pool (atIndex a i) rule)
    (src : FileNumber.declared args a.pool (atIndex a i) rule = some terms) :
    ∃ row, selectedObligation args a b i (atIndex a i) (atIndex b i) extra t branch = some row ∧
      NumericFields (row.setObjVal! "record" (toJson i)) i t u v rule name terms := by
  have ordinary : NumberAdmission.ordinary args a i t := by
    simp [NumberAdmission.ordinary,part,allowed]
  simp only [selectedObligation,Elision.fork,Bool.and_false,Bool.false_eq_true,ordinary,
    Bool.or_true,↓reduceIte,obligation,part,src,Option.getD_some,pure,bind,Option.bind]
  refine ⟨_,rfl,?_⟩
  constructor
  · open Std.TreeMap.Raw in
      simp only [Json.mkObj,Json.setObjVal!,Json.getObjVal?,get?_eq_getElem?,
        getElem?_insert_self WF.ofList]
      rfl
  · apply withField <;> first | rfl | decide
  · apply withField <;> first | rfl | decide
  · apply withField <;> first | rfl | decide
  · rw [← named]
    apply withField
    · decide
    · cases rule <;> first | rfl | contradiction
  · apply withField
    · decide
    · rfl

variable {m n : Nat} {args : List String} {left right : IBF.Input} {rows : Array Json}

-- Successful iterations keep previously emitted rows and append a requested
-- row on the iteration corresponding to its changed body and plan point.
private def Adds (j : Json) (here : Prop) (prior : Array Json) (step : ForInStep (Array Json)) : Prop :=
  ∃ next, step = .yield next ∧ (j ∈ prior ∨ here → j ∈ next)

private theorem retain {α : Type} {xs : List α} {acc final : Array Json}
    {step : α → Array Json → Option (ForInStep (Array Json))}
    (j : Json) (hit : α → Prop)
    (ok : forIn xs acc step = some final)
    (seen : j ∈ acc ∨ ∃ x ∈ xs, hit x)
    (one : ∀ x prior out, step x prior = some out → Adds j (hit x) prior out) :
    j ∈ final := by
  induction xs generalizing acc with
  | nil =>
    simp at ok seen
    exact ok ▸ seen
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    cases h : step x acc with
    | none => simp [h] at ok
    | some s =>
      obtain ⟨next,rfl,add⟩ := one x acc s h
      simp [h] at ok
      refine ih ok ?_
      rcases seen with old | ⟨y,hy,yes⟩
      · exact .inl (add (.inl old))
      rcases List.mem_cons.mp hy with rfl | rest
      · exact .inl (add (.inr yes))
      · exact .inr ⟨y,rest,yes⟩

private theorem collect {α : Type} {xs : List α} {final : Array Json}
    {step : α → Array Json → Option (ForInStep (Array Json))}
    (j : Json) (target : α)
    (ok : (do
      let answer ← forIn xs (#[] : Array Json) step
      guard (!answer.isEmpty)
      return answer) = some final)
    (found : target ∈ xs)
    (one : ∀ x prior out, step x prior = some out → Adds j (x = target) prior out) :
    j ∈ final := by
  simp [Option.bind_eq_some_iff,guard] at ok
  exact retain j (· = target) ok.1 (.inr ⟨target,found,rfl⟩) one

-- A law in a changed body cannot disappear between the individual
-- obligation and the end of the two loops that assemble the report.
theorem site_member (ok : inspect m args left right = some (n,rows)) :
    ∃ a b c, readPair args left right = .ok (some (a,b)) ∧
      selection m args a b = some c ∧
      ∀ {i : Nat} {x y : Body} {t : Point} {first u v : Nat} {rule : Rule} {row : Json},
        ((x,y),i) ∈ (a.bodies.zip b.bodies).toList.zipIdx → x ≠ y →
        t ∈ c.maps i → t.part = .law first rule u v →
        selectedObligation args a b i x y c.supplement t c.branch = some row →
        row.setObjVal! "record" (toJson i) ∈ rows := by
  unfold inspect at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i a b _ good
  have read := congrArg Prod.fst good
  rw [Batch.inputs_eq] at read
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨picked,sel,produced,_⟩ := ok
  refine ⟨a,b,picked,read,sel,?_⟩
  intro i x y t first u v rule row pos diff point ruleOf required
  let item := row.setObjVal! "record" (toJson i)
  refine collect item ((x,y),i) produced pos ?_
  rintro ⟨⟨l,r⟩,k⟩ prior out step
  dsimp only at step
  split at step
  · rename_i same
    refine ⟨_,(Option.some.inj step).symm,?_⟩
    rintro (seen | matched)
    · exact seen
    · cases matched
      contradiction
  simp only [pure_bind] at step
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at step
  obtain ⟨_,_,inner,body,_,_,_,_,last,polls,finish⟩ := step
  -- Movement rows come first. Law rows follow in plan order.
  have emit : item ∈ prior ∨ ((l,r),k) = ((x,y),i) → item ∈ inner := by
    intro known
    refine retain item (fun q => q = t ∧ ((l,r),k) = ((x,y),i)) body ?_ ?_
    · rcases known with already | eq
      · exact .inl (Array.mem_append.mpr (.inl already))
      · cases eq
        exact .inr ⟨t,point,rfl,rfl⟩
    intro q acc result produced
    by_cases yes : q = t ∧ ((l,r),k) = ((x,y),i)
    · rcases yes with ⟨rfl,eq⟩
      cases eq
      cases q with
      | mk x' y' tag =>
        dsimp at ruleOf
        subst tag
        simp only [required,Option.bind_some,Option.pure_def,Option.some.injEq] at produced
        refine ⟨_,produced.symm,?_⟩
        exact fun _ => Array.mem_push_self
    · split at produced
      · exact ⟨_,(Option.some.inj produced).symm,fun h => h.resolve_right yes⟩
      · exact ⟨_,(Option.some.inj produced).symm,fun h => h.resolve_right yes⟩
      · split at produced
        · simp [Option.bind_eq_some_iff] at produced
          obtain ⟨tail,_,rfl⟩ := produced
          exact ⟨_,rfl,fun h => Array.mem_push_of_mem _ (h.resolve_right yes)⟩
        · exact ⟨_,(Option.some.inj produced).symm,fun h => h.resolve_right yes⟩
      · simp [Option.bind_eq_some_iff] at produced
        obtain ⟨extra,_,rfl⟩ := produced
        exact ⟨_,rfl,fun h => Array.mem_push_of_mem _ (h.resolve_right yes)⟩
  -- Later rows for omitted polls and capture changes preserve the entry.
  have carry : item ∈ inner → item ∈ last := by
    intro member
    refine retain item (fun _ => False) polls (.inl member) ?_
    intro unused acc result ok
    exact ⟨_,(Option.some.inj ok).symm,fun h => Array.mem_push_of_mem _ (h.resolve_right id)⟩
  split at finish <;> simp [Option.bind_eq_some_iff] at finish
  · obtain ⟨_,_,rfl⟩ := finish
    exact ⟨_,rfl,fun h => Array.mem_push_of_mem _ (carry (emit h))⟩
  · obtain ⟨_,rfl⟩ := finish
    exact ⟨_,rfl,fun h => carry (emit h)⟩

private theorem inspected
    (generic : [16,32,8192,16384,536870912].contains m = false)
    (live : ContractDetails.report m args left right ≠ unavailable) :
    ∃ n rows, inspect m args left right = some (n,rows) ∧
      (ContractDetails.report m args left right).getObjVal? "sites" = .ok (.arr rows) := by
  have direct : ContractDetails.report m args left right = report m args left right := by
    simp only [ContractDetails.report,generic,Bool.not_false,if_true]
    rfl
  rw [direct] at live ⊢
  cases eq : inspect m args left right with
  | none => simp [report,eq] at live
  | some pair =>
    obtain ⟨n,rows⟩ := pair
    refine ⟨n,rows,rfl,?_⟩
    simp only [report,eq,Id.run] at live ⊢
    split
    · rfl
    · rename_i large
      rw [if_neg large] at live
      exact (live rfl).elim

-- For each changed record in a successful report, follow a numeric
-- comparison all the way to the fields sent by the Lean worker.
-- Without a global grant this applies to every numeric comparison. In a
-- mixed policy, include sites which select a file grant, even when a
-- reversed local could alternatively have used an order witness.
theorem scoped_report
    (generic : [16,32,8192,16384,536870912].contains m = false)
    (live : ContractDetails.report m args left right ≠ unavailable) :
    ∃ a b c rows, readPair args left right = .ok (some (a,b)) ∧
      selection m args a b = some c ∧
      (ContractDetails.report m args left right).getObjVal? "sites" = .ok (.arr rows) ∧
      ∀ {i first u v : Nat} {t : Point} {rule : Rule},
        i < a.bodies.size → i < b.bodies.size → atIndex a i ≠ atIndex b i →
        t ∈ c.maps i → t.part = .law first rule u v → FileNumber.comparison rule →
        ("numeric-predicates" ∉ args ∨ (NumberAdmission.ordinary args a i t ∧
          FileNumber.independent args a.pool (atIndex a i) rule = false)) →
        ∃ l file name row,
          let keep := FileNumber.terms rule file name
          FileNumber.Witness args a.pool (atIndex a i) (atIndex b i) rule l file name ∧
          keep ⊆ args ∧ authorized keep a.pool (atIndex a i) rule ∧
          (∀ other : List String, "numeric-predicates" ∉ other →
            (authorized other a.pool (atIndex a i) rule ↔ keep ⊆ other)) ∧
          row ∈ rows ∧ NumericFields row i t u v rule name keep := by
  obtain ⟨_,rows,pass,answer⟩ := inspected generic live
  obtain ⟨a,b,c,read,sel,collectSite⟩ := site_member pass
  refine ⟨a,b,c,rows,read,sel,answer,?_⟩
  intro i first u v t rule ha hb diff pos step target useFile
  have plan := scoped_selection sel
  have only : FileNumber.independent args a.pool (atIndex a i) rule = false := by
    rcases useFile with absent | valid
    · exact FileNumber.needs_file absent target
    · exact valid.2
  have explicit : ∃ l file name,
      FileNumber.Witness args a.pool (atIndex a i) (atIndex b i) rule l file name := by
    rcases plan.2 pos step only with witness | ⟨no,_,_,valid⟩
    · exact witness
    rcases useFile with absent | ordinary
    · exact (absent valid.1).elim
    · simp [ordinary.1] at no
  obtain ⟨l,f,n,w⟩ := explicit
  obtain ⟨term,_,sub,_,_,_,_,ok⟩ := w.standalone only
  have key : (FileNumber.operand rule).bind (producer a.pool (atIndex a i)) = some n := by
    simp [w.source,w.old]
  obtain ⟨row,found,fields⟩ := fileReport (b := b) (extra := c.supplement)
    (branch := c.branch) target key step w.permission term
  have pair : ((atIndex a i,atIndex b i),i) ∈ (a.bodies.zip b.bodies).toList.zipIdx := by
    simp [List.mk_mem_zipIdx_iff_getElem?,List.getElem?_zip_eq_some,atIndex,ha,hb]
  exact ⟨l,f,n,_,w,sub,ok,fun _ absent => w.exact_without_global absent,
    collectSite pair diff pos step found,fields⟩

end Site.Details

#print axioms Site.Details.site_member
#print axioms Site.Details.scoped_report
