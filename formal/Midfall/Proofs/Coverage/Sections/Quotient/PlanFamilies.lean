import Midfall.Proofs.Coverage.Sections.Quotient.PlanPerm
import Midfall.Proofs.Domain

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.PlanFamilies: planned lookups and trash arguments

## Purpose
The triples of the lookup body and of the trash block ask for the addresses of their records and for
well-formed lines (`LookupsWf`, `TrashWf`). This file proves both for the records that the planner
makes. Layer: coverage (SPEC §3).

## Main definitions
None.

## Main statements
* `lookupsWf_plan`: **the planned lookups satisfy `LookupsWf`.**
* `emit_live`, `compress_live`: the name that the emitter returns is bound by its lines.
* `trashWf_plan`: **every planned trash argument satisfies `TrashWf`.**

## Proof strategy
Every polynomial was read by `lowerN`, so its queries have their columns' words (`all_plan`). The
lines of a trash argument are two calls of the emitter one after the other, `compress_wf` then
`emit_wf`, in a scope that has the trash challenge.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
That the planner succeeds: `Midfall/Proofs/Coverage/Sections/QuotientPlan.lean`.

## References
`Midfall/Gen/Plan/Quotient/Plans.lean` (`lookupPlan`, `trashTerm`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2 Midfall.Reference
open Midfall.Spec Midfall.Assumptions
open Midfall.Proofs.Quotient (mapM_ok forall₂_mem InMap EvalName)

section
variable {I : GenInput} {s : QuotientSizes} {p : Plan} {cfg : QCfg} {prog : List QInstr}

/-- Every polynomial of a list that the planner read has its columns' words. -/
theorem lowerAll_plan {cs : ConstraintSystem (Fr r)} {es : Array (Expression (Fr r))}
    {xs : List NExpr} (h : lowerAll cs p.qWords es = .ok xs) : ∀ x ∈ xs,
      x.All fun k i rot w => EvalName cs p.qWords.toQLayout (colVar k i rot) w := by
  intro x hx
  obtain ⟨e, -, he⟩ := forall₂_mem (mapM_ok h) x hx
  exact all_plan r_frMod (mapError_ok he)

/-! ### The lookups -/

/-- **The planned lookups are well formed.** Hypotheses: `hpos`: the proof has a commitment. `hl`:
    the planner made the records `ls`. `hm`, `hroom`: the planner's test of the memory map. -/
theorem lookupsWf_plan (hpos : 0 < p.layout.commitmentG1s) {cs : ConstraintSystem (Fr r)}
    {deg : Nat} {ls : List LookupPlan} (hl : lookupPlans cs deg p.qWords = .ok ls)
    (hm : MapFits cfg prog p.quotientMap.toMainMap) (hroom : lookupScratchWords ls ≤ cfg.nstack) :
    LookupsWf cfg prog ls := by
  -- Strategy: each record comes from one lookup and its entry of the table of addresses.
  have hw : ∀ w ∈ p.qWords.lookups, InMap p.quotientMap w.1 ∧
      InMap p.quotientMap w.2.2.1 ∧ InMap p.quotientMap w.2.2.2 ∧
      ∀ h ∈ w.2.1, InMap p.quotientMap h := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 (hw : w ∈ p.lookupPtrs)
    refine ⟨evalAt_in p hpos _ _, evalAt_in p hpos _ _, evalAt_in p hpos _ _, fun h hh => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    exact evalAt_in p hpos _ _
  have key : ∀ l ∈ ls, ∃ i a, ∃ w ∈ p.qWords.lookups, lookupPlan cs deg p.qWords i a w = .ok l := by
    intro l h
    unfold lookupPlans at hl
    dsimp only at hl
    split at hl; · cases hl
    obtain ⟨x, hx, h'⟩ := forall₂_mem (mapM_ok hl) l h
    exact ⟨x.2, x.1.1, x.1.2, (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hx)).2, h'⟩
  refine ⟨fun l h => ?_, ⟨_, namesFit_plan hm cs, fun l h => ?_⟩, hroom⟩ <;>
  · obtain ⟨i, a, w, hw', h'⟩ := key l h
    unfold lookupPlan at h'
    dsimp only at h'
    split at h'; swap; · cases h'
    obtain ⟨c, -, h'⟩ := bind_ok h'
    obtain ⟨chunks, h1, h'⟩ := bind_ok h'
    split at h'; · cases h'
    obtain ⟨table, h2, h'⟩ := bind_ok h'
    obtain ⟨sel, h3, h'⟩ := bind_ok h'
    cases h'
    first
    | obtain ⟨b1, b2, b3, b4⟩ := hw w hw'
      refine ⟨b1.dataAt hm, b2.dataAt hm, b3.dataAt hm, fun h hh => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hh
      exact (b4 a ha).dataAt hm
    | intro e he
      simp only [List.mem_cons, List.mem_append, List.mem_flatten] at he
      rcases he with rfl | he | ⟨es, ⟨ins, h4, h5⟩, he⟩
      · exact all_plan r_frMod (mapError_ok h3)
      · exact lowerAll_plan h2 e he
      · obtain ⟨b, -, h6⟩ := forall₂_mem (mapM_ok h1) ins h4
        obtain ⟨d, -, h7⟩ := forall₂_mem (mapM_ok h6) es h5
        exact lowerAll_plan h7 e he

/-! ### The trash arguments -/

/-- The name of a value is bound by its lines. -/
theorem bind_live (n : Names) (f : String → QStep) (hd : ∀ x, (f x).dst = x) (x : Option String) :
    (n.bind f x).1 ∈ (n.bind f x).2.lines.map QStep.dst := by
  unfold Names.bind
  split
  · next s hs => exact List.mem_map_of_mem (List.mem_of_find?_eq_some hs)
  · split <;> simp [Names.fresh, hd]

/-- **The name of a tree is bound by the emitter's lines.** -/
theorem emit_live (v : VExpr) (n : Names) : (v.emit n).1 ∈ (v.emit n).2.lines.map QStep.dst := by
  cases v <;> exact bind_live _ _ (fun _ => rfl) _

/-- **The name of a compressed list is bound by its lines.** -/
theorem compress_live (h : Bool) (ch : String) : ∀ (es : List NExpr) (acc : Option String)
    (n : Names), (∀ x, acc = some x → x ∈ n.lines.map QStep.dst) →
      (compress h ch es acc n).1 ∈ (compress h ch es acc n).2.lines.map QStep.dst
  | [], none, n, _ => by simp [compress, Names.fresh, QStep.dst]
  | [], some x, n, ha => ha x rfl
  | e :: es, acc, n, _ => by
      refine compress_live h ch es _ _ fun x hx => ?_
      cases hx
      simp [Names.fresh, QStep.dst]

/-- The name is still bound after the lines of another tree. -/
theorem emit_keep {b : List String} {N : String → EvalWord → Prop} {v : VExpr} {n : Names}
    (h : Gave cfg prog N b n (v.emit n)) {x : String} (hx : x ∈ n.lines.map QStep.dst) :
    x ∈ (v.emit n).2.lines.map QStep.dst := (h.pre.map _).subset hx

/-- **Every planned trash argument is well formed**, with the helpers `hs` of the contract. `hpos`:
    the proof has a commitment. `hc`: the contract has the helpers that the trash block calls. -/
theorem trashWf_plan (hpos : 0 < p.layout.commitmentG1s) {cs : ConstraintSystem (Fr r)}
    {ts : List QTrash} (hts : trashTerms cs p.qWords = .ok ts)
    (hm : MapFits cfg prog p.quotientMap.toMainMap) {hs : List PFn} (m : MainMap) (tau : Nat)
    (hc : ∀ f ∈ optHelpers, f.name ∈ callsL [trashPC m tau ts] → f ∈ hs) :
    ∀ t ∈ ts, TrashWf cfg prog hs t := by
  intro t ht
  unfold trashTerms at hts
  dsimp only at hts
  split at hts; · cases hts
  obtain ⟨x, hx, h⟩ := forall₂_mem (mapM_ok hts) t ht
  have hev : InMap p.quotientMap x.2 := by
    obtain ⟨i, -, e⟩ := List.mem_map.1 (List.of_mem_zip hx : _ ∧ x.2 ∈ p.trashPtrs).2
    rw [← e]; exact evalAt_in p hpos _ _
  obtain ⟨es, h1, h⟩ := bind_ok h
  obtain ⟨sel, h2, h⟩ := bind_ok h
  have H := namesFit_plan hm cs
  have hb : ∀ x ∈ ["q_trash_tau"], stepName x = false := by decide
  have G1 := compress_wf H hb true (ch := "q_trash_tau") List.mem_cons_self es (acc := none)
    (.empty _) (by simp) fun e he => eval_words true (lowerAll_plan h1 e he)
  have G2 := emit_wf H hb (sel.eval true) G1.next
    (eval_words true (all_plan r_frMod (mapError_ok h2)))
  have hcalls : ∀ s ∈ t.steps, ∀ f, s.helper = some f → f.name ∈ callsL [trashPC m tau ts] := by
    intro s hs' f hf
    refine callsL_mem List.mem_cons_self ?_
    rw [trashPC, callsP]
    refine callsL_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem ht)) ?_
    rw [trashTermPC, callsP, callsL_append, callsL_append, List.mem_append, List.mem_append]
    exact .inl (.inl (mem_calls hs' hf _))
  cases h
  exact ⟨G2.next.wf.sub fun s hs' f hf ho => hc f ho (hcalls s hs' f hf),
    emit_keep G2 (compress_live _ _ es _ _ (by simp)), emit_live _ _, hev.dataAt hm⟩

end

end Midfall.Proofs.Coverage.Qvm
