import Midfall.Proofs.Coverage.Sections.Common
import Midfall.Proofs.Coverage.Sections.OfBuild
import Midfall.Proofs.MainParts
import Midfall.Proofs.Coverage.Sections.Direct.Accepted

/-!
# Midfall.Proofs.Coverage.Sections.HelperTable: the circuit's own functions are in the table

## Purpose
A section's triple needs that the functions it calls have their signatures in the table of the
block. `helpers_lookup` says so for the helpers that every contract has. This file says it for the
accumulator's and for the quotient's, which depend on the circuit. Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `acc_lookup`: the accumulator's helpers.
* `fns_inTable`: **the quotient's functions, for any quotient whose names are free** (`NamesFree`).
* `vm_names`: the interpreter's helpers have free names; `QuotientOf.names`: so have the quotient's
  functions for either option.

## Proof strategy
The table is the list of the first helpers, the accumulator's and then the quotient's
(`mainFns_eq`). A name is looked up from the front. For the accumulator there are few cases: none or
one of two kinds, and in each case the names are fixed, so the lookup is computed. The quotient's
functions can be hundreds; each is found because its name is not one of the names before it.

## Assumptions
None.

## Not covered
That a section calls no other function: that is in its triple. The names of the direct quotient's
functions: `direct_names`.

## References
`Midfall/Gen/Main.lean` (`helperParts`, `parts`), `Midfall/Gen/Plan/Quotient/Parts.lean`
(`helpersOf`); `Midfall/Proofs/Coverage/Main.lean` (`sectionsOk_plan`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen Midfall.Spec

/-- **The accumulator's helpers have their signatures in the block's table**: the decoders, and the
    validator when there is an accumulator. The hypothesis of `acc_ok` on the table. -/
theorem acc_lookup (M : MainPlan) : ∀ f ∈ accHelpersPF M.acc,
    (partsFns M.parts).lookup f.sig.1 = some f.sig.2 := by
  have h : ∀ f ∈ accHelpersPF M.acc, (partsFns M.helperParts).lookup f.sig.1 = some f.sig.2 := by
    unfold MainPlan.helperParts
    cases M.acc with
    | none =>
        simp only [accHelpersPF, accDecodersPF, List.forall_mem_cons, List.not_mem_nil,
          false_imp_iff, implies_true, and_true]
        and_intros <;> rfl
    | some A =>
        simp only [accHelpersPF, accDecodersPF, List.cons_append, List.nil_append,
          List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        cases A.kind <;> and_intros <;> rfl
  intro f hf
  rw [mainFns_eq, List.lookup_append, h f hf]
  rfl

/-- The names of the functions before the quotient's are reserved. -/
theorem helperParts_reserved (M : MainPlan) :
    ∀ x ∈ partsFns M.helperParts, x.1 ∈ reservedFns := by
  have h : ∀ l : List (String × FnSig), l.all (fun x => reservedFns.contains x.1) = true →
      ∀ x ∈ l, x.1 ∈ reservedFns := fun l h x hx =>
    List.contains_iff_mem.1 (List.all_eq_true.1 h x hx)
  refine h _ ?_
  unfold MainPlan.helperParts
  cases M.acc with
  | none => rfl
  | some A => cases hk : A.kind <;> simp only [accHelpersPF, accDecodersPF, hk] <;> rfl

/-- Looking up a name that is not in the list finds nothing. -/
theorem lookup_none {β : Type} {l : List (String × β)} {n : String} (h : ∀ x ∈ l, x.1 ≠ n) :
    l.lookup n = none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      have h1 : (n == x.1) = false := by simpa using (h x (List.mem_cons_self ..)).symm
      rw [List.lookup_cons, h1]
      exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **The quotient's functions have their signatures in the block's table**, when their names are
    different and not reserved. The hypothesis of the quotient's section on the table, for both
    options. -/
theorem fns_inTable (M : MainPlan) (h : NamesFree M.quotient) :
    InTable (partsFns M.parts) M.quotient.fns := by
  intro f hf
  have h0 : (partsFns M.helperParts).lookup f.name = none := lookup_none fun x hx he =>
    h.free f hf (he ▸ helperParts_reserved M x hx)
  rw [mainFns_eq, List.lookup_append, h0]
  have hn := h.nodup
  generalize M.quotient.fns = l at hf hn
  clear h
  change (l.map PFn.sig).lookup f.name = _
  induction l with
  | nil => cases hf
  | cons g l ih =>
      rw [List.map_cons, List.nodup_cons] at hn
      rw [List.map_cons, List.lookup_cons]
      rcases List.mem_cons.1 hf with rfl | hf
      · have : (f.name == (PFn.sig f).1) = true := beq_self_eq_true f.name
        rw [this]
      · have : (f.name == (PFn.sig g).1) = false := by
          have h1 : g.name ≠ f.name := fun h => hn.1 (h ▸ List.mem_map_of_mem hf)
          exact beq_eq_false_iff_ne.2 (Ne.symm h1)
        rw [this]
        exact ih hf hn.2

/-- The interpreter's helpers are chosen from three (`Quotient.helpersOf`). -/
theorem vm_helpers {H : Hash} {p : Plan} {q : CompiledQuotient} {b : QuotientBlock}
    (h1 : p.compile H = .ok q) (h2 : q.block = .ok b) :
    ∃ g, b.helpers = [qPow5PF, qLimb7PF false, qLimb7PF true].filter g := by
  obtain ⟨_, -, h2⟩ := bind_ok h2
  obtain ⟨c, -, h3⟩ := bind_ok h1
  obtain ⟨ch, -, h3⟩ := bind_ok h3
  obtain ⟨q', hq, h3⟩ := bind_ok h3
  cases h2
  cases h3
  obtain ⟨perm, -, hq⟩ := bind_ok hq
  obtain ⟨ls, -, hq⟩ := bind_ok hq
  obtain ⟨ts, -, hq⟩ := bind_ok hq
  obtain ⟨_, -, hq⟩ := bind_ok hq
  obtain ⟨inl, -, hq⟩ := bind_ok hq
  obtain ⟨nat, -, hq⟩ := bind_ok hq
  cases hq
  have key : ∀ c, ∃ g, Quotient.helpersOf c =
      [qPow5PF, qLimb7PF false, qLimb7PF true].filter g := fun c => ⟨_, rfl⟩
  exact key _

/-- **The interpreter's helpers have different names**, none of them reserved. -/
theorem vm_names {H : Hash} {p : Plan} {q : CompiledQuotient} {b : QuotientBlock}
    (h1 : p.compile H = .ok q) (h2 : q.block = .ok b) : NamesFree b.section := by
  obtain ⟨g, hg⟩ := vm_helpers h1 h2
  have hs : b.section.fns.Sublist [qPow5PF, qLimb7PF false, qLimb7PF true] := by
    change b.helpers.Sublist _
    rw [hg]; exact List.filter_sublist
  have h3 : ([qPow5PF, qLimb7PF false, qLimb7PF true].map (·.name)).Nodup := by decide
  have h4 : ∀ f ∈ [qPow5PF, qLimb7PF false, qLimb7PF true], f.name ∉ reservedFns := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    decide
  exact ⟨h3.sublist (hs.map _), fun f hf => h4 f (hs.subset hf)⟩

/-- **The functions of the quotient of a plan have free names**, for either option. -/
theorem _root_.Midfall.Proofs.QuotientOf.names {H : Hash} {I : GenInput} {z : QuotientSizes}
    {p : Plan} {c : QuotientCode} {Q : QuotientSection} (h : QuotientOf H p c Q)
    (hp : Plan.of I z = .ok p) : NamesFree Q := by
  cases h with
  | vm _ hq hb => exact vm_names hq hb
  | direct hd => exact direct_names hp hd

end Midfall.Proofs.Coverage
