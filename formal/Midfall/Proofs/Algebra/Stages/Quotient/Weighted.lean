import Midfall.Proofs.Algebra.Stages.Quotient.Calls
import Midfall.Proofs.Algebra.Stages.Quotient.DirectPlan
import Midfall.Proofs.Algebra.Stages.Quotient.Families

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Weighted: the families' functions in the direct quotient

## Purpose
The direct quotient has a Yul function for the permutation argument, one for the lookups and one for
the trash arguments, if the circuit has them (`families`). Each adds its identities to the main sum
with the powers of `y` from a table. This file states for them what `Families.lean` and `Trash.lean`
prove for both ways to fold. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `FamilyFn … f n vs`: **the function `f` adds the values `vs`**, as identities from number `n` on.

## Main statements
* `families_fold`: **the functions that the planner makes add the identities of the three
  families**, in order, from the number of the gates on; and with the gates these are all `m`
  identities.

## Proof strategy
`permBody_folds`, `lookupBody_folds` and `trashBody_folds` for the fold `weighted m`. The numbers
that the planner gives are right (`numberLookups_numbered`, `numberTrash_numbered`), because a
family has as many identities as the planner counted (`counts_eq`). A family without identities has
no function, and its list of values is empty. The only helper that a body calls is `q_pow5`
(`Calls.lean`), which the planner declares if a body calls it.

## Assumptions
The helpers of the direct quotient are in the table of functions (`hF`).

## Not covered
The calls of these functions, and the first line of their bodies (`leavePC`), which does nothing.

## References
`Midfall/Gen/Plan/Direct/Parts.lean` (`families`); PLAN §3, decision 107; ADR 0009.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir (Ctx Oracle Store PFn PCode semL toACodeL)
open Midfall.Ir.Qvm
open Midfall.Gen (Plan DirectPlan)
open Midfall.Gen.Quotient (callsL)
open Midfall.Gen.Direct (families directBlock leavePC numberLookups numberTrash familyPF familyNote)
open Midfall.Proofs Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-- **The function `f` adds the values `vs` to the main sum**, as identities from number `n` on, of
    `m` in all. `In` is what the body reads besides the sum, the powers of `y` and the modulus.

    `body` says (`FoldsPiece`, `QuotientSum.lean`): from variables in which `r` is the modulus, and
    a store with `In` in which the main sum is `x` after `n` identities (`SumAt (.weighted m)`), the
    lines after the first one end normally with the same variables; the main sum is `x` with the
    values `vs` folded in, after `n + vs.length` identities; and only `numer[0]` and words of the
    region `stack` have changed (`famW`). -/
structure FamilyFn (C : Ctx) (env : ExecEnv) (ω : Oracle) (m : Nat) (y : Fr r) (In : Store → Prop)
    (f : PFn) (n : Nat) (vs : List (Fr r)) : Prop where
  /-- Its parameter is the modulus. -/
  params : f.params = ["r"]
  /-- It returns nothing. -/
  rets : f.rets = []
  /-- Its body: the first line does nothing; the lines after it add the values. -/
  body : ∃ cs, f.body = leavePC "family" :: cs ∧
    FoldsPiece (.weighted m) y In n vs (semL C env ω (toACodeL cs))

section
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan} {vk : VerifyingKey (Fr r) G}
  {d : DirectPlan} {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- **The helper `q_pow5` for a body of a family**: if the body calls no other function (`h1`), and
    the planner's test sees the body (`h2`), then `q_pow5` is in the table when the body calls
    it. -/
theorem helpersIn_of_pow5 {F : Folding} {M : Midfall.Ir.MainMap} {c all : List PCode}
    (h1 : Pow5Only c) (h2 : ∀ x ∈ callsL c, x ∈ callsL all)
    (hF : (F.pow5PF M).name ∈ callsL all →
      C.F.lookup (F.pow5PF M).name = some (PFn.sig (F.pow5PF M)).2) :
    HelpersIn C (F.pow5PF M) c := by
  intro f hf hc
  have hn : (qLimb7PF false).name ≠ qPow5PF.name ∧ (qLimb7PF true).name ≠ qPow5PF.name := by
    simp [qLimb7PF, qPow5PF]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact hF (h2 _ hc)
  · exact absurd (h1 _ hc) hn.1
  · exact absurd (h1 _ hc) hn.2

/-- A part of a list that may be missing, with the values that belong to it. -/
theorem numbered_opt {α : Type} {P : α → Nat → Prop} {len : α → Nat} {b : Prop} [Decidable b]
    {n : Nat} {x : α} {xs : List α} (h0 : b → len x = 0) (hx : ¬ b → P x n)
    (hs : Numbered P len (n + len x) xs) : Numbered P len n ((if b then [] else [x]) ++ xs) := by
  split
  · next h => rw [h0 h] at hs; exact hs
  · next h => exact ⟨hx h, hs⟩

/-- **The functions of the permutation argument, the lookups and the trash arguments add their
    identities.**

    In words: let the planner of the direct quotient succeed on the plan `p` with `d`, and let the
    direct quotient's helpers be in the table of functions. Then the functions `families` belong,
    one by one, to lists of values such that
    * all lists together are the identities of the permutation argument, of the lookups and of the
      trash arguments, in this order (the part of `identsT` after the gates);
    * with the gates these are all `m` identities;
    * each function adds its values, as identities from the number on that is its place after the
      gates and the functions before it (`Numbered`).

    A family without identities has no function and no list.

    Used for the section of the direct quotient, whose block calls the functions in this order. -/
theorem families_fold (hd : p.directPlan = .ok d) (S : QCommon p vk d.perm d.lookups d.trash)
    (hF : ∀ f ∈ (directBlock (p.placed d) d.perm d.lookups d.trash).helpers,
      C.F.lookup f.name = some (PFn.sig f).2) :
    ∃ fs : List (PFn × List (Fr r)),
      fs.map (·.1) = families (p.placed d) d.perm d.lookups d.trash ∧
      fs.flatMap (·.2) = permIds vals vk.cs vk.csDegree frDelta ++
        lookupIds vals vk.cs vk.csDegree ++ trashIds vals vk.cs ∧
      d.program.gates.length + (fs.map fun f => f.2.length).sum = d.program.m ∧
      Numbered (fun f n => FamilyFn C env ω d.program.m rd.y (QuotIn p (rd, lg)) f.1 n f.2)
        (fun f => f.2.length) d.program.gates.length fs := by
  -- Strategy: the list is built as `families` is, with the values beside each function. A family
  -- without identities has an empty list of values, so leaving it out changes nothing.
  obtain ⟨-, hc⟩ := direct_counts hd S
  obtain ⟨c1, c2, c3⟩ := counts_eq (rd := rd) (lg := lg) S hc
  have hm : d.program.m = d.program.gates.length +
      (d.program.counts.perm + d.program.counts.lookup + d.program.counts.trash) := rfl
  let D := p.placed d
  let N := famPlan p (.weighted d.program.m)
  let a := d.program.gates.length
  let b := a + d.program.counts.perm
  let e := b + d.program.counts.lookup
  let P := permBodyPC N { d.perm with first := a }
  let L := lookupBodyPC N (numberLookups b d.lookups)
  let T := [trashPC N.toMainMap N.fold p.quotientMap.tau (numberTrash e d.trash)]
  let f1 := familyPF "q_permutation" (familyNote D a d.program.counts.perm
    "permutation argument (proofs/src/plonk/permutation.rs)" "permutation loop") P
  let f2 := familyPF "q_lookups" (familyNote D b d.program.counts.lookup
    "LogUp lookups (proofs/src/plonk/logup.rs)" "lookup emitter") L
  let f3 := familyPF "q_trash" (familyNote D e d.program.counts.trash
    "trash argument (proofs/src/plonk/trash.rs)" "trash emitter") T
  let v1 := permIds vals vk.cs vk.csDegree frDelta
  let v2 := lookupIds vals vk.cs vk.csDegree
  let v3 := trashIds vals vk.cs
  let fs : List (PFn × List (Fr r)) :=
    (if d.program.counts.perm = 0 then [] else [(f1, v1)]) ++
      ((if d.program.counts.lookup = 0 then [] else [(f2, v2)]) ++
        ((if d.program.counts.trash = 0 then [] else [(f3, v3)]) ++ []))
  have hfs : fs.map (·.1) = families D d.perm d.lookups d.trash := by
    simp only [fs, List.map_append, apply_ite (List.map Prod.fst), List.map_nil, List.map_cons,
      List.append_nil, families, List.append_assoc]
    rfl
  -- the helper
  have hh : ∀ (c : List PCode) (f : PFn), Pow5Only c → f.body = leavePC "family" :: c →
      f ∈ families D d.perm d.lookups d.trash →
      HelpersIn C ((Folding.weighted d.program.m).pow5PF p.quotientMap.toMainMap) c := by
    intro c f h1 h2 h3
    refine helpersIn_of_pow5 (all := (families D d.perm d.lookups d.trash).flatMap (·.body)) h1
      (fun x hx => ?_) fun h4 => hF _ ?_
    · obtain ⟨l1, l2, e1⟩ := List.append_of_mem h3
      rw [e1, List.flatMap_append, List.flatMap_cons, callsL_append, callsL_append, h2, callsL]
      simp [hx]
    · simp only [directBlock, List.mem_append]
      right
      exact (ite_eq_left (List.contains_iff_mem.2 h4)) ▸ List.mem_singleton_self _
  have hmem : ∀ x ∈ fs, x.1 ∈ families D d.perm d.lookups d.trash := fun x hx =>
    hfs ▸ List.mem_map_of_mem hx
  have hvs : fs.flatMap (·.2) = v1 ++ v2 ++ v3 := by
    have h1 : ∀ (c : Nat) (f : PFn) (v : List (Fr r)), v.length = c →
        (if c = 0 then [] else [(f, v)]).flatMap (·.2) = v := by
      intro c f v h
      split
      · next h0 => rw [List.eq_nil_of_length_eq_zero (h.trans h0)]; rfl
      · simp
    simp only [fs, List.flatMap_append, h1 _ _ _ c1, h1 _ _ _ c2, h1 _ _ _ c3,
      List.append_nil, v1, v2, v3, List.append_assoc]
  refine ⟨fs, hfs, hvs, ?_, ?_⟩
  · rw [← List.length_flatMap, hvs, hm, List.length_append, List.length_append, c1, c2, c3]
  · have e1 : v1.length = d.program.counts.perm := c1
    have e2 : v2.length = d.program.counts.lookup := c2
    have e3 : v3.length = d.program.counts.trash := c3
    refine numbered_opt (fun h => e1.trans h) (fun h => ⟨rfl, rfl, P, rfl, ?_⟩) ?_
    · exact permBody_folds S (show a + v1.length ≤ d.program.m by rw [e1, hm]; omega)
    refine numbered_opt (fun h => e2.trans h) (fun h => ⟨rfl, rfl, L, rfl, ?_⟩) ?_
    · have h1 : (f2, v2) ∈ fs := by simp [fs, h]
      rw [show d.program.gates.length + (f1, v1).2.length = b by simp only [e1]; rfl]
      exact lookupBody_folds S (numberLookups_same ..) (numberLookups_numbered ..)
        (show b + v2.length ≤ d.program.m by rw [e2, hm]; omega)
        (hh L f2 (lookupBody_calls N _) rfl (hmem _ h1))
    refine numbered_opt (fun h => e3.trans h) (fun h => ⟨rfl, rfl, T, rfl, ?_⟩) trivial
    have h1 : (f3, v3) ∈ fs := by simp [fs, h]
    rw [show d.program.gates.length + (f1, v1).2.length + (f2, v2).2.length = e by
      simp only [e1, e2]; rfl]
    exact trashBody_folds S (numberTrash_same ..) (numberTrash_numbered ..)
      (show e + v3.length ≤ d.program.m by rw [e3, hm]; omega)
      (hh T f3 (trash_calls S.trash (numberTrash_same ..) _ _ _) rfl (hmem _ h1))

end

end Midfall.Proofs.Algebra.Stages
