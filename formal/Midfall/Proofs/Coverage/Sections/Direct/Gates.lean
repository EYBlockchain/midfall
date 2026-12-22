import Midfall.Proofs.Coverage.Sections.Direct.Before
import Midfall.Proofs.Coverage.Sections.Direct.Identity

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Gates: the calls of the gates' identities

## Purpose
The section calls the functions of the gates' identities in order. Before the first identity of a
gate it computes the vectors and tables that the gate needs. This file proves that the check accepts
all these lines: every vector and every table is written before the first identity that reads it.
Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `identity_reads`: an identity reads only what the gates up to it have computed.
* `gates_ok`: **the calls of the gates' identities.**

## Proof strategy
By induction on the identities that are left. The invariant: for every identity before, the areas of
its gate (`areasOf`) are written. If the gate is the one of the identity before, nothing is
computed, and its areas are written already; else they are computed now.

A shifted vector is computed before the first gate that sums over it. This gate has an identity that
is not after the current one (`find_user`), so the invariant covers it. A table belongs to one gate.

## Assumptions
None beyond `Fits`, `Sound` and `HelpersIn`.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Direct/Section.lean` (`gatesPC`, `shiftsOf`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Ir.Qvm
open Midfall.Proofs.Quotient.Direct

variable {C : Ctx} {fs : Option (List String)} {ns : List String} {p : ℕ} {D : Placed p}
  {As : List (Area (Fr p))}

/-- **Identity number `n` reads only what was computed**: `hA`, the copies are made; `hB`, for each
    of the first `n + 1` identities the areas of its gate are written. -/
theorem identity_reads (h : Fits C.L D) (hD : Sound D) (hH : HelpersIn C D)
    (hA : ∀ v ∈ D.copied, Area.vec v ∈ As) {n : Nat} {g : GateFn (Fr p)}
    (hg : D.P.gates[n]? = some g)
    (hB : ∀ u ∈ D.P.gates.take (n + 1), ∀ a ∈ areasOf D u.gate, a ∈ As) {S : DSet}
    (hS : Ready C.L D As S) : EOk C D S g.gate g.expr := by
  have hm : g ∈ D.P.gates := List.mem_of_getElem? hg
  have hin : g ∈ D.P.gates.take (n + 1) := List.mem_iff_getElem?.2 ⟨n, by simp [hg]⟩
  refine gate_reads h hD hH hS hm (fun v hv => ?_) fun t ht => ?_
  · -- a vector: without a shift by the copies, else by the first gate that sums over it
    cases hs : v.shift with
    | none =>
        have hb := hD.clean.vec_base hm hv
        rw [base_self hs] at hb
        exact written_plain hA hb hs
    | some c =>
        obtain ⟨u, u1, u2⟩ := find_user (q := fun h : GateFn (Fr p) => h.expr.sumVecs.contains v) hg
          (List.contains_iff_mem.mpr hv)
        refine .inr (hB u u1 _ (List.mem_append_left _ (List.mem_map_of_mem ?_)))
        exact List.mem_filter.mpr ⟨vec_shift hm hv (by simp [hs]), by simp only [u2]; simp⟩
  · exact hB g hin _ (List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨table_listed hm ht, by simp⟩)))

/-- **The calls of the gates' identities are accepted.** `pre` are the identities before, `last` the
    gate of the last one. Hypotheses: `hA`, the copies are made; `hB`, the areas of the gates of
    `pre` are written; `hl`, so are those of `last`. At the end the sums, the powers and everything
    from before are still there. -/
theorem gates_ok (h : Fits C.L D) (hD : Sound D) (hH : HelpersIn C D) (hq : "q_r" ∈ ns)
    (hi : "q_i" ∉ ns) : ∀ (l pre : List (GateFn (Fr p))) (last : Option Nat)
      (As : List (Area (Fr p))), D.P.gates = pre ++ l → (∀ v ∈ D.copied, Area.vec v ∈ As) →
      (∀ u ∈ pre, ∀ a ∈ areasOf D u.gate, a ∈ As) →
      (∀ g, last = some g → ∀ a ∈ areasOf D g, a ∈ As) →
      AccM C fs ns [] (toACodeL (gatesPC D last (l.zipIdx pre.length))) ns []
        (Ready C.L D As) (Ready C.L D [])
  | [], _, _, _, _, _, _, _ => by
      simp only [List.zipIdx_nil, gatesPC, toACodeL]
      exact AccM.nil fun S hS => hS.fewer fun a ha => absurd ha List.not_mem_nil
  | g :: l, pre, last, As, hl, hA, hB, hlast => by
      have hg : D.P.gates[pre.length]? = some g := by rw [hl]; simp
      have hm : g ∈ D.P.gates := List.mem_of_getElem? hg
      have hj : pre.length < D.P.m := by
        have := congrArg List.length hl
        simp only [List.length_append, List.length_cons] at this
        simp only [DProgram.m]; omega
      have ht : D.P.gates.take (pre.length + 1) = pre ++ [g] := by
        rw [hl, List.take_append]; simp
      have hid : (g, pre.length) ∈ D.P.gates.zipIdx := by
        rw [List.mem_iff_getElem?]; exact ⟨pre.length, by simp [hg]⟩
      -- the call, when the areas of the gate are among `As'`
      have call : ∀ As', (∀ a ∈ As, a ∈ As') → (∀ a ∈ areasOf D g.gate, a ∈ As') →
          AccM C fs ns [] [(callPC (identityPF D pre.length g)).toACode] ns [] (Ready C.L D As')
            (Ready C.L D As') := fun As' h1 h2 =>
        identity_ok h hq (hH.ids _ hid) hj (hD.clean.target g hm) fun S hS =>
          identity_reads h hD hH (fun v hv => h1 _ (hA v hv)) hg (fun u hu a ha => by
            rw [ht] at hu
            rcases List.mem_append.mp hu with hu | hu
            · exact h1 a (hB u hu a ha)
            · obtain rfl := List.mem_singleton.mp hu
              exact h2 a ha) hS
      -- the other identities, after it
      have rest : ∀ As', (∀ a ∈ As, a ∈ As') → (∀ a ∈ areasOf D g.gate, a ∈ As') →
          AccM C fs ns [] (toACodeL (gatesPC D (some g.gate) (l.zipIdx (pre.length + 1)))) ns []
            (Ready C.L D As') (Ready C.L D []) := fun As' h1 h2 => by
        have := gates_ok h hD hH hq hi l (pre ++ [g]) (some g.gate) As' (by rw [hl]; simp)
          (fun v hv => h1 _ (hA v hv)) (fun u hu a ha => by
            rcases List.mem_append.mp hu with hu | hu
            · exact h1 a (hB u hu a ha)
            · obtain rfl := List.mem_singleton.mp hu
              exact h2 a ha) fun g' e a ha => by cases e; exact h2 a ha
        simpa using this
      rw [List.zipIdx_cons, gatesPC, toACodeL_append]
      by_cases e : last = some g.gate
      · simp only [e, ite_true]
        exact (call As (fun _ h => h) (hlast _ e)).append (rest As (fun _ h => h) (hlast _ e))
      · simp only [e, ite_false]
        rw [toACodeL_prePC, toACodeL_append]
        exact ((before_ok h hD hH (Nat.le_refl _) hA hq hi g.gate).append (call _
          (fun a ha => List.mem_append_left _ ha) fun a ha => List.mem_append_right _ ha)).append
          (rest _ (fun a ha => List.mem_append_left _ ha) fun a ha => List.mem_append_right _ ha)

end Midfall.Proofs.Coverage.Direct
