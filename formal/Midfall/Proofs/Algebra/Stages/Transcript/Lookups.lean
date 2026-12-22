import Midfall.Proofs.Algebra.Stages.Transcript.Steps
import Midfall.Proofs.Algebra.Stages.Transcript.Lists

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Lookups: the lookups' helpers and running sums

## Purpose
In the proof the helpers of a lookup are followed by its running sum. The code copies the helpers of
all lookups to one region and the running sums to the next one. This file proves that the code does
the typed step `lookupsT`, for every list of lookups. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `lookups_step`: the lookups from any point on.
* `lookups_walk`: **the lookups**.

## Proof strategy
Induction on the list of the numbers of helpers, as for the phases (`Transcript/Phases.lean`), with
two walk variables that stay bound.

## Assumptions
None. `TrCtx` and "the helpers end where the running sums start" are hypotheses.

## Not covered
Nothing of this part.

## References
`Midfall/Ir/Blocks/Transcript/Segment.lean` (`lookupsPC`); template
`templates/partials/verifier/TranscriptProofParser.yul:204-229`; Rust
`proofs/src/plonk/verifier.rs:180-215`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra

variable {G : Type} [Group G] {g1 : G1Codec G} {H : Halo2.Hash} {C : Ctx} {env : ExecEnv}
  {tp : TranscriptPlan}

/-- **The lookups from any point on**: the buffer is filled up to word `tw`, the next helper goes to
    word `h` of `data` and the next running sum to word `z`. A lookup may have no helper. -/
theorem lookups_step (cx : TrCtx g1 H C env tp) (ω : Oracle) : ∀ (ns : List ℕ)
    (i tw h z : ℕ) {s s' : Sponge (Fr r) G} {V : Vars} {σ : Store} {l : List G},
    h + 4 * ns.sum ≤ z → AtWalk g1 env tp s tw V σ → (look V "lookup_helper_walk").isSome →
    (look V "lookup_z_walk").isSome → (lookupsT g1 ns).run s = some (l, s') →
    ∃ V' σ', semL C env ω (toACodeL (lookupsPC i tw h z ns)) V σ = .next V' σ' ∧
      Done g1 env tp (fun k => TrW (tw + 4 * (ns.sum + ns.length)) k ∨ DataW h (4 * ns.sum) k ∨
        DataW z (4 * ns.length) k) s' (tw + 4 * (ns.sum + ns.length)) V σ V' σ' ∧
      l.length = ns.sum + ns.length ∧ LookupsAt g1 h z ns l σ'
  | [], i, tw, h, z, s, s', V, σ, l, _, hw, _, _, hr => by
      cases hr
      exact ⟨V, σ, rfl, ⟨hw, fun _ h => h, fun _ _ => rfl⟩, rfl, fun k hk => absurd hk (by simp)⟩
  | n :: ns, i, tw, h, z, s, s', V, σ, l, hd, hw, hw₁, hw₂, hr => by
      simp only [List.sum_cons, List.length_cons] at hd ⊢
      obtain ⟨⟨hs, s₁⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
      dsimp only at hr
      obtain ⟨⟨Z, s₂⟩, h2, hr⟩ := Option.bind_eq_some_iff.mp hr
      dsimp only at hr
      obtain ⟨⟨l', s₃⟩, h3, hr⟩ := Option.bind_eq_some_iff.mp hr
      cases hr
      obtain ⟨V₁, σ₁, m₁, d₁, hl₁, p₁⟩ := g1Loop_step cx ω h (by decide) hw hw₁ h1
      obtain ⟨V₂, σ₂, m₂, d₂, p₂⟩ := g1Read_step cx ω
        [c' s!"Accumulator commitment for lookup {i}. This is",
          c' "always one G1 when the lookup section is present."] [] (pv "lookup_z_walk")
        (some "lookup_z_walk") z (by intro x hx; cases hx; decide) d₁.at_ h2
      obtain ⟨V₃, σ₃, m₃, d₃, hl₃, p₃⟩ := lookups_step cx ω ns (i + 1) _ (h + 4 * n) (z + 4)
        (by omega) d₂.at_ (d₂.keeps _ (d₁.keeps _ hw₁)) (d₂.keeps _ (d₁.keeps _ hw₂)) h3
      -- what the running sum and the later lookups do not write
      have k₂ : ∀ j < 4 * hs.length, σ₂ (.mem "data" (h + j)) = σ₁ (.mem "data" (h + j)) :=
        fun j hj => d₂.frame _ (by
          rintro (⟨j, -, e⟩ | ⟨j', hj', e⟩)
          · simp at e
          · simp only [Slot.mem.injEq, true_and] at e; omega)
      have k₃ : ∀ q, ((h ≤ q ∧ q < h + 4 * n) ∨ (z ≤ q ∧ q < z + 4)) →
          σ₃ (.mem "data" q) = σ₂ (.mem "data" q) :=
        fun q hq => d₃.frame _ (by
          rintro (⟨j, -, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩)
          · simp at e
          · simp only [Slot.mem.injEq, true_and] at e; omega
          · simp only [Slot.mem.injEq, true_and] at e; omega)
      have hlen : tw + 4 * (n + ns.sum + (ns.length + 1)) =
          tw + 4 * n + 4 + 4 * (ns.sum + ns.length) := by omega
      rw [hlen]
      refine ⟨V₃, σ₃, ?_, ?_, ?_, LookupsAt.cons hl₁ ((p₁.keep k₂).keep fun j hj => k₃ _ (by omega))
        (p₂.keep fun j hj => k₃ _ (by omega)) p₃⟩
      · rw [lookupsPC, toACodeL_append]
        exact (semL_append_next _ ((semL_cons_next _ m₁).trans m₂)).trans m₃
      · refine (d₁.trans d₂ (W'' := fun k => TrW (tw + 4 * n + 4) k ∨
          DataW h (4 * n) k ∨ DataW z 4 k) ?_).trans d₃ ?_
        · rintro k ((⟨j, hj, e⟩ | h) | (h | h))
          · exact .inl ⟨j, by omega, e⟩
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro k ((⟨j, hj, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩) | (h | ⟨j, hj, e⟩ | ⟨j, hj, e⟩))
          · exact .inl ⟨j, by omega, e⟩
          · exact .inr (.inl ⟨j, by omega, e⟩)
          · exact .inr (.inr ⟨j, by omega, e⟩)
          · exact .inl h
          · exact .inr (.inl ⟨4 * n + j, by omega, by rw [e, Nat.add_assoc]⟩)
          · exact .inr (.inr ⟨4 + j, by omega, by rw [e, Nat.add_assoc]⟩)
      · rw [List.length_append, List.length_cons, hl₁, hl₃]; omega

/-- **The lookups' helpers and running sums.** In the proof they alternate; in memory the helpers of
    all lookups are together, and the running sums follow.

    `hd`: the helpers end where the running sums start. Used by `lookups_opt`
    (`Transcript/Parts.lean`). -/
theorem lookups_walk (cx : TrCtx g1 H C env tp) (ω : Oracle)
    (hd : tp.dIx tp.lookupHelperBase + 4 * tp.totalHelpers ≤ tp.dIx tp.lookupZBase) :
    WalkStep g1 env tp
      (fun k => TrW (1 + 4 * tp.numPermutationZs + 4 * (tp.totalHelpers + tp.numLookups)) k ∨
        DataW (tp.dIx tp.lookupHelperBase) (4 * tp.totalHelpers) k ∨
        DataW (tp.dIx tp.lookupZBase) (4 * tp.numLookups) k)
      (lookupsT g1 tp.lookupHelpers) (1 + 4 * tp.numPermutationZs)
      (1 + 4 * tp.numPermutationZs + 4 * (tp.totalHelpers + tp.numLookups))
      (fun l _ σ => l.length = tp.totalHelpers + tp.numLookups ∧
        LookupsAt g1 (tp.dIx tp.lookupHelperBase) (tp.dIx tp.lookupZBase) tp.lookupHelpers l σ)
      (semL C env ω (lookupsCode tp)) := by
  intro s l s' V σ h hr
  obtain ⟨V', σ', m, d, h1⟩ := lookups_step cx ω tp.lookupHelpers 0 _ _ _ hd
    ((h.cons (x := "lookup_helper_walk") (BitVec.ofNat 256 tp.lookupHelperBase) (by decide)).cons
      (x := "lookup_z_walk") (BitVec.ofNat 256 tp.lookupZBase) (by decide)) rfl rfl hr
  exact ⟨V', σ', (semL_cons_next _ rfl).trans ((semL_cons_next _ rfl).trans m), d.at_, h1, d.frame⟩

end Midfall.Proofs.Algebra.Stages
