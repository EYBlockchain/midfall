import Midfall.Proofs.Algebra.Stages.Quotient.LookupInputs
import Midfall.Proofs.Algebra.Stages.Quotient.LookupProducts

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.LookupChunk: the identity of one chunk

## Purpose
A lookup has one helper polynomial for each chunk of its inputs. Its identity says that the helper
is the sum of the inverses of the chunk's factors, both sides times their product. This file proves
that the block of a chunk adds this identity. Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `quotIn_scratch`: the inputs survive what a chunk writes.
* `lkChunk_adds`: **the block of one chunk adds its identity.**

## Proof strategy
Two texts. One input: the lines compute `f + β`, and the value is `h·(f+β) - 1`, which is the
general form for one factor. Two inputs or more: `inputs_sem`, then `products_run`, then one line.
The fold is `foldBlock_adds` in both cases.

## Assumptions
None.

## Not covered
A chunk without inputs: the contract's identity would be 0 and the Reference's the helper's
evaluation. No such chunk exists (`chunkByDegree_ok`, `LookupPlan.lean`).

## References
`Midfall/Ir/Blocks/Quotient/Lookup.lean` (`lkChunkPC`); `proofs/src/plonk/logup.rs:441-477`; Rust
`src/lowering/quotient.rs:1592-1706` of `proofs/solidity-verifier`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientBlock)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

section Chunk
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan}
  {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps} {rd : Reads (Fr r) G}
  {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The plan of the generated bodies. -/
local notation "natP" => Midfall.Gen.Quotient.QuotientMap.toNativePlan (Plan.quotientMap p)

/-- The inputs survive writes to the stack region and to the main accumulator. -/
theorem quotIn_scratch (n : Nat) :
    Stable (fun k => stackPW n k ∨ numerW k) inputs :=
  quotIn_stable' p _ fun i h => by
    rcases h with ⟨j, -, h⟩ | h
    · simp at h
    · simp [numerW] at h

/-- **The block of one chunk adds its identity.**

    In words: for a chunk `ca` of a lookup of the key, lowered to `c`, and the helper's evaluation
    `h`, the block adds the identity `h · Π_i (f_i + β) - Σ_i Π_{j≠i} (f_j + β)` to the main
    accumulator. It ends with the variables it started with, and changes only the three tables and
    the main accumulator.

    Hypotheses: `hr`, `hy`: `r` is the modulus and `y` the challenge; `hM`, `hl`: a table has `M`
    words, enough for the chunk; `hne`: the chunk has an input, since for none the contract's
    identity is 0 and the Reference's is `h`; `hw`: the word `w` holds `h`; `hh`: the helpers that
    the lines call are declared.

    It holds for factors that are 0, where the Reference panics (`logup.rs:460`).

    Used by `lkChunks_adds`. -/
theorem lkChunk_adds (S : QSetting C p vk Q D) {V0 : Vars}
    (hr : look V0 "r" = some rW) (hy : look V0 "y" = some (wd rd.y)) {M : Nat}
    (hM : 3 * M ≤ Q.cfg.nstack) {ca : Array (Array (Expression (Fr r)))}
    {c : List (List NExpr)} (hc : ca.toList.mapM (lowerAll vk.cs p.qWords) = .ok c)
    (hne : c ≠ []) (hl : c.length ≤ M) {w : EvalWord} {h : Fr r}
    (hw : ∀ σ, inputs σ → wordOf p σ w = wd h)
    (hh : ∀ f ∈ Midfall.Gen.Quotient.helpersOf [lkChunkPC natP M c w],
      C.F.lookup f.name = some (PFn.sig f).2) :
    AddsBetween Q.cfg (fun k => stackPW (3 * M) k ∨ numerW k) inputs (fun _ => True) rd.y
      (onMain [h * (densT vals ca).prod - othersSum (densT vals ca)])
      (· = lkHead natP M vals ++ V0) (· = lkHead natP M vals ++ V0)
      (semL C env ω (toACodeL [lkChunkPC natP M c w])) := by
  obtain ⟨hr1, hβ, hθ⟩ := look_lkHead (M := M) (a := vals) (P := natP) hr
  have hy1 : look (lkHead natP M vals ++ V0) "y" = some (wd rd.y) := by
    simp [lkHead, look_cons, hy]
  have hh := HelpersIn.left (HelpersIn.block (C := C) hh)
  have hF := mapM_ok hc
  have hlen : (densT vals ca).length = c.length := by simp [densT, hF.length_eq]
  -- Strategy: by the number of inputs, as the generator does. Both cases end with
  -- `foldBlock_adds`, from the value of the last line.
  match c, hne with
  | [f], _ =>
    -- one input: `h·(f+β) - 1`
    refine foldBlock_adds C env ω natP _ _ fun a σ hi ha => ?_
    obtain ⟨es, l, h1, h2, h3⟩ := List.forall₂_cons_right_iff.1 hF
    cases h2
    have hd : densT vals ca = [compT vals (vals).theta es + (vals).beta] := by simp [densT, h3]
    obtain ⟨h3, h4⟩ := lowerAll_val S.toQPlanned hi h1 (vals).theta
    have K := compress_val (O := ["q_lookup_theta"]) (c := (vals).theta) (by decide)
      p.quotientMap.pow5 (List.mem_singleton_self _)
      (E0 := valOf (lkHead natP M vals ++ V0)) (by simp [valOf, hθ])
      (Scope.empty (P := EvalName vk.cs p.qWords.toQLayout)) h4
    obtain ⟨A, e1, e2, e3⟩ := lines_sem C env ω (n := {}) (σ := σ) rfl K.scope hr1 (fun _ => rfl)
      hh.left
    have hr2 := (look_outer e2).trans hr1
    refine ⟨("q_lookup_eval", wd (h * (densT vals ca).prod - othersSum (densT vals ca))) :: A, σ,
      ?_, ?_, ?_, ?_, ha, fun _ _ => rfl⟩
    · rw [toACodeL_append]
      refine (semL_append_next _ (by exact e1)).trans ((semL_let _ ?_).trans rfl)
      rw [hd, h3, List.prod_singleton]
      refine val_sub hr2 (val_mul hr2 (hw σ hi) (val_add hr2 ((e3 _).trans K.val)
        (val_var ((look_outer e2).trans hβ)))) (val_one.trans ?_)
      simp [othersSum]
    · simpa [look_cons] using hr2
    · simpa [look_cons] using (look_outer e2).trans hy1
    · simp [look_cons]
  | f :: g :: c, _ =>
    -- two or more: the table of factors, the products, then the value
    refine foldBlock_adds C env ω natP _ _ fun a σ hi ha => ?_
    obtain ⟨_, σ₁, e1, ⟨A, rfl, hA⟩, h1, a1, f1⟩ := inputs_sem (env := env) (ω := ω) S hr hM hc hl
      hh.left.left a _ σ rfl hi ha
    have hx : ∀ x ∈ lkNames, look (A ++ (lkHead natP M vals ++ V0)) x =
        look (lkHead natP M vals ++ V0) x := fun x hx => look_append_of_not_mem fun h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact hA e he hx
    have hr2 := (hx "r" (by decide)).trans hr1
    have hy2 := (hx "y" (by decide)).trans hy1
    obtain ⟨σ₂, e2, f2⟩ := products_run (C := C) (env := env) (ω := ω) hr2
      (M := M) (by rw [hlen]; simp) (by rw [hlen]; exact hl) h1
    rw [hlen] at e2
    have f3 : ∀ k, ¬ stackPW (3 * M) k → σ₂ k = σ k := fun k hk =>
      (f2 k hk).trans (f1 k fun ⟨i, h1, h2⟩ => hk ⟨i, by omega, h2⟩)
    refine ⟨("q_lookup_eval", wd (h * (densT vals ca).prod - othersSum (densT vals ca))) ::
      ("q_lookup_sum", wd (othersSum (densT vals ca))) ::
      ("q_lookup_product", wd (densT vals ca).prod) :: A, σ₂, ?_, ?_, ?_, ?_, ?_, f3⟩
    · rw [toACodeL_append, semL_append_next _ (by
        rw [toACodeL_append]; exact (semL_append_next _ e1).trans e2)]
      refine (semL_let _ ?_).trans rfl
      have hr3 : look (("q_lookup_sum", wd (othersSum (densT vals ca))) ::
          ("q_lookup_product", wd (densT vals ca).prod) ::
          (A ++ (lkHead natP M vals ++ V0))) "r" = some rW := by simpa [look_cons] using hr2
      exact val_sub hr3 (val_mul hr3
        (hw σ₂ (quotIn_scratch (3 * M) σ σ₂ (fun k hk => f3 k fun h => hk (.inl h)) hi))
        (val_var (by simp [look_cons]))) (val_var (by simp [look_cons]))
    · simpa [look_cons] using hr2
    · simpa [look_cons] using hy2
    · simp [look_cons]
    · exact ha.stack fun k hk => f3 k fun ⟨i, _, h⟩ => hk i h

end Chunk

end Midfall.Proofs.Algebra.Stages
