import Midfall.Proofs.Algebra.Meaning.FEval
import Midfall.Proofs.Algebra.Stages.Opening.EvalSets
import Midfall.Proofs.Algebra.Stages.Opening.Rotations

/-!
# Midfall.Proofs.Algebra.Stages.Opening.FEval: the sub-block of `f_eval`

## Purpose
Sub-block 4 of the opening section, the only one that can reject. Its meaning is proved in
`Meaning/FEval.lean` for any table of rotation numbers; here it is applied to the plan. Layer:
algebra (SPEC §10), part 1, group W6 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `flat_words`: words of lists that are one after the other are the words of the concatenation.
* `qEvals_fit`: the calldata positions of the evaluations at `x3` do not wrap.
* `fEval_refines`: **the block computes `fEvalT`, and rejects exactly when it fails.**

## Proof strategy
`fEval_sem` with the distinct rotations as numbering, and `setPointsT_eq` to return to the points of
the plan. What it reads is given by the sub-blocks 1 and 3; the sums of all sets in a row are
`RepSetEvals`, because `evalOff` counts the sizes of the sets before.

## Assumptions
Honest precompiles (the modular exponentiation of `scalar_inv`), the printed helper `scalar_inv`,
and `hfit`: the calldata position of the number of public inputs is a word. Without `hfit` the code
would read at `Q_EVAL_CPTR` modulo `2^256`.

## Not covered
When `fEvalT` fails: `openingT_isSome_iff` (Stages/Opening.lean).

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:1285-1511`; deployed contract lines 3022–3183;
`proofs/src/poly/kzg/mod.rs:471-482`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan PointSet g1Bytes)

/-- **Lists one after the other, as words**: if word `j` of list `s` is behind the words of the
    lists before it, then word `k` of the concatenation is at `k`. -/
theorem flat_words : ∀ (L : List (List (Fr r))) (f : ℕ → U256),
    (∀ s l, L[s]? = some l → ∀ j < l.length,
      f (((L.take s).map List.length).sum + j) = wd (l.getD j 0)) →
    ∀ k < L.flatten.length, f k = wd (L.flatten.getD k 0)
  | [], _, _, k, hk => by simp at hk
  | l :: L, f, h, k, hk => by
      rw [List.flatten_cons]
      by_cases hl : k < l.length
      · rw [getD_append_lt _ _ _ hl]
        simpa using h 0 l rfl k hl
      · obtain ⟨j, rfl⟩ : ∃ j, k = l.length + j := ⟨k - l.length, by omega⟩
        rw [getD_append_add]
        refine flat_words L (fun j => f (l.length + j)) (fun s m hm i hi => ?_) j (by
          rw [List.flatten_cons, List.length_append] at hk; omega)
        have := h (s + 1) m (by simpa using hm) i hi
        simpa [Nat.add_assoc] using this

/-- **The calldata position of the evaluations at `x3` is a word**, with room for one evaluation for
    each point set: they are before the number of public inputs. -/
theorem qEvals_fit {p : Plan} (hfit : p.layout.numInstanceCptr < 2 ^ 256) {i : ℕ}
    (hi : i ≤ p.sets.length) : (BitVec.ofNat 256 p.layout.qEvalsCptr +
      BitVec.ofNat 256 (32 * i) : U256).toNat = p.layout.qEvalsCptr + 32 * i := by
  have h₁ : p.layout.numInstanceCptr = p.layout.qEvalsCptr + 32 * p.sets.length + 128 := by
    change Midfall.Gen.proofCptr + (g1Bytes * (p.layout.commitmentG1s + 2) +
      32 * (p.layout.numEvals + p.sets.length)) = Midfall.Gen.proofCptr +
        g1Bytes * p.layout.commitmentG1s + 32 * p.layout.numEvals + g1Bytes +
          32 * p.sets.length + 128
    simp only [g1Bytes]
    omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  generalize p.layout.qEvalsCptr = a at *
  generalize p.layout.numInstanceCptr = b at *
  omega

section
variable {G : Type} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- **The block of `f_eval`.** The only place where the section can reject.

    Reading: from the challenges, the rotation points and the evaluations, the block writes
    `f_eval` at `F_EVAL_MPTR`, or it rejects exactly when the typed `fEvalT` fails. By
    `openingT_isSome_iff` that is when `x3` is an opening point or a point set repeats a point.

    Hypotheses besides the shape: `hP`, `hF` (the helper `scalar_inv` with its frame at
    `p.invFrame`), and `hfit`: the calldata position of the number of public inputs is a word. The
    planner does not check it, but it holds for every generated contract: `RunFacts.proofEnd`
    (`Stages/Glue/Facts.lean`). -/
theorem fEval_refines (C : Ctx) (env : ExecEnv) (p : Plan) (hs : OpenShape p)
    (vk : VerifyingKey (Fr r) G) (hP : HonestPrecompiles Pc product)
    (hF : C.F.lookup "scalar_inv" = some (siSig p.invFrame).2)
    (hfit : p.layout.numInstanceCptr < 2 ^ 256) (site : ℕ) :
    RefinesIn (fEvalW p) (RepFEvalIn env p vk) (RepFEval p)
      (fun a : Reads (Fr r) G × Quot (Fr r) => (fEvalT p vk a.1 a.2).toOption)
      (semL C env (Oracle.ordinary Pc) (fEvalC p site)) := by
  rintro ⟨rd, q⟩ V σ hV h
  set L := p.opening.distinctRots with hL
  have hmem : ∀ S ∈ p.sets, ∀ i ∈ S.rots, i ∈ L := fun S hS i hi =>
    ((distinctRots_spec p.opening).2 i).mpr
      ⟨schedSet p S, by rw [sched_sets]; exact List.mem_map_of_mem hS, hi⟩
  have hsets : p.fEval.sets = p.sets.map fun S => S.rots.map (L.idxOf ·) := by
    change rotIndices L ((p.opening.sets).map (·.rots)) = _
    rw [sched_sets, rotIndices, List.map_map, List.map_map]
    rfl
  -- the words that the block reads
  have hR : FEvalReads p.fEval env V σ (fun k => rotPoint vk rd.x (L.getD k 0)) rd.x2 rd.x3
      (setEvalsT p rd q) rd.qEvals (BitVec.ofNat 256 p.layout.qEvalsCptr) :=
    { r := hV.2, x2 := h.x2, x3 := h.x3, ptr := h.qCptr, rot := h.rots
      evals := by
        have hflat : (setEvalsT p rd q).toList.flatMap Array.toList =
            (p.sets.map (setEvalT p rd q)).flatten := by
          simp [setEvalsT, List.flatMap_def, Function.comp_def]
        rw [hflat]
        refine flat_words _ (fun k => σ (.mem .data (p.opening.ix .qEvalSet + k)))
          fun s l hl j hj => ?_
        obtain ⟨S, hS, rfl⟩ : ∃ S, p.sets[s]? = some S ∧ setEvalT p rd q S = l := by
          simpa using hl
        have := h.evals s S hS j hj
        have ho : (((p.sets.map (setEvalT p rd q)).take s).map List.length).sum =
            p.opening.evalOff s := by
          rw [OpeningSchedule.evalOff, sched_sets, ← List.map_take, ← List.map_take, List.map_map,
            List.map_map]
          exact congrArg List.sum (List.map_congr_left fun S _ => (setEvalT_getD p rd q S).1)
        rw [ho, ← Nat.add_assoc]
        exact this
      proof := fun i hi => by
        have hi' : i < p.sets.length := h.length ▸ hi
        rw [qW, qEvals_fit hfit (Nat.le_of_lt hi')]
        exact h.qEvals i hi' }
  have hsem := fEval_sem (C := C) (env := env) (P := p.fEval) hP hF site
    (by
      rw [hsets]
      intro ix hix
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hix
      simpa using (set_nonempty hs hS).1)
    (by
      rw [hsets]
      intro ix hix i hi
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hix
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact List.idxOf_lt_length_of_mem (hmem S hS j hj))
    (by rw [hsets]; simp [setEvalsT, setEvalT, Function.comp_def])
    (by rw [hsets, List.length_map]; exact h.length) hR
  rw [hsets, ← setPointsT_eq p vk rd.x L hmem] at hsem
  have hcode : ∀ τ, semL C env (Oracle.ordinary Pc) (fEvalC p site) V τ =
      (fEvalPC p.fEval site).toACode.sem C env (Oracle.ordinary Pc) V τ := fun τ => semL_single ..
  dsimp only
  unfold RunsTo
  rw [hcode]
  cases hv : fEvalT p vk rd q with
  | error f => exact hsem.2 f hv
  | ok v =>
      obtain ⟨σ', h₁, h₂, h₃⟩ := hsem.1 v hv
      exact ⟨_, σ', h₁, ⟨rfl, h₂⟩, fun k hk => h₃ k (fun h => hk (.inl h)) fun i h =>
        hk (.inr ⟨i, h⟩)⟩

end

end Midfall.Proofs.Algebra.Stages
