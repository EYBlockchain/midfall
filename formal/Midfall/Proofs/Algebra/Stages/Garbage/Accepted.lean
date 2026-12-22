import Midfall.Proofs.Algebra.Stages.Entry.Run
import Midfall.Proofs.Algebra.Stages.Garbage.LastMsm
import Midfall.Proofs.Algebra.Stages.Garbage.Middle
import Midfall.Proofs.Algebra.Stages.Garbage.PairingPoints
import Midfall.Proofs.Algebra.Stages.Garbage.QuotientWrites
import Midfall.Proofs.Algebra.Stages.Garbage.TranscriptWords

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.Accepted: an accepted calldata is an encoding

## Purpose
The garbage half of the algebra theorem: if the generated contract accepts a calldata, then that
calldata is the encoding of public inputs and proof messages. Nothing malformed is accepted: no
scalar of `r` or more, no 128 bytes that are not a point of the group, no missing and no additional
byte. Layer: algebra (SPEC §10), part 1, the result of group W0 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `accepted_shape`: an accepted calldata has the plan's lengths and head words.
* `acc_next`: the accumulator's check keeps `r`.
* `opening_takes`: every point of the proof was taken by a multiplication that answered.
* `accepted_facts`: **an accepted calldata has canonical scalars, and points only.**
* `garbage`: **an accepted calldata is an encoding**, with the facts about the plan as hypotheses.
* `garbage_of_linked`: **the same for every assembled contract that is linked to its key**, with no
  hypothesis about the plan.

## Proof strategy
One accepting run is read forward, for a calldata of which nothing is known.

    (a) shape     accepted_shape, from the entry (`EntrySplit`)
    (b) scalars   transcript_words
    (c) points    transcript_words     the 128 bytes of each point are in its slot
                  mid_slots            nothing writes such a slot before the point is taken
                  finalMsm_takes       the last multiplication takes every point but `pi`
                  pairingInputs_takes  the multiplication by `x3` takes `pi`
                  batch_truthy, verdict_truthy   `success` was not 0, so these calls answered
    encoding      calldata_of_facts

`success = 1` at the final test (`FinalPairing.yul:78`) is what makes the calls count: each call is
inside `if success`, a call that fails sets it to 0, and nothing sets it back.

## Assumptions
`HonestPrecompiles`: a precompile that answers was given a valid input. `Eip2537.Holds`: what the
model accepts as a point of the group is the encoding of one. `G1CodecLaws`: the width of a point.

## Not covered
That such a calldata is accepted only when the Reference accepts it: the good path
(`Stages/Glue/ChainGen.lean`) and part 2. The word returned is not looked at: a run that returned
`false` would have the same facts.

## References
docs/STAGES.md §3; `Parts.lean` (`Garbage`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Gen (Plan QuotientSizes QuotientCode QuotientBlock ProofPoint)

variable {H : Halo2.Hash} {I : GenInput} {z : QuotientSizes} {p : Plan} {c : QuotientCode}
  {Q : QuotientBlock} {codehash : ℕ} {A : Artifacts} {C : Ctx} {env : ExecEnv} {ω : Oracle}
  {Pc : Precompiles}

/-! ### The shape -/

/-- **An accepted calldata has the right shape**, and the run of the sections on it, from the state
    after the key load, returned the same word.

    The checks: the head words in the first block (Halo2Verifier.sol:75); the proof's length, the
    number of public inputs and `calldatasize()` in `vkLoadPC` (VkLoading.yul:102-112). Used by
    `garbage`. -/
theorem accepted_shape {W : ExecEnv} (hE : EntrySplit H I p Q A W Pc) (fmp v : U256) (cd : Bytes)
    {w : U256} {τ : Store} (h : runOn A fmp W Pc H v cd = .returned w τ) :
    ShapeOk cd.data.toList p ∧
      semL A.ctx (callEnv W H v cd) (.ordinary Pc) (restC p Q) (entryV W) (entryS A fmp p) =
        .returned w τ := by
  have hs : cd.size < 2 ^ 256 := by
    by_contra hn
    unfold runOn at h
    rw [dite_eq_right hn] at h
    cases h
  obtain ⟨h1, h2⟩ := hE fmp v cd hs
  by_cases hsh : ShapeOk cd.data.toList p ∧ (I.render.layout = .raised → fmp.toNat ≤ I.layoutBase)
  · exact ⟨hsh.1, (h1 hsh.1 hsh.2).symm.trans h⟩
  · rw [h2 hsh] at h; cases h

/-- **The accumulator's check keeps the value of `r`**, on any calldata. So `r` is still the modulus
    when the transcript starts. It says nothing about the other variables. -/
theorem acc_next {V V' : Vars} {σ σ' : Store}
    (h : semL C env ω (accC p) V σ = .next V' σ') : look V' "r" = look V "r" := by
  refine look_next ?_ h
  unfold accC
  cases p.acc with
  | none => simp [toACodeL, assignsL]
  | some B =>
      dsimp only
      rw [accPrecheckPC_toACode]
      simp [assignsL, ACode.assigns, requireSuccessP]

/-! ### The points -/

section Accept
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {product : Midfall.Yul.PairingProduct}

/-- The sub-blocks of the opening declare nothing at the level of the opening. -/
theorem opening_decls (p : Plan) (s : ℕ) : declsL (rotationsC p ++ (x1PowersC p ++ (evalSetsC p ++
    (fEvalC p s ++ (finalMsmC p (s + p.fEval.sets.length) ++
      pairingInputsC p (s + p.fEval.sets.length + 1)))))) = [] := by
  have d : declsL (evalSetsC p) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun c hc => ?_
    unfold evalSetsC at hc
    obtain ⟨⟨S, i⟩, -, hc⟩ := List.mem_flatMap.mp hc
    rw [List.mem_singleton.mp hc]
    rfl
  simp only [declsL_append, d]
  rfl

/-- **Every point of the proof was taken.**

    In words: let the code from the Lagrange block to the end of the opening go on from the store
    `σ₂`, with `success` not 0 at its end. Then the slot of every point of the proof held a point of
    the group already in `σ₂`: the multiplications that read the slots answered, and nothing wrote
    the slots before. Used by `accepted_facts`. -/
theorem opening_takes (hp : Plan.of I z = .ok p) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds g1 c₂ product) (hL : LagrFits p) (hQ : QuotOk p Q) (s : ℕ)
    {V₂ V₅ V₆ : Vars} {σ₂ σ₅ σ₆ : Store}
    (h₂ : semL C env (.ordinary Pc) (toACodeL (lagrangePC p.lagrange s) ++
      toACodeL [Qvm.quotientBlockPC Q.cfg Q.prog Q.parts] ++ toACodeL [linearizationPC p.lin])
      V₂ σ₂ = .next V₅ σ₅)
    (h₅ : semL C env (.ordinary Pc) (openingC p (s + 2)) V₅ σ₅ = .next V₆ σ₆) (t : Truthy V₆) :
    ∀ q ∈ p.protocol.points, HoldsPt g1 "data" (ptSlot p q) σ₂ := by
  -- into the block of the opening, and to its last two sub-blocks
  rw [openingC_eq] at h₅
  obtain ⟨W, h, hW⟩ := block_next h₅
  have tW : Truthy W := t.of_look (hW _ (by rw [opening_decls]; simp))
  rw [show rotationsC p ++ (x1PowersC p ++ (evalSetsC p ++ (fEvalC p (s + 2) ++
      (finalMsmC p (s + 2 + p.fEval.sets.length) ++
        pairingInputsC p (s + 2 + p.fEval.sets.length + 1))))) =
    (rotationsC p ++ (x1PowersC p ++ (evalSetsC p ++ fEvalC p (s + 2)))) ++
      (finalMsmC p (s + 2 + p.fEval.sets.length) ++
        pairingInputsC p (s + 2 + p.fEval.sets.length + 1)) by simp only [List.append_assoc]] at h
  obtain ⟨Va, σa, ha, h⟩ := next_split h
  obtain ⟨Vb, σb, hb, hc⟩ := next_split h
  obtain ⟨tb, hpi⟩ := pairingInputs_takes (g1 := g1) hP hH _ hc tW
  obtain ⟨-, hrest⟩ := finalMsm_takes (g1 := g1) hp hP hH _ hb tb
  obtain ⟨k₁, k₂⟩ := mid_slots hp hL hQ s (s + 2 + p.fEval.sets.length)
  -- nothing wrote a slot of a point before the last multiplication
  have hmid : semL C env (.ordinary Pc) (midC p Q s) V₂ σ₂ = .next Va σa := by
    unfold midC
    rw [semL_append_next _ h₂, ha]
  intro q hq
  have hold : HoldsPt g1 "data" (ptSlot p q) σa := by
    by_cases hqp : q = .pi
    · -- `pi` is taken after the last multiplication, which keeps its slot
      subst hqp
      obtain ⟨X, hX⟩ := hpi
      refine ⟨X, fun j hj => ?_⟩
      have := keepsL C env (.ordinary Pc) _ _ (k₂ j hj) Va σa
      rw [hb] at this
      exact (show σb _ = σa _ from this).symm.trans (hX j hj)
    · exact hrest q hq hqp
  obtain ⟨X, hX⟩ := hold
  refine ⟨X, fun j hj => ?_⟩
  have := keepsL C env (.ordinary Pc) _ _ (k₁ q hq j hj) V₂ σ₂
  rw [hmid] at this
  exact (show σa _ = σ₂ _ from this).symm.trans (hX j hj)

/-- **The facts about an accepted calldata**: a run of the sections that returned a word, whatever
    word, had public inputs below `r`, scalars below `r`, and points only.

    `hL` and `hQ` are facts about the plan (`lagrFits_of_plan`, `quotOk_of_parts`); `hb` says that
    the calldata's addresses do not overflow (`calldata_bound`). The pairing's result does not
    matter here. Used by `garbage`. -/
theorem accepted_facts (hp : Plan.of I z = .ok p) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds g1 c₂ product) (hF : TranscriptHelpers C p.transcript.transcriptMptr)
    (hb : p.layout.instanceCptr + 32 * p.ni < 2 ^ 256) (hL : LagrFits p) (hQ : QuotOk p Q)
    {V : Vars} {σ τ : Store} {w : U256} (hr : look V "r" = some rW)
    (h : semL C env (.ordinary Pc) (restC p Q) V σ = .returned w τ) :
    (∀ j < p.ni, (wordFrom env.calldata (p.layout.instanceCptr + 32 * j)).toNat < r) ∧
      (∀ i, (planKinds p)[i]? = some .fr →
        (wordFrom env.calldata (slotOffset (planKinds p) i)).toNat < r) ∧
      ∀ i q, p.protocol.points[i]? = some q → CdPt g1 env (ptCptr p i) := by
  unfold restC at h
  dsimp only at h
  generalize lagrangeSite p = s at h
  -- cut the run at every section
  obtain ⟨V₁, σ₁, h₁, h⟩ := returned_split (sections_retFree p 0).acc h
  obtain ⟨V₂, σ₂, h₂, h⟩ := returned_split (sections_retFree p 0).transcript h
  obtain ⟨V₃, σ₃, h₃, h⟩ := returned_split (sections_retFree p s).lagrange h
  obtain ⟨V₄, σ₄, h₄, h⟩ := returned_split hQ.retFree h
  obtain ⟨V₅, σ₅, h₅, h⟩ := returned_split (sections_retFree p 0).lin h
  obtain ⟨V₆, σ₆, h₆, h⟩ := returned_split (sections_retFree p _).opening h
  obtain ⟨V₇, σ₇, h₇, h⟩ := returned_split (sections_retFree p _).batch h
  -- `success` was not 0 at the end of the opening
  have t₆ : Truthy V₆ := batch_truthy _ h₇ (verdict_truthy _ h)
  obtain ⟨hi, hfr, hw⟩ := transcript_words hp hF hb ((acc_next h₁).trans hr) h₂
  have hpt := opening_takes (g1 := g1) hp hP hH hL hQ s
    (by rw [List.append_assoc, semL_append_next _ h₃, semL_append_next _ h₄, h₅]) h₆ t₆
  refine ⟨hi, hfr, fun i q hq => ?_⟩
  obtain ⟨X, hX⟩ := hpt q (List.mem_of_getElem? hq)
  exact ⟨X, fun j hj => (hw i q hq j hj).symm.trans (hX j hj)⟩

/-! ### The theorem -/

/-- **An accepted calldata is an encoding** (`Garbage`).

    In words: take the generated contract, linked, with honest precompiles. If it accepts a
    calldata, that calldata is the encoding of `ni` public inputs and of messages of the plan's
    kinds. By `planKinds_eq_schedule` those are the Reference's kinds.

    It is stated for `runOn`, which is `Meaning.run` on the calldata of a call (`runOn_call`). Of
    the returned word nothing is used: a run that returns `false` has the same facts.

    Hypotheses about the plan: `hE` (`entry_run`), `hL` (`lagrFits_of_plan`), `hQ`
    (`quotOk_of_parts`) and `hb` (`calldata_bound`); `garbage_of_linked` proves them. -/
theorem garbage {W : ExecEnv} (hA : Assembled H I z p c Q codehash A)
    (hE : EntrySplit H I p Q A W Pc) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds g1 c₂ product) (hc : G1CodecLaws g1) (hL : LagrFits p) (hQ : QuotOk p Q)
    (hb : p.layout.instanceCptr + 32 * p.ni < 2 ^ 256) (fmp v : U256) :
    Garbage (p := r) g1 p.ni (planKinds p) (fun cd => Shell.Selects cd ∧
      ∃ w σ, runOn A fmp W Pc H v cd = .returned w σ ∧ Bytes.wordBytes w = abiTrue) := by
  rintro cd ⟨hsel, w, τ, hrun, -⟩
  obtain ⟨hsh, hrest⟩ := accepted_shape hE fmp v cd hrun
  have hF : TranscriptHelpers A.ctx p.transcript.transcriptMptr := by
    have := transcriptHelpers_main A.ctx.L (p.main codehash c.certHash Q)
    rw [← hA.fns] at this
    exact this
  obtain ⟨hi, hf, hq⟩ := accepted_facts (g1 := g1) (env := callEnv W H v cd) hA.plan hP hH hF hb hL
    hQ rfl hrest
  exact calldata_of_facts hc cd hsel hsh rfl hb hi hf hq

/-- **The same for every assembled contract that is linked to its key contract.**

    In words: let the artifacts `A` be the assembly of the planner's results, `Q` being the
    quotient's part that the planner made, and let the world hold the key contract. With honest
    precompiles, every calldata that the contract accepts is the encoding of `ni` public inputs and
    of messages of the plan's kinds. There is no hypothesis about the size of the plan: the
    generator's own checks give what `garbage` asks. Used by `garbage_gen`
    (`Midfall/Proofs/Algebra/Main.lean`). -/
theorem garbage_of_linked {W : ExecEnv} {D : QSteps} (hA : Assembled H I z p c Q codehash A)
    (hq : QuotOf p Q D) (hl : Linked A W) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds g1 c₂ product) (hc : G1CodecLaws g1) (fmp v : U256) :
    Garbage (p := r) g1 p.ni (planKinds p) (fun cd => Shell.Selects cd ∧
      ∃ w σ, runOn A fmp W Pc H v cd = .returned w σ ∧ Bytes.wordBytes w = abiTrue) :=
  garbage hA (entry_run hA hl Pc) hP hH hc (lagrFits_of_plan hA.plan)
    (quotOk_of_parts hq) (calldata_bound hA) fmp v

end Accept

end Midfall.Proofs.Algebra.Stages
