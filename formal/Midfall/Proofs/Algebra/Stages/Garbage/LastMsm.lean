import Midfall.Proofs.Algebra.Stages.Entry.Checks
import Midfall.Proofs.Algebra.Stages.Garbage.MsmCut
import Midfall.Proofs.Algebra.Stages.Garbage.MsmPoints
import Midfall.Proofs.Algebra.Stages.Opening.MsmPairs
import Midfall.Proofs.Algebra.Stages.Opening.Sources

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.LastMsm: the last multiplication takes every point but `pi`

## Purpose
The contract checks nothing about a point of the proof but the size of its coordinates. That each is
on the curve and in the subgroup is checked by the one multiplication of the opening that has them
all, but `pi`, as inputs. This file proves that it has them. Layer: algebra (SPEC §10), part 1,
group W0 of docs/STAGES.md.

## Main definitions
* `framePC S`: the sub-block up to the call. `Quiet cs`: `cs` does not name `success`.

## Main statements
* `finalMsm_cut`: the sub-block is `framePC`, the guarded call, and the store of `v`.
* `consumed_of_plan`: **every point of the proof is an input of a checked multiplication**, by the
  planner's test `uncoveredPoint`.
* `point_pair`: so every point but `pi` has its pair in the frame, copied from its slot.
* `finalMsm_takes`: **the last multiplication takes every point but `pi`.**

## Proof strategy
The planner refuses a key with a point that no multiplication takes. So a point of the proof is
in the list `consumed`: a commitment of a point set, a limb and the linearized polynomial is in a
set, or one of the two points of the opening argument. `MsmCut.lean` gives the pair of each.
The run ends with `success` not 0, so the call was answered, and by `msm_points` each pair had a
point; its words are those of the slot before the sub-block.

## Assumptions
`HonestPrecompiles` and `Eip2537.Holds`, as hypotheses.

## Not covered
`pi`: `PairingPoints.lean`.

## References
`Midfall/Gen/Plan/Opening.lean` (`consumed`);
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:529-572`, `:1529-1688`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan QuotientSizes ProofPoint ProtocolPlan comRef g1Bytes)

/-! ### Names -/

/-- **`cs` does not name `success` as assigned.** -/
def Quiet (cs : List PCode) : Prop := "success" ∉ assignsL (toACodeL cs)

/-- One after the other. -/
theorem Quiet.append {a b : List PCode} (ha : Quiet a) (hb : Quiet b) : Quiet (a ++ b) := by
  unfold Quiet at *
  rw [toACodeL_append, assignsL_append, List.mem_append, not_or]
  exact ⟨ha, hb⟩

/-- A list of pieces. -/
theorem Quiet.flatMap {α : Type} {f : α → List PCode} (h : ∀ a, Quiet (f a)) :
    ∀ l : List α, Quiet (l.flatMap f)
  | [] => by simp [Quiet, toACodeL, assignsL]
  | a :: l => by rw [List.flatMap_cons]; exact (h a).append (Quiet.flatMap h l)

/-- A pair names nothing. -/
theorem pair_quiet (fr : MsmFrame) (k : ℕ) (src : PExpr) (sl : RegionName × ℕ) (e : PExpr) :
    Quiet (pairPC fr k src sl e) := by
  simp [Quiet, pairPC, copyPt, toACodeL, PCode.toACode, assignsL, ACode.assigns]

/-- The powers of `x4` and `v`. -/
theorem x4Block_quiet (n : ℕ) (t : Bool) (a : ℕ) (rg : RegionName) (i : ℕ) :
    Quiet (x4BlockPC n t a rg i) := by
  have hp : ∀ k, "success" ≠ idxName "x4_pow_" k := fun k => ne_idx k
  unfold Quiet x4BlockPC
  cases t <;>
    simp [toACodeL_append, toACodeL_map, toACodeL_flatMap, toACodeL, PCode.toACode,
      assignsL_append, assignsL_map, assignsL_flatMap, assignsL, ACode.assigns, hp]

/-- The pairs of the commitments: they assign the scalars of the linearized polynomial only. -/
theorem pairs_quiet (S : OpeningSchedule) (fr : MsmFrame) : ∀ (es : List (ℕ × ℕ × ComRef)) (k : ℕ),
    Quiet (S.pairsPC fr k es)
  | [], _ => by simp [Quiet, OpeningSchedule.pairsPC, toACodeL, assignsL]
  | (s, i, c) :: es, k => by
      refine Quiet.append ?_ (pairs_quiet S fr es _)
      have hq : "success" ≠ OpeningSchedule.linQ k := ne_idx k
      have hc : "success" ≠ OpeningSchedule.linC k := ne_idx k
      cases c with
      | point a => exact pair_quiet _ _ _ _ _
      | identity => simp [Quiet, OpeningSchedule.comPairsPC, toACodeL, assignsL]
      | linearization =>
          refine (Quiet.append ?_ (.flatMap (fun j => ?_) _)).append (.flatMap (fun a => ?_) _)
          · simp [Quiet, toACodeL, PCode.toACode, assignsL, ACode.assigns, hq, hc]
          · refine (pair_quiet _ _ _ _ _).append ?_
            split <;> simp [Quiet, toACodeL, PCode.toACode, assignsL, ACode.assigns, hc]
          · exact pair_quiet _ _ _ _ _

/-! ### The cut -/

/-- The four values read once, and the powers of `x4`. -/
def frameHeadPC (S : OpeningSchedule) : List PCode := (S.finalMsmPC 0).take 4 ++
  x4BlockPC S.sets.length S.truncated (S.at' .fEval) "data" (S.ix .fEval)

/-- The pair of `f_com`, the last one. -/
def fComPC (S : OpeningSchedule) : List PCode :=
  pairPC S.msmFrame (S.msmTerms - 1) (S.adr .fCom) ("data", S.ix .fCom)
    (pv (idxName "x4_pow_" S.sets.length))

/-- **The sub-block up to the call**: the frame is written. -/
def framePC (S : OpeningSchedule) : List PCode :=
  frameHeadPC S ++ (S.pairsPC S.msmFrame 0 S.entries ++ fComPC S)

/-- The call's frame and output. -/
def msmIO (S : OpeningSchedule) : PCallIO :=
  { addr := 0x0c, inE := pm S.msmFrame.addr, inR := S.msmFrame.reg, inI := S.msmFrame.ix,
    inW := 5 * S.msmTerms, outE := S.adr .finalCom, outR := "data", outI := S.ix .finalCom,
    outW := 4, inF := .hexMin, outF := .hexMin }

/-- **The sub-block is the frame, the guarded call, and the store of `v`.** -/
theorem finalMsm_cut (S : OpeningSchedule) (site : ℕ) : S.finalMsmPC site =
    framePC S ++ ([flagCallIfPC "success" site (msmIO S)] ++
      [.store (S.adr .v) "data" (S.ix .v) (pv "v")]) := by
  simp only [framePC, frameHeadPC, fComPC, OpeningSchedule.finalMsmPC, List.append_assoc]
  rfl

/-- The part before the call does not name `success`. -/
theorem frame_quiet (S : OpeningSchedule) : Quiet (framePC S) := by
  refine (Quiet.append ?_ (x4Block_quiet _ _ _ _ _)).append
    ((pairs_quiet _ _ _ _).append (pair_quiet _ _ _ _ _))
  simp [Quiet, OpeningSchedule.finalMsmPC, x4GluePC, toACodeL, PCode.toACode, assignsL,
    ACode.assigns]

/-- The values read once and the powers write nothing. -/
theorem head_frame (S : OpeningSchedule) (n : ℕ) : FrameFrom n (frameHeadPC S) := by
  refine .append (.of_none fun t => ?_) (.of_none fun t => ?_)
  · simp [OpeningSchedule.finalMsmPC, x4GluePC, toACodeL, PCode.toACode, slotsWL, slotsW]
  · unfold x4BlockPC
    cases S.truncated <;>
      simp [toACodeL_append, toACodeL_map, toACodeL_flatMap, toACodeL, PCode.toACode,
        slotsWL_append, slotsWL_map, slotsWL_flatMap, slotsWL, slotsW]

/-- A pair among those of the commitments is in the frame. -/
theorem HasPair.frame {S : OpeningSchedule} {sl : RegionName × ℕ}
    (h : HasPair S (0 + termsOf S S.entries) sl (S.pairsPC S.msmFrame 0 S.entries)) :
    HasPair S S.msmTerms sl (framePC S) := by
  have ht : S.msmTerms = termsOf S S.entries + 1 := rfl
  refine (h.left ?_ (by omega)).right (head_frame S 0)
  exact (pair_frame S (S.msmTerms - 1) _ _ _).mono (by omega)

/-- The pair of `f_com` is in the frame. -/
theorem fCom_pair (S : OpeningSchedule) :
    HasPair S S.msmTerms ("data", S.ix .fCom) (framePC S) := by
  have ht : S.msmTerms = termsOf S S.entries + 1 := rfl
  have h := HasPair.pair (S := S) (S.msmTerms - 1) (S.adr .fCom) ("data", S.ix .fCom)
    (pv (idxName "x4_pow_" S.sets.length))
  rw [show S.msmTerms - 1 + 1 = S.msmTerms by omega] at h
  exact (h.right ((pairs_frame S S.entries 0).mono (by omega))).right (head_frame S 0)

/-! ### The planner's test -/

variable {I : GenInput} {z : QuotientSizes} {p : Plan}

/-- **Every point of the proof is an input of a checked multiplication**: the planner refuses a key
    where one is not (`PlanError.uncoveredPoint`). -/
theorem consumed_of_plan (hp : Plan.of I z = .ok p) {q : ProofPoint}
    (hq : q ∈ p.protocol.points) : q ∈ Midfall.Gen.consumed p.protocol p.sets :=
  (checked_of_plan hp).covered q hq

/-- The commitments of the plan's sets, with the numbers of set and position. -/
theorem entry_of_mem {s : Midfall.Gen.PointSet} {c : Option CommitSlot} (hs : s ∈ p.sets)
    (hc : c ∈ s.coms) : ∃ n i, (n, i, comRef p.addresses p.protocol c) ∈ p.opening.entries := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hs
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
  refine ⟨n, i, ?_⟩
  rw [entries_eq]
  refine List.mem_map.2 ⟨(n, i, c), ?_, rfl⟩
  exact List.mem_flatMap.2 ⟨(s, n), List.mem_zipIdx_iff_getElem?.2 hn,
    List.mem_map.2 ⟨(c, i), List.mem_zipIdx_iff_getElem?.2 hi, rfl⟩⟩

/-- **A commitment of the proof has an address in `data`**: that of its kind. -/
theorem com_addr {c : CommitSlot} (hc : ProofPoint.com c ∈ p.protocol.points) :
    ∃ a, comRef p.layout p.protocol (some c) = .point a ∧ p.layout.challengeMptr ≤ a := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, -⟩ := mapBases p.layout
  rw [points_eq] at hc
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, lookupNames, reduceCtorEq, and_false, exists_false, ProofPoint.com.injEq,
    exists_eq_right] at hc
  rcases hc with ⟨c, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | hc | ⟨i, -, rfl⟩
  · exact ⟨_, rfl, by omega⟩
  · exact ⟨_, rfl, by omega⟩
  · exact ⟨_, rfl, by omega⟩
  · obtain ⟨i, -, ⟨j, -, rfl⟩ | rfl⟩ := mem_lookupComs hc
    · exact ⟨_, rfl, by omega⟩
    · exact ⟨_, rfl, by omega⟩
  · exact ⟨_, rfl, by omega⟩

/-- **Every point of the proof but `pi` has its pair in the frame**, copied from its slot. -/
theorem point_pair (hp : Plan.of I z = .ok p) {q : ProofPoint} (hq : q ∈ p.protocol.points)
    (hpi : q ≠ .pi) : HasPair p.opening p.opening.msmTerms ("data", ptSlot p q)
      (framePC p.opening) := by
  have hc := consumed_of_plan hp hq
  simp only [Midfall.Gen.consumed, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with ⟨c, ⟨s, hs, hcs⟩, hc⟩ | rfl | rfl
  · obtain ⟨n, i, he⟩ := entry_of_mem hs hcs
    split at hc
    · cases hc
    · -- a commitment
      rename_i c' _
      obtain rfl : q = .com c' := by simpa using hc
      obtain ⟨a, ha, hge⟩ := com_addr hq
      have ha' : comRef p.addresses p.protocol (some c') = .point a := ha
      rw [ha'] at he
      have := (pairs_point _ 0 he).frame
      rw [slot_data hge] at this
      rw [show ptSlot p (.com c') = datIx p a by simp only [ptSlot, ha]]
      exact this
    · -- a limb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      have hj : j < p.opening.numQuotients := List.mem_range.1 hj
      have := (pairs_limb hj _ 0 he).frame
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, -⟩ := mapBases p.layout
      have hl : p.opening.limbMptr = p.layout.quotientLimbBase := rfl
      rw [slot_data (by omega)] at this
      exact this
  · have hs : ptSlot p .fCom = p.opening.ix .fCom := by
      rw [openIx_word]; exact slotIx_word p .fCom
    rw [hs]
    exact fCom_pair p.opening
  · exact absurd rfl hpi

/-! ### The theorem -/

section Points
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {product : Midfall.Yul.PairingProduct}
  {C : Ctx} {env : ExecEnv} {Pc : Precompiles}

/-- **The last multiplication takes every point but `pi`.**

    In words: let the planner accept the key. If the sub-block of the last multiplication ends
    normally with `success` not 0, then `success` was not 0 before; and in the store before it, the
    slot of every commitment, of every limb and of `f_com` held a point of the group.

    Nothing is assumed of the scalars or of the other points in the pairs. The pairs of the key's
    commitments give nothing new. `pi` is not among the pairs. Used by `opening_takes`. -/
theorem finalMsm_takes (hp : Plan.of I z = .ok p) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds g1 c₂ product) (s : ℕ) {V V' : Vars} {σ σ' : Store}
    (h : semL C env (.ordinary Pc) (finalMsmC p s) V σ = .next V' σ') (ht : Truthy V') :
    Truthy V ∧ ∀ q ∈ p.protocol.points, q ≠ .pi → HoldsPt g1 "data" (ptSlot p q) σ := by
  obtain ⟨W, h, hW⟩ := block_next h
  rw [finalMsm_cut, toACodeL_append, toACodeL_append] at h hW
  have hd : "success" ∉ declsL (toACodeL (framePC p.opening) ++
      (toACodeL [flagCallIfPC "success" s (msmIO p.opening)] ++
        toACodeL [.store (p.opening.adr .v) "data" (p.opening.ix .v) (pv "v")])) := by
    rw [declsL_append, declsL_append, List.mem_append, not_or]
    refine ⟨fun hm => frame_quiet p.opening (declsL_sub _ hm), ?_⟩
    simp [toACodeL, PCode.toACode, flagCallIfPC, declsL, decls]
  have tW : Truthy W := ht.of_look (hW _ hd)
  -- cut the run around the call
  obtain ⟨V₁, σ₁, h₁, h⟩ := next_split h
  obtain ⟨V₂, σ₂, h₂, h₃⟩ := next_split h
  have t₂ : Truthy V₂ := Backward.of_unnamed
    (by simp [toACodeL, PCode.toACode, assignsL, ACode.assigns]) _ _ _ _ h₃ tW
  obtain ⟨t₁, out, ho⟩ := flagCallIf_takes s _ h₂ t₂
  refine ⟨Backward.of_unnamed (frame_quiet p.opening) _ _ _ _ h₁ t₁, fun q hq hpi => ?_⟩
  -- the pair of the point, and what the call says of it
  obtain ⟨k, hk, hw⟩ := (point_pair hp hq hpi).words (by simp) h₁
  obtain ⟨Q, hQ⟩ := msm_points hP hH p.opening.msmTerms _ out ho k hk
  refine ⟨Q, fun j hj => ?_⟩
  rw [← hw j hj, ← hQ j hj]
  simp only [msmIO, OpeningSchedule.msmFrame, Nat.zero_add]

end Points

end Midfall.Proofs.Algebra.Stages
