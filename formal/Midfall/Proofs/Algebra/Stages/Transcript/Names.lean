import Midfall.Proofs.Algebra.Stages.Transcript.Shape
import Midfall.Proofs.Planned

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Names: what the parts left, by name

## Purpose
The parts of the section leave lists of points, section by section (`BodyAt`, `OpenAt`). The later
sections ask for a commitment by its name: `comRef` gives its address, and its position in
`ProtocolPlan.points` gives the point (`RepReads`). This file proves that the two agree.
Layer: algebra (SPEC §10), part 1.

## Main definitions
* `named l g c`: the point of the name `c`, when `l` are the names of the points `g`.

## Main statements
* `named_left`, `named_right`: the name in a concatenation.
* `idxOf_lookupNames`: the position of a lookup's points.
* `ptsNamed_of`: the points of a proof by name (`PtsNamed`), from the lengths of the sections.
* `repReads_of_parts`: **by name**.

## Proof strategy
The names of the plan are a concatenation of lists with different constructors, so the position of a
name is its position in its own list, behind the lists before. For the lookups the position is the
number of helpers and running sums before.

## Assumptions
None. No condition on the key: if a name were twice in `points`, `idxOf` and `comRef` would both
take the first.

## Not covered
The evaluations by name: their position is in the statement of `RepReads`.

## References
`Midfall/Gen/Plan/ProofLayout.lean` (`comRef`); `Midfall/Gen/Plan/Protocol.lean` (`points`); Rust
`proofs/solidity-verifier/src/lowering/encoding/mod.rs:362-404`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir
open Midfall.Gen (Plan ProtocolPlan ProofPoint)

/-! ### Positions of names -/

section Named
variable {G : Type} [One G]

/-- The point with the name `c`, when `l` are the names of the points `g`. -/
def named (l : List ProofPoint) (g : List G) (c : ProofPoint) : G := g.getD (l.idxOf c) 1

/-- A name of the first list. -/
theorem named_left {l l' : List ProofPoint} {g : List G} (g' : List G) {c : ProofPoint}
    (hl : l.length = g.length) (h : c ∈ l) : named (l ++ l') (g ++ g') c = named l g c := by
  unfold named
  rw [List.idxOf_append_of_mem h, List.getD_append _ _ _ _ (by
    rw [← hl]; exact List.idxOf_lt_length_of_mem h)]

/-- A name that is not in the first list. -/
theorem named_right {l l' : List ProofPoint} {g g' : List G} {c : ProofPoint}
    (hl : l.length = g.length) (h : c ∉ l) : named (l ++ l') (g ++ g') c = named l' g' c := by
  unfold named
  rw [List.idxOf_append_of_notMem h, List.getD_append_right _ _ _ _ (by omega)]
  congr 1
  omega

/-- The position of a name made by an injective constructor. -/
theorem idxOf_map_inj {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (a : α) : ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
      rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, idxOf_map_inj hf a l]
      by_cases h : b = a
      · subst h; simp
      · have h' : f b ≠ f a := fun e => h (hf e)
        simp [h, h']

/-- The position of `i` in the numbers below `n`. -/
theorem idxOf_range {n i : ℕ} (h : i < n) : (List.range n).idxOf i = i := by
  have := List.nodup_range.idxOf_getElem i (by rw [List.length_range]; exact h)
  rwa [List.getElem_range] at this

/-- The point of the `i`-th name of a numbered kind. -/
theorem named_range {f : ℕ → ProofPoint} (hf : Function.Injective f) {n i : ℕ} (h : i < n)
    (g : List G) : named ((List.range n).map f) g (f i) = g.getD i 1 := by
  rw [named, idxOf_map_inj hf, idxOf_range h]

/-! ### The names of the lookups -/

/-- The names of the lookups' points, from lookup number `m` on. -/
def lookupNames (m : ℕ) (ns : List ℕ) : List ProofPoint := (ProtocolPlan.lookupComs m ns).map .com

/-- The names of the first lookup, in front of the others. -/
theorem lookupNames_cons (m n : ℕ) (ns : List ℕ) : lookupNames m (n :: ns) =
    (List.range n).map (fun j => .com (.lookupHelper 0 m j)) ++ .com (.lookupAcc 0 m) ::
      lookupNames (m + 1) ns := by
  simp [lookupNames, ProtocolPlan.lookupComs]

/-- One name for each point of the lookups. -/
theorem lookupNames_length : ∀ (m : ℕ) (ns : List ℕ),
    (lookupNames m ns).length = ns.sum + ns.length
  | _, [] => rfl
  | m, n :: ns => by
      rw [lookupNames_cons, List.length_append, List.length_cons, lookupNames_length (m + 1) ns]
      simp only [List.length_map, List.length_range, List.sum_cons, List.length_cons]
      omega

/-- **The position of a lookup's points**: behind the helpers and running sums of the lookups
    before. -/
theorem idxOf_lookupNames : ∀ (ns : List ℕ) (m i : ℕ), i < ns.length →
    (∀ j < ns.getD i 0, (lookupNames m ns).idxOf (.com (.lookupHelper 0 (m + i) j)) =
      (ns.take i).sum + i + j) ∧
    (lookupNames m ns).idxOf (.com (.lookupAcc 0 (m + i))) = (ns.take (i + 1)).sum + i
  | [], m, i, h => by simp at h
  | n :: ns, m, 0, _ => by
      have hf : Function.Injective fun j => ProofPoint.com (.lookupHelper 0 m j) := fun a b h => by
        simpa using h
      rw [lookupNames_cons]
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj : j < n := hj
        have hm : ProofPoint.com (.lookupHelper 0 m j) ∈ (List.range n).map fun j =>
            ProofPoint.com (.lookupHelper 0 m j) := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
        exact (List.idxOf_append_of_mem hm).trans
          ((idxOf_map_inj hf j _).trans ((idxOf_range hj).trans (by simp)))
      · rw [List.idxOf_append_of_notMem (by simp)]
        simp
  | n :: ns, m, i + 1, h => by
      obtain ⟨h1, h2⟩ := idxOf_lookupNames ns (m + 1) i (by simpa using h)
      have e : m + (i + 1) = m + 1 + i := by omega
      rw [lookupNames_cons, e]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [List.idxOf_append_of_notMem (by simp; omega), List.idxOf_cons_ne _ (by simp),
          h1 j hj]
        simp only [List.length_map, List.length_range, List.take_succ_cons, List.sum_cons]
        omega
      · rw [List.idxOf_append_of_notMem (by simp), List.idxOf_cons_ne _ (by simp; omega), h2]
        simp only [List.length_map, List.length_range, List.take_succ_cons, List.sum_cons]
        omega

/-- Every name in the list of the lookups is that of a helper or of a running sum. -/
theorem notMem_lookupNames {m : ℕ} {ns : List ℕ} {c : ProofPoint}
    (h : ∀ i j, c ≠ .com (.lookupHelper 0 i j)) (h' : ∀ i, c ≠ .com (.lookupAcc 0 i)) :
    c ∉ lookupNames m ns := by
  intro hm
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
  obtain ⟨i, _, ⟨j, _, rfl⟩ | rfl⟩ := mem_lookupComs hs
  · exact h _ _ rfl
  · exact h' _ rfl

/-! ### The names of the plan -/

/-- **The names of the plan's points, section by section.** -/
theorem points_eq (P : ProtocolPlan) : P.points =
    P.advicePhases.flatten.map (fun c => .com (.advice 0 c)) ++
    ((List.range P.helpers.length).map (fun i => .com (.lookupM 0 i)) ++
    ((List.range P.permSets).map (fun i => .com (.permProduct 0 i)) ++
    (lookupNames 0 P.helpers ++ ((List.range P.trash).map (fun i => .com (.trash 0 i)) ++
    ((List.range P.limbs).map .limb ++ [.fCom, .pi]))))) := by
  simp [ProtocolPlan.points, ProtocolPlan.commitments, lookupNames, Function.comp_def]

/-- **The points by name**, when the points are the sections `adv` to `limbs` and the two points of
    the opening argument, and each section has the length that the plan says. -/
structure PtsNamed (P : ProtocolPlan) (g : List G) (adv ms zs lk ts limbs : List G) (f Q : G) :
    Prop where
  /-- The advice commitments, in the order of the phases. -/
  advice : ∀ c ∈ P.advicePhases.flatten, named P.points g (.com (.advice 0 c)) =
    adv.getD (P.advicePhases.flatten.idxOf c) 1
  /-- The multiplicities. -/
  lookupM : ∀ i < P.helpers.length, named P.points g (.com (.lookupM 0 i)) = ms.getD i 1
  /-- The permutation products. -/
  perm : ∀ i < P.permSets, named P.points g (.com (.permProduct 0 i)) = zs.getD i 1
  /-- The helpers. -/
  helper : ∀ i < P.helpers.length, ∀ j < P.helpers.getD i 0,
    named P.points g (.com (.lookupHelper 0 i j)) = lk.getD ((P.helpers.take i).sum + i + j) 1
  /-- The running sums. -/
  acc : ∀ i < P.helpers.length,
    named P.points g (.com (.lookupAcc 0 i)) = lk.getD ((P.helpers.take (i + 1)).sum + i) 1
  /-- The trash commitments. -/
  trash : ∀ i < P.trash, named P.points g (.com (.trash 0 i)) = ts.getD i 1
  /-- The limbs. -/
  limb : ∀ i < P.limbs, named P.points g (.limb i) = limbs.getD i 1
  /-- `f_com`. -/
  fCom : named P.points g .fCom = f
  /-- `pi`. -/
  pi : named P.points g .pi = Q

/-- Every list of points that is made of sections of the plan's lengths is named so. Used by
    `repReads_of_parts`. -/
theorem ptsNamed_of (P : ProtocolPlan) {g adv ms zs lk ts limbs : List G} {f Q : G}
    (hg : g = adv ++ ms ++ zs ++ lk ++ ts ++ limbs ++ [f, Q])
    (l1 : adv.length = P.advicePhases.flatten.length) (l2 : ms.length = P.helpers.length)
    (l3 : zs.length = P.permSets) (l4 : lk.length = P.helpers.sum + P.helpers.length)
    (l5 : ts.length = P.trash) (l6 : limbs.length = P.limbs) :
    PtsNamed P g adv ms zs lk ts limbs f Q := by
  subst hg
  simp only [List.append_assoc]
  have e1 : (P.advicePhases.flatten.map fun c => ProofPoint.com (.advice 0 c)).length =
    adv.length := by rw [List.length_map, l1]
  have e2 : ((List.range P.helpers.length).map fun i => ProofPoint.com (.lookupM 0 i)).length =
    ms.length := by rw [List.length_map, List.length_range, l2]
  have e3 : ((List.range P.permSets).map fun i => ProofPoint.com (.permProduct 0 i)).length =
    zs.length := by rw [List.length_map, List.length_range, l3]
  have e4 : (lookupNames 0 P.helpers).length = lk.length := by rw [lookupNames_length, l4]
  have e5 : ((List.range P.trash).map fun i => ProofPoint.com (.trash 0 i)).length =
    ts.length := by rw [List.length_map, List.length_range, l5]
  have e6 : ((List.range P.limbs).map ProofPoint.limb).length = limbs.length := by
    rw [List.length_map, List.length_range, l6]
  refine ⟨fun c hc => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩ <;> rw [points_eq]
  · rw [named_left _ e1 (List.mem_map.mpr ⟨c, hc, rfl⟩), named,
      idxOf_map_inj (f := fun c => ProofPoint.com (.advice 0 c)) (fun a b h => by simpa using h)]
  · rw [named_right e1 (by simp),
      named_left _ e2 (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)]
    exact named_range (f := fun i => ProofPoint.com (.lookupM 0 i)) (fun a b h => by simpa using h)
      hi ms
  · rw [named_right e1 (by simp), named_right e2 (by simp),
      named_left _ e3 (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)]
    exact named_range (f := fun i => ProofPoint.com (.permProduct 0 i))
      (fun a b h => by simpa using h) hi zs
  · have h := (idxOf_lookupNames P.helpers 0 i hi).1 j hj
    rw [Nat.zero_add] at h
    rw [named_right e1 (by simp), named_right e2 (by simp), named_right e3 (by simp),
      named_left _ e4 (List.idxOf_lt_length_iff.mp (by
        rw [h, lookupNames_length]
        have := take_sum_le P.helpers i hi
        omega)), named, h]
  · have h := (idxOf_lookupNames P.helpers 0 i hi).2
    rw [Nat.zero_add] at h
    rw [named_right e1 (by simp), named_right e2 (by simp), named_right e3 (by simp),
      named_left _ e4 (List.idxOf_lt_length_iff.mp (by
        rw [h, lookupNames_length]
        have h1 := take_sum_le P.helpers i hi
        have h2 : (P.helpers.take (i + 1)).sum = (P.helpers.take i).sum + P.helpers.getD i 0 := by
          rw [List.take_add_one, List.sum_append, List.getD_eq_getElem?_getD]
          cases P.helpers[i]? <;> simp
        omega)), named, h]
  all_goals
    rw [named_right e1 (by simp), named_right e2 (by simp), named_right e3 (by simp),
      named_right e4 (notMem_lookupNames (by simp) (by simp))]
  · rw [named_left _ e5 (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)]
    exact named_range (f := fun i => ProofPoint.com (.trash 0 i)) (fun a b h => by simpa using h)
      hi ts
  · rw [named_right e5 (by simp),
      named_left _ e6 (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)]
    exact named_range (f := ProofPoint.limb) (fun a b h => by simpa using h) hi limbs
  · rw [named_right e5 (by simp), named_right e6 (by simp)]
    rfl
  · rw [named_right e5 (by simp), named_right e6 (by simp)]
    rfl

end Named

/-! ### By name -/

/-- The word of `data` of the `n`-th point after an address of the region. -/
theorem datIx_point (p : Plan) {a : ℕ} (n : ℕ) (h : p.layout.challengeMptr ≤ a) :
    datIx p (a + Midfall.Gen.g1Bytes * n) = datIx p a + 4 * n := by
  show (a + 128 * n - p.layout.challengeMptr) / 32 = (a - p.layout.challengeMptr) / 32 + 4 * n
  omega

section ByName
variable {G : Type} [Group G] {g1 : G1Codec G} {env : ExecEnv} {p : Plan}

omit [Group G] in
/-- The same point under another name. -/
theorem RepPt.of_eq {reg : RegionName} {i : ℕ} {Q Q' : G} {σ : Store} (h : RepPt g1 reg i Q σ)
    (e : Q' = Q) : RepPt g1 reg i Q' σ := e ▸ h

/-- The evaluations at `x3` start one point and themselves before the end of the proof. -/
theorem qEvals_ptr (p : Plan) : p.transcript.numInstanceCptr - 128 -
    32 * p.transcript.numPointSets = p.layout.qEvalsCptr := by
  have h1 : p.transcript.numInstanceCptr = Midfall.Gen.proofCptr +
    (128 * (p.layout.commitmentG1s + 2) + 32 * (p.layout.numEvals + p.layout.numPointSets)) := rfl
  have h2 : p.layout.qEvalsCptr = Midfall.Gen.proofCptr + 128 * p.layout.commitmentG1s +
    32 * p.layout.numEvals + 128 := rfl
  have h3 : p.transcript.numPointSets = p.layout.numPointSets := rfl
  omega

/-- The section and the memory map have the same bases, when the phases fit: then they count the
    same advice commitments. -/
theorem transcript_bases {p : Plan} (hp : PhasesFit p) :
    p.transcript.lookupMBase = p.layout.lookupMBase ∧
    p.transcript.permZBase = p.layout.permZBase ∧
    p.transcript.lookupHelperBase = p.layout.lookupHelperBase ∧
    p.transcript.lookupZBase = p.layout.lookupZBase ∧
    p.transcript.trashcanBase = p.layout.trashcanBase ∧
    p.transcript.quotientBase = p.layout.quotientLimbBase := by
  have h : p.transcript.lookupMBase = p.layout.lookupMBase :=
    congrArg (p.layout.commsBase + 128 * ·) ((transcript_advices hp).trans List.length_flatten)
  have h2 : p.transcript.permZBase = p.layout.permZBase := congrArg (· + 128 * _) h
  have h3 : p.transcript.lookupHelperBase = p.layout.lookupHelperBase :=
    congrArg (· + 128 * _) h2
  have h4 : p.transcript.lookupZBase = p.layout.lookupZBase := congrArg (· + 128 * _) h3
  have h5 : p.transcript.trashcanBase = p.layout.trashcanBase := congrArg (· + 128 * _) h4
  exact ⟨h, h2, h3, h4, h5, congrArg (· + 128 * _) h5⟩

/-- **By name.** What the parts leave section by section is what `RepReads` says by name: `comRef`
    gives a commitment the address of its section, and `ProtocolPlan.points` the position in the
    reading order. Used by `transcript_refines`. -/
theorem repReads_of_parts (hp : PhasesFit p) (a : FirstReads (Fr r) G) (b : OpenReads (Fr r) G)
    (σ : Store) (ha : BodyAt g1 p.transcript a σ) (hb : OpenAt g1 env p.transcript b σ) :
    RepReads g1 env p (.ofParts a b) σ := by
  obtain ⟨t, limbs, ⟨adv, ms, zs, lk, ts, et, l1, l2, l3, l4, l5, l6, p1, p2, p3, p4, p5, w1, w2⟩,
    ea, l7, l8, p6, hx, w3⟩ := ha
  obtain ⟨w4, pf, pp, l9, q1, q2⟩ := hb
  have hs := shape_of p
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := transcript_bases hp
  rw [b1] at p2; rw [b2] at p3; rw [b3, b4] at p4; rw [b5] at p5; rw [b6] at p6
  have hn := ptsNamed_of p.protocol (g := (Reads.ofParts a b).pts) (adv := adv) (ms := ms)
    (zs := zs) (lk := lk) (ts := ts) (limbs := limbs) (f := b.fCom) (Q := b.pi)
    (by rw [← et]; exact congrArg (·.pts ++ [b.fCom, b.pi]) ea)
    (l1.trans (transcript_advices hp)) l2 l3 l4 l5 l7
  -- every base is after `CHALLENGE_MPTR`
  have hb0 : p.layout.challengeMptr ≤ p.layout.commsBase := by
    show _ ≤ p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * 220 +
      32 * p.layout.numEvals
    omega
  have hb1 : p.layout.commsBase ≤ p.layout.lookupMBase := Nat.le_add_right _ _
  have hb2 : p.layout.lookupMBase ≤ p.layout.permZBase := Nat.le_add_right _ _
  have hb3 : p.layout.permZBase ≤ p.layout.lookupHelperBase := Nat.le_add_right _ _
  have hb4 : p.layout.lookupHelperBase ≤ p.layout.lookupZBase := Nat.le_add_right _ _
  have hb5 : p.layout.lookupZBase ≤ p.layout.trashcanBase := Nat.le_add_right _ _
  have hb6 : p.layout.trashcanBase ≤ p.layout.quotientLimbBase := Nat.le_add_right _ _
  -- the word of a slot
  have hw : ∀ (s : Midfall.Gen.ThetaSlot) (k : ℕ), s.word = k → slotIx p s =
      p.transcript.chIdx k := fun s k h => by rw [slotIx_word, hs.ch, h]
  have hc : ∀ i, p.transcript.chIdx i = p.transcript.chIdx 0 + i := fun i => by
    rw [hs.ch, hs.ch]; omega
  have hc6 : ∀ i, p.transcript.chIdx (6 + i) = p.transcript.chIdx 6 + i := fun i => by
    rw [hs.ch, hs.ch]; omega
  have user : a.user = t.user := congrArg (·.user) ea
  exact
    { coms := by
        intro c hc x hx
        simp only [ProtocolPlan.commitments, List.mem_append, List.mem_map, List.mem_range] at hc
        rcases hc with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | h) | ⟨i, hi, rfl⟩
        · cases hx
          rw [datIx_point p _ hb0]
          exact (p1 _ (by
            rw [l1, transcript_advices hp]
            exact List.idxOf_lt_length_of_mem hi)).of_eq (hn.advice i hi)
        · cases hx
          rw [datIx_point p _ (by omega)]
          exact (p2 _ (by rw [l2]; exact hi)).of_eq (hn.lookupM i hi)
        · cases hx
          rw [datIx_point p _ (by omega)]
          exact (p3 _ (by rw [l3]; exact hi)).of_eq (hn.perm i hi)
        · obtain ⟨i, hi, ⟨j, hj, rfl⟩ | rfl⟩ := mem_lookupComs h
          · rw [Nat.zero_add] at hx ⊢
            cases hx
            rw [datIx_point p _ (by omega)]
            exact ((p4 i hi).1 j hj).of_eq (hn.helper i hi j hj)
          · rw [Nat.zero_add] at hx ⊢
            cases hx
            rw [datIx_point p _ (by omega)]
            exact ((p4 i hi).2).of_eq (hn.acc i hi)
        · cases hx
          rw [datIx_point p _ (by omega)]
          exact (p5 _ (by rw [l5]; exact hi)).of_eq (hn.trash i hi)
      limbs := fun i hi => by
        rw [datIx_point p _ (by omega)]
        exact (p6 _ (by rw [l7]; exact hi)).of_eq (hn.limb i hi)
      fCom := pf.of_eq hn.fCom
      pi := pp.of_eq hn.pi
      evals := fun i hi => by
        have h : datIx p (p.evalPtr i) = p.transcript.dIx p.transcript.reversedEvalsMptr + i := by
          rw [hs.evals]
          show (p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * 220 + 32 * i -
            p.layout.challengeMptr) / 32 = _
          omega
        rw [h]
        exact w3 i (by rw [l8]; exact hi)
      user := fun i hi => by
        have := w1 i (by rw [l6, transcript_challenges hp]; exact hi)
        rw [Nat.zero_add] at this
        exact this.trans (by rw [← user]; rfl)
      theta := by rw [hw .theta 0 rfl]; exact (w2 0 (by simp)).trans (congrArg (wd ·.theta) ea).symm
      beta := by
        rw [hw .beta 1 rfl, hc 1]; exact (w2 1 (by simp)).trans (congrArg (wd ·.beta) ea).symm
      gamma := by
        rw [hw .gamma 2 rfl, hc 2]; exact (w2 2 (by simp)).trans (congrArg (wd ·.gamma) ea).symm
      trash := by
        rw [hw .trash 3 rfl, hc 3]; exact (w2 3 (by simp)).trans (congrArg (wd ·.trash) ea).symm
      y := by rw [hw .y 4 rfl, hc 4]; exact (w2 4 (by simp)).trans (congrArg (wd ·.y) ea).symm
      x := by rw [hw .x 5 rfl]; exact hx
      x1 := by rw [hw .x1 6 rfl]; exact w4 0 (by simp)
      x2 := by rw [hw .x2 7 rfl, hc6 1]; exact w4 1 (by simp)
      x3 := by rw [hw .x3 8 rfl, hc6 2]; exact w4 2 (by simp)
      x4 := by rw [hw .x4 9 rfl, hc6 3]; exact w4 3 (by simp)
      qCptr := q1.trans (congrArg _ (qEvals_ptr p))
      qEvals := fun i hi => by
        rw [← qEvals_ptr p]
        exact q2 i (by rw [l9]; exact hi) }

end ByName

end Midfall.Proofs.Algebra.Stages
