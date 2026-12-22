import Midfall.Proofs.Algebra.Stages.TranscriptVAlgebra

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptVLoops: the loops of `parse_trace`

## Purpose
The Reference reads the trace in loops over the phases, the lookups and the trash arguments. This
file proves for each loop what it reads and what it leaves. Layer: algebra (SPEC §10), part 2, group
V1 of docs/STAGES.md.

## Main definitions
* `lookupComNames`: the names of the helpers and the running sum of one lookup.

## Main statements
* `phases_follow`: **the user phases**: the columns and challenges with their numbers.
* `multiplicities_follow`, `products_follow`, `lookups_follow`, `trash_follow`: the other loops.
* `scatter_named`: values with their numbers, put in their places, are the list by number.
* `lookupsT_eq`: the typed walk of the lookups reads one point for each name.

## Proof strategy
Induction on the list of the loop, with the state of the loop as a parameter; the loops that push
their results by `ReadsN.push`.

## Assumptions
The laws of the point codec. `products_follow`: the degree is at least 3, else Rust panics on a
chunk of no column. `multiplicities_follow`: every lookup can be cut into chunks.

## Not covered
The code of the contract (`Stages/Transcript/`).

## References
Rust `proofs/src/plonk/verifier.rs:105-215`; `Reference/Exec/Verifier.lean` (`parseTrace`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (ProtocolPlan ProofPoint)

/-- The names of the commitments of lookup `l`, which has `n` helpers. -/
def lookupComNames (l n : ℕ) : List CommitSlot :=
  (List.range n).map (CommitSlot.lookupHelper 0 l) ++ [.lookupAcc 0 l]

/-- The plan's commitments of the lookups, lookup by lookup. -/
theorem lookupComs_eq : ∀ (ns : List ℕ) (l : ℕ), ProtocolPlan.lookupComs l ns =
    (ns.mapIdx fun i n => lookupComNames (l + i) n).flatten
  | [], l => rfl
  | n :: ns, l => by
    rw [ProtocolPlan.lookupComs, lookupComs_eq ns (l + 1), List.mapIdx_cons, List.flatten_cons]
    simp [lookupComNames, Nat.add_assoc, Nat.add_comm 1]

/-- The challenges of a phase, from the list of the recorded phases. -/
theorem phaseChallenges_eq {F : Type} (cs : ConstraintSystem F)
    (hs : cs.challengePhase.size = cs.numChallenges) (ph : Phase) :
    (((List.range cs.numChallenges).zip cs.challengePhase.toList).filter fun e =>
      e.2.val == ph.val).map Prod.fst = Midfall.Gen.phaseChallenges cs ph := by
  have h1 : ((List.range cs.numChallenges).zip cs.challengePhase.toList).filter (fun e =>
      e.2.val == ph.val) = ((List.range cs.numChallenges).zip cs.challengePhase.toList).filter
        ((fun i => (cs.challengePhase[i]?.map (·.val)) == some ph.val) ∘ Prod.fst) := by
    refine List.filter_congr fun e he => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    simp at hi
    simp [hi.2]
  rw [h1, ← List.filter_map, List.map_fst_zip (by simp [hs])]
  rfl

/-- `lookupsT` reads one point for each name of `lookupComs`. -/
theorem lookupsT_eq {q : ℕ} [Fact (Nat.Prime q)] {G : Type} (g1 : G1Codec G) :
    ∀ (ns : List ℕ) (l : ℕ),
    (lookupsT g1 ns : SpongeM (Fr q) G (List G)) =
      timesT (pointT g1) (ProtocolPlan.lookupComs l ns).length
  | [], _ => rfl
  | n :: ns, l => by
    rw [ProtocolPlan.lookupComs, List.length_append, List.length_append, List.length_map,
      List.length_range, timesT_add, timesT_add, lookupsT, lookupsT_eq g1 ns (l + 1)]
    simp only [List.length_singleton, timesT_one, bind_assoc, pure_bind]
    exact bind_congr fun hs => bind_congr fun z => bind_congr fun r => by simp

/-- One value for each element of a list. -/
theorem exists_forall₂ {A B : Type} {R : A → B → Prop} : ∀ l : List A, (∀ a ∈ l, ∃ b, R a b) →
    ∃ bs, List.Forall₂ R l bs
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := exists_forall₂ l fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: bs, .cons hb hbs⟩

/-- **Values with their numbers, put in their places.** If every number below `n` occurs in `l`, and
    number `i` has the value `g i`, the result is `g 0, …, g (n - 1)`: no place keeps the
    default. -/
theorem scatter_named {A : Type} {n : ℕ} (d : A) (g : ℕ → A) {l : List ℕ} {vs : List A}
    (hvs : l.map g = vs) (hl : ∀ i < n, i ∈ l) :
    scatterIndexed n d (l.zip vs) = ((List.range n).map g).toArray := by
  subst hvs
  have key : ∀ (l : List ℕ) (acc : List A), acc.length = n →
      ((l.zip (l.map g)).foldl (fun acc e => if e.1 < n then acc.set e.1 e.2 else acc)
        acc).length = n ∧ ∀ i < n, ((l.zip (l.map g)).foldl (fun acc e => if e.1 < n then
          acc.set e.1 e.2 else acc) acc)[i]? = if i ∈ l then some (g i) else acc[i]? := by
    intro l
    induction l with
    | nil => intro acc h; simp [h]
    | cons j l ih =>
      intro acc h
      rw [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (if j < n then acc.set j (g j) else acc) (by split <;> simp [h])
      refine ⟨h1, fun i hi => (h2 i hi).trans ?_⟩
      by_cases hm : i ∈ l
      · simp [hm]
      · by_cases hij : i = j
        · subst hij; simp [hm, hi, h]
        · have : (if j < n then acc.set j (g j) else acc)[i]? = acc[i]? := by
            split
            · exact List.getElem?_set_ne (Ne.symm hij)
            · rfl
          rw [ite_eq_right hm, this]
          exact (ite_eq_right (by simp [hm, hij])).symm
  obtain ⟨h1, h2⟩ := key l (List.replicate n d) List.length_replicate
  unfold scatterIndexed
  refine congrArg List.toArray (List.ext_getElem? fun i => ?_)
  by_cases hi : i < n
  · rw [h2 i hi, ite_eq_left (hl i hi)]; simp [hi]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

section
variable {q : ℕ} [Fact (Nat.Prime q)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ q] [PrimeOrderWith G₂ q] [PrimeOrderWith Gₜ q]
  [Module (ZMod q) (Additive G₁)] [Module (ZMod q) (Additive G₂)]
  [Module (ZMod q) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv q G₁ G₂ Gₜ} {H : Halo2.Hash} {K : (CommitSlot → G₁) → Prop}

/-- **Absorbing the public inputs.** -/
theorem absorb_follows : ∀ l : List (Fr q),
    Follows E H (fun _ _ => True) (forIn l PUnit.unit fun v _ => do
        tmCommon (hashableFr (p := q)) v
        pure (ForInStep.yield PUnit.unit))
      (l.forM fun v => absorbT (frToInputBE v))
  | [] => Follows.pure trivial
  | v :: l => by
    rw [List.forIn_cons, bind_assoc]
    refine Follows.bind (f' := fun _ => l.forM fun v => absorbT (frToInputBE v))
      (Follows.common hashableFr v) fun _ _ _ => ?_
    rw [pure_bind]
    exact absorb_follows l

/-- **The challenges of one phase.** The Reference goes through all challenges and squeezes those
    of the phase; the typed walk squeezes as many. -/
theorem squeezes_follow (c : Phase → Bool) : ∀ (l : List (ℕ × Phase)) (c₀ : List (ℕ × Fr q)),
    Follows E H (fun r ch => ch.length = (l.filter fun e => c e.2).length ∧
        r = c₀ ++ ((l.filter fun e => c e.2).map Prod.fst).zip ch)
      (l.foldlM (fun acc e => if c e.2 = true then do
          let c ← tmSqueezeChallenge (p := q)
          pure (acc ++ [(e.1, c)])
        else pure acc) c₀)
      (timesT (squeezeT H) (l.filter fun e => c e.2).length)
  | [], c₀ => Follows.pure ⟨rfl, by simp⟩
  | e :: l, c₀ => by
    rw [List.foldlM_cons]
    by_cases h : c e.2 = true
    · rw [ite_eq_left h, List.filter_cons, ite_eq_left h, List.length_cons, timesT, bind_assoc]
      refine Follows.bind Follows.squeeze fun x _ hx => ?_
      subst hx
      rw [pure_bind, ← bind_pure (List.foldlM _ _ _)]
      refine Follows.bind (squeezes_follow c l _) fun r ch hr => Follows.pure ?_
      exact ⟨congrArg (· + 1) hr.1, by rw [hr.2]; simp⟩
    · rw [ite_eq_right h, List.filter_cons, ite_eq_right h, pure_bind]
      exact squeezes_follow c l c₀

/-- **The user phases**: for each phase its advice commitments, then its challenges. The Reference
    keeps each value with its number: the numbers are those of the plan, in the plan's order. -/
theorem phases_follow (hc : G1CodecLaws E.g1) (cs : ConstraintSystem (Fr q))
    (hs : cs.challengePhase.size = cs.numChallenges) :
    ∀ (phs : List Phase) (a₀ : List (ℕ × G₁)) (c₀ : List (ℕ × Fr q)),
    Follows E H (fun st r =>
        r.1.length = (phs.map (Schedule.phaseColumns cs)).flatten.length ∧
        r.2.length = (phs.map (Midfall.Gen.phaseChallenges cs)).flatten.length ∧
        st = ([a₀ ++ (phs.map (Schedule.phaseColumns cs)).flatten.zip r.1],
          c₀ ++ (phs.map (Midfall.Gen.phaseChallenges cs)).flatten.zip r.2))
      (phs.foldlM (fun st ph => do
          let x ← tmReadN (hashableG1 E.g1) (Schedule.phaseColumns cs ph).length
          let chals ← ((List.range cs.numChallenges).zip cs.challengePhase.toList).foldlM
            (fun acc e => if (e.2.val == ph.val) = true then do
                let c ← tmSqueezeChallenge (p := q)
                pure (acc ++ [(e.1, c)])
              else pure acc) st.2
          pure (st.1.take 0 ++ [st.1[0]?.getD [] ++
            (Schedule.phaseColumns cs ph).zip x.toList] ++ st.1.drop (0 + 1), chals)) ([a₀], c₀))
      (phasesT E.g1 H (((phs.map (Schedule.phaseColumns cs)).map List.length).zip
        ((phs.map (Midfall.Gen.phaseChallenges cs)).map List.length)))
  | [], a₀, c₀ => Follows.pure ⟨rfl, rfl, by simp⟩
  | ph :: phs, a₀, c₀ => by
    rw [List.foldlM_cons]
    simp only [List.map_cons, List.zip_cons_cons, phasesT, bind_assoc, pure_bind]
    refine Follows.bind ((Follows.point hc).timesLen _) fun _ adv ha => ?_
    obtain ⟨rfl, ha⟩ := ha
    have hl : (Midfall.Gen.phaseChallenges cs ph).length = (((List.range cs.numChallenges).zip
        cs.challengePhase.toList).filter fun e => e.2.val == ph.val).length := by
      rw [← phaseChallenges_eq cs hs, List.length_map]
    rw [hl]
    refine Follows.bind (squeezes_follow (fun p => p.val == ph.val) _ c₀) fun _ ch hch => ?_
    obtain ⟨h1, rfl⟩ := hch
    rw [phaseChallenges_eq cs hs, ← bind_pure (List.foldlM _ _ _)]
    rw [← hl] at h1
    refine Follows.bind (phases_follow hc cs hs phs _ _) fun st r hr => Follows.pure ?_
    obtain ⟨h2, h3, rfl⟩ := hr
    refine ⟨by simp [ha, h2], by simp [h1, h3], ?_⟩
    simp [List.zip_append, ha, h1]

/-- One multiplicity. -/
theorem multiplicity_follows (hc : G1CodecLaws E.g1) (c : LogupChunkedArgument (Fr q)) :
    Follows E H (fun m b => m = ⟨b⟩) (Logup.readMultiplicities c (hashableG1 E.g1))
      (pointT E.g1) := by
  unfold Logup.readMultiplicities
  rw [← bind_pure (pointT E.g1)]
  exact Follows.bind (Follows.point hc) fun m b hm => Follows.pure (by rw [hm])

/-- **The multiplicities**: one point for each lookup. The Reference keeps the chunks of the lookup
    with it; `cs` are the chunks, which exist (`TraceKey.chunks`). -/
theorem multiplicities_follow (hc : G1CodecLaws E.g1) (d : ℕ)
    {ls : List (LogupBatchedArgument (Fr q))} {cs : List (LogupChunkedArgument (Fr q))}
    (h : List.Forall₂ (fun l c => l.chunkByDegree d = .ok c) ls cs) :
    ∀ acc : Array (Logup.CommittedMultiplicities G₁ × LogupChunkedArgument (Fr q)),
    Follows E H (fun r ms => ms.length = cs.length ∧
        r = acc ++ (List.zipWith (fun m c => (⟨m⟩, c)) ms cs).toArray)
      (ls.foldlM (fun acc l => do
        let c ← StateT.lift (l.chunkByDegree d)
        let m ← Logup.readMultiplicities c (hashableG1 E.g1)
        pure (acc.push (m, c))) acc)
      (timesT (pointT E.g1) cs.length) := by
  induction h with
  | nil => exact fun acc => Follows.pure ⟨rfl, by simp⟩
  | cons h1 h ih =>
    intro acc
    rw [List.foldlM_cons, List.length_cons, timesT, bind_assoc]
    refine Follows.lift h1 ?_
    rw [bind_assoc]
    refine Follows.bind (multiplicity_follows hc _) fun m b hm => ?_
    subst hm
    rw [pure_bind, ← bind_pure (List.foldlM _ _ _)]
    refine Follows.bind (ih _) fun r ms hr => Follows.pure ?_
    exact ⟨congrArg (· + 1) hr.1, by rw [hr.2]; simp⟩

/-- **The helpers and the running sum of one lookup.** -/
theorem pointsN_lookup (hc : G1CodecLaws E.g1) (m : Logup.CommittedMultiplicities G₁) (l n : ℕ) :
    ReadsN E H (pointT E.g1) K (lookupComNames l n) (m.readCommitment n (hashableG1 E.g1))
      fun f => { multiplicities := m.multiplicities
                 helperPolys := ((List.range n).map fun j => f (.lookupHelper 0 l j)).toArray
                 accumulator := f (.lookupAcc 0 l) } := by
  unfold Logup.CommittedMultiplicities.readCommitment
  refine (ReadsN.many (.point hc) _ (by simp)).bind fun a => (ReadsN.one (.point hc) _).bindEnd
    fun b => .pure fun f hf => ?_
  obtain ⟨⟨-, rfl⟩, rfl⟩ := hf
  simp [Function.comp_def]

/-- **The permutation products**: one point for each chunk of columns. `h3` keeps the chunks from
    being empty; Rust panics on them. -/
theorem products_follow (hc : G1CodecLaws E.g1) (vk : VerifyingKey (Fr q) G₁)
    (h3 : 3 ≤ vk.csDegree) :
    Follows E H (fun c zs => zs.length = Schedule.permSets vk ∧ c = ⟨zs.toArray⟩)
      (Permutation.readProductCommitments vk.cs.permutation vk.csDegree (hashableG1 E.g1))
      (timesT (pointT E.g1) (Schedule.permSets vk)) := by
  unfold Permutation.readProductCommitments
  dsimp only
  rw [ite_eq_left (by omega), ← bind_pure (timesT _ _)]
  exact Follows.bind ((Follows.point hc).timesLen _) fun a zs h =>
    Follows.pure ⟨h.2, by rw [h.1]⟩

/-- **The helpers and running sums of all lookups.** `es` are the multiplicities with the chunks. -/
theorem lookups_follow (hc : G1CodecLaws E.g1)
    (es : List (Logup.CommittedMultiplicities G₁ × LogupChunkedArgument (Fr q))) :
    ReadsN E H (pointT E.g1) K (ProtocolPlan.lookupComs 0 (es.map fun e => e.2.numChunks))
      ([es.toArray].foldlM (fun acc row => do
        let out ← row.toList.foldlM (fun acc' x => do
          let c ← x.1.readCommitment x.2.numChunks (hashableG1 E.g1)
          pure (acc'.push c)) #[]
        pure (acc.push out)) (#[] : Array (Array (Logup.Committed G₁))))
      fun f => #[(es.mapIdx fun l e =>
        { multiplicities := e.1.multiplicities
          helperPolys := ((List.range e.2.numChunks).map fun j => f (.lookupHelper 0 l j)).toArray
          accumulator := f (.lookupAcc 0 l) }).toArray] := by
  rw [List.foldlM_cons, bind_assoc]
  refine ((ReadsN.push es (F := fun x => x.1.readCommitment x.2.numChunks (hashableG1 E.g1))
    (k := fun i e => lookupComNames i e.2.numChunks) (φ := fun l e f =>
      { multiplicities := e.1.multiplicities
        helperPolys := ((List.range e.2.numChunks).map fun j => f (.lookupHelper 0 l j)).toArray
        accumulator := f (.lookupAcc 0 l) })
    (fun l e _ => pointsN_lookup hc e.1 l e.2.numChunks) (foldlM_push _ es #[])).bindEnd
      fun a => .pure fun f hf => ?_).imp ?_ fun _ _ => rfl
  · rw [hf.2]; rfl
  · rw [lookupComs_eq]
    exact congrArg List.flatten (List.ext_getElem (by simp) fun i _ _ => by simp)

/-- **The trash commitments.** -/
theorem trash_follow (hc : G1CodecLaws E.g1) {F : Type} (ts : List (TrashArgument F)) :
    ReadsN E H (pointT E.g1) K ((List.range ts.length).map (CommitSlot.trash 0))
      (ts.foldlM (fun acc t => do
        let c ← Trash.readCommitted t (hashableG1 E.g1)
        pure (acc.push c)) (#[] : Array (Trash.Committed G₁)))
      fun f => ((List.range ts.length).map fun i => ⟨f (.trash 0 i)⟩).toArray := by
  refine (ReadsN.push ts (F := fun t => Trash.readCommitted t (hashableG1 E.g1))
    (k := fun i _ => [.trash 0 i]) (φ := fun i _ f => ⟨f (.trash 0 i)⟩)
    (fun i t _ => (ReadsN.one (.point hc) _).bindEnd fun a => .pure fun f hf => by rw [hf.2])
      (foldlM_push _ ts #[])).imp (flatten_mapIdx ts _) fun f _ => ?_
  exact congrArg List.toArray (List.ext_getElem (by simp) fun i _ _ => by simp)

end

end Midfall.Proofs.Algebra.Stages
