import Midfall.Proofs.Algebra.Stages.Opening.MsmFrame

/-!
# Midfall.Proofs.Algebra.Stages.Opening.MsmWrite: the code writes the pairs of the multiplication

## Purpose
All pairs of the last multiplication: those of the linearized commitment, of any commitment, of the
list of commitments, and the pair of `f_com`. Layer: algebra (SPEC §10), part 1, group W6 of
docs/STAGES.md.

## Main definitions
* `limbSc`, `limbPairs`, `selPairs`: the pairs of the linearized commitment, in the code's two
  parts.
* `LinInv`: **the state while they are written.**

## Main statements
* `limb_step`, `selector_step`: one limb, one selector. `linearized_sem`: the linearized commitment.
* `slot_kinds`, `entry_sem`: one commitment. `entries_sem`: **a list of commitments**, with the
  number of the next pair.
* `msmPairs_sem`: **the code writes `msmPairsT`.**

## Proof strategy
Induction over the entries. The code's counter `k` is the number of pairs before
(`comPairsT_length`). In the linearized commitment, `semL_up` for the limbs, whose scalar is
multiplied by `x^(n-1)` from one to the next except after the last, and again for the selectors.

## Assumptions
`OpenShape.wf`: there is a point set, so the last power of `x4` has been declared.

## Not covered
The call on the frame: FinalMsm.lean.

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:1604-1662`;
`Midfall/Ir/Blocks/Opening/FinalMsm.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan PointSet comRef)

section
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  {C : Ctx} {env : ExecEnv} {ω : Oracle} {g1 : G1Codec G} {p : Plan}
  {vk : VerifyingKey (Fr r) G} {a : OpenArg G} {V : Vars}

/-! ### The linearized commitment -/

/-- The scalar of limb `j`. -/
def limbSc (a : OpenArg G) (sc : Fr r) (j : ℕ) : Fr r := sc * (a.2.2.2 * a.2.2.1 ^ j)

/-- The pairs of the limbs before limb `j`. -/
def limbPairs (p : Plan) (a : OpenArg G) (sc : Fr r) (j : ℕ) : List (G × Fr r) :=
  (List.range j).map fun j => (a.1.ptNamed p.protocol (.limb j), limbSc a sc j)

/-- The pairs of the simple selectors before selector `j`. -/
def selPairs (p : Plan) (vk : VerifyingKey (Fr r) G) (a : OpenArg G) (sc : Fr r) (j : ℕ) :
    List (G × Fr r) :=
  (List.range j).map fun j => (vk.fixedCommitments.getD (p.protocol.selectors.getD j 0) 1,
    sc * a.2.1.buckets.getD j 0)

/-- **The state while the pairs of the linearized commitment are written**: `ps` are the pairs so
    far, from pair `k` on; the block's variables are named after commitments; the commitment's
    scalar `sc` is in `lin_query_scalar_k`, and that of limb `j`, the next one, in
    `lin_cur_scalar_k` if there is a limb `j`. -/
def LinInv (g1 : G1Codec G) (p : Plan) (a : OpenArg G) (k : ℕ) (sc : Fr r) (V : Vars) (σ : Store)
    (j : ℕ) (ps : List (G × Fr r)) (V' : Vars) (τ : Store) : Prop :=
  ∃ A, V' = A ++ V ∧ LinVars A ∧ Holds A (OpeningSchedule.linQ k) sc ∧
    (j < p.protocol.limbs → Holds A (OpeningSchedule.linC k) (limbSc a sc j)) ∧
    PairsOut g1 k ps σ τ

/-- **One limb**: its pair, and the scalar of the next limb if there is one. -/
theorem limb_step (hV : MsmVars p a V) {σ : Store} (hσ : MsmSlots g1 p vk a σ) (k : ℕ) (sc : Fr r)
    {j : ℕ} (hj : j < p.protocol.limbs) (V' : Vars) (τ : Store)
    (h : LinInv g1 p a k sc V σ j (limbPairs p a sc j) V' τ) :
    ∃ V'' τ', semL C env ω (toACodeL (p.opening.limbPC p.opening.msmFrame k j)) V' τ =
        .next V'' τ' ∧ LinInv g1 p a k sc V σ (j + 1) (limbPairs p a sc (j + 1)) V'' τ' := by
  obtain ⟨A, rfl, hA, hq, hc, ho⟩ := h
  have hc := hc hj
  have hτ := hσ.keep fun reg i hr => ho.other hr i
  obtain ⟨τ', e₁, o₁⟩ := pair_sem (C := C) (env := env) (ω := ω) p.opening (A ++ V) (k := k + j)
    (src := padd (pn "QUOTIENT_LIMB_COMMS_MPTR_BASE" p.opening.limbMptr) (pm (128 * j)))
    (e := pv (OpeningSchedule.linC k)) (hτ.coms.limbs j hj) fun _ _ => .var (hc.own V)
  have o₂ : PairsOut g1 k (limbPairs p a sc (j + 1)) σ τ' := by
    have := ho.append (qs := [(_, limbSc a sc j)]) (by
      rw [show (limbPairs p a sc j).length = j by simp [limbPairs]]; exact o₁)
    rwa [limbPairs, List.range_succ, List.map_append]
  unfold OpeningSchedule.limbPC
  rw [toACodeL_append, semL_append_next _ e₁]
  have hn : p.opening.numQuotients = p.protocol.limbs := rfl
  by_cases hlast : j + 1 = p.protocol.limbs
  · -- the last limb: no step
    rw [hn, ite_eq_left hlast]
    exact ⟨A ++ V, τ', rfl, A, rfl, hA, hq, fun h => absurd h (by omega), o₂⟩
  · rw [hn, ite_eq_right hlast]
    have hV' := hV.own hA
    have hv : Ev env (A ++ V) τ' (pmulmod (pv (OpeningSchedule.linC k)) (pv "lin_x_split") (pv "r"))
        (limbSc a sc (j + 1)) := by
      have := Ev.mul (env := env) (σ := τ') hV'.mod (.var (hc.own V)) (.var hV'.split)
      rwa [show limbSc a sc j * a.2.2.1 = limbSc a sc (j + 1) by unfold limbSc; ring] at this
    exact ⟨_, τ', Runs.assign (C := C) (ω := ω) hc hv, _, rfl, hA.vset _ _,
      hq.keep (grows_assign _ _ _) (linQ_ne_linC k k), fun _ => hc.set _, o₂⟩

/-- **One selector**: its pair, with the bucket in the scalar. -/
theorem selector_step (hV : MsmVars p a V) {σ : Store} (hσ : MsmSlots g1 p vk a σ) (k : ℕ)
    (sc : Fr r) {j : ℕ} (hj : j < p.protocol.selectors.length) (V' : Vars) (τ : Store)
    (h : LinInv g1 p a k sc V σ p.protocol.limbs
      (limbPairs p a sc p.protocol.limbs ++ selPairs p vk a sc j) V' τ) :
    ∃ V'' τ', semL C env ω (toACodeL (p.opening.selectorPC p.opening.msmFrame k j
          (p.fixedCom (p.protocol.selectors.getD j 0)))) V' τ = .next V'' τ' ∧
      LinInv g1 p a k sc V σ p.protocol.limbs
        (limbPairs p a sc p.protocol.limbs ++ selPairs p vk a sc (j + 1)) V'' τ' := by
  obtain ⟨A, rfl, hA, hq, hc, ho⟩ := h
  have hτ := hσ.keep fun reg i hr => ho.other hr i
  have hm : p.protocol.selectors.getD j 0 ∈ p.protocol.selectors := by
    rw [getD_lt _ _ hj]; exact List.getElem_mem hj
  obtain ⟨τ', e₁, o₁⟩ := pair_sem (C := C) (env := env) (ω := ω) p.opening (A ++ V)
    (k := k + p.opening.numQuotients + j)
    (src := ph (p.fixedCom (p.protocol.selectors.getD j 0)))
    (e := pmulmod (pv (OpeningSchedule.linQ k)) (.load (padd (pn "SELECTOR_ACC_MPTR"
      p.opening.selMptr) (pm (32 * j))) "sel" j) (pv "r")) (s := sc * a.2.1.buckets.getD j 0)
    (hτ.coms.selectors _ hm) fun τ' hτ' => .mul (hV.own hA).mod (.var (hq.own V))
      ((hτ' _ _ (by simp)).trans (hτ.buckets j hj))
  refine ⟨A ++ V, τ', e₁, A, rfl, hA, hq, hc, ?_⟩
  have hl : (limbPairs p a sc p.protocol.limbs ++ selPairs p vk a sc j).length =
      p.opening.numQuotients + j := by simp [limbPairs, selPairs, Midfall.Gen.Plan.opening]
  have := ho.append (qs := [(_, sc * a.2.1.buckets.getD j 0)]) (by
    rw [hl, ← Nat.add_assoc]; exact o₁)
  rwa [List.append_assoc, show selPairs p vk a sc j ++ [(vk.fixedCommitments.getD
    (p.protocol.selectors.getD j 0) 1, sc * a.2.1.buckets.getD j 0)] = selPairs p vk a sc (j + 1) by
      rw [selPairs, selPairs, List.range_succ, List.map_append]; rfl] at this

/-- The pairs of the linearized commitment, in the two parts of the code. -/
theorem comPairsT_none (sc : Fr r) : comPairsT p vk a sc none =
    limbPairs p a sc p.protocol.limbs ++ selPairs p vk a sc p.protocol.selectors.length := by
  rw [comPairsT, zipIdx_map_range _ 0]
  rfl

/-- **The linearized commitment** (`linearizedPC`): one pair for each limb of the quotient and one
    for each simple selector. -/
theorem linearized_sem (hV : MsmVars p a V) {σ : Store} (hσ : MsmSlots g1 p vk a σ) (k : ℕ)
    {e : PExpr} {sc : Fr r} {A : Vars} (hA : LinVars A) (he : Ev env (A ++ V) σ e sc) :
    ∃ A' σ', semL C env ω (toACodeL (p.opening.linearizedPC p.opening.msmFrame k e)) (A ++ V) σ =
        .next (A' ++ V) σ' ∧ LinVars A' ∧ PairsOut g1 k (comPairsT p vk a sc none) σ σ' := by
  -- the two scalars
  set A₁ : Vars := (OpeningSchedule.linC k, wd (sc * a.2.2.2)) ::
    (OpeningSchedule.linQ k, wd sc) :: A with hA₁
  have hq₁ : LinVars ((OpeningSchedule.linQ k, wd sc) :: A) := fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨k, .inl rfl⟩
    · exact hA b hb
  have h₁ : LinVars A₁ := fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨k, .inr rfl⟩
    · exact hq₁ b hb
  have r₁ : semL C env ω (toACodeL [.letE (OpeningSchedule.linQ k) e, .letE (OpeningSchedule.linC k)
      (pmulmod (pv (OpeningSchedule.linQ k)) (pv "lin_one_minus_x_n") (pv "r"))]) (A ++ V) σ =
        .next (A₁ ++ V) σ :=
    Runs.append (C := C) (ω := ω) (Runs.let he) (Runs.let (.mul (hV.own hq₁).mod
      (.var ((Holds.new A _ sc).own V)) (.var (hV.own hq₁).oneMinus)))
  -- the limbs, then the selectors
  obtain ⟨V₂, σ₂, r₂, i₂⟩ := semL_up (C := C) (env := env) (ω := ω)
    (fun j => toACodeL (p.opening.limbPC p.opening.msmFrame k j))
    (fun j => LinInv g1 p a k sc V σ j (limbPairs p a sc j)) p.protocol.limbs
    (fun j hj V' τ h => limb_step hV hσ k sc hj V' τ h) (A₁ ++ V) σ
    ⟨A₁, rfl, h₁, by rw [Holds, hA₁, look_cons, ite_eq_right (Ne.symm (linQ_ne_linC k k))]; simp
      [look_cons], fun _ => by simp [Holds, hA₁, look_cons, limbSc], .nil⟩
  obtain ⟨V₃, σ₃, r₃, A₃, rfl, h₃, -, -, o₃⟩ := semL_up (C := C) (env := env) (ω := ω)
    (fun j => toACodeL (p.opening.selectorPC p.opening.msmFrame k j
      (p.fixedCom (p.protocol.selectors.getD j 0))))
    (fun j => LinInv g1 p a k sc V σ p.protocol.limbs
      (limbPairs p a sc p.protocol.limbs ++ selPairs p vk a sc j)) p.protocol.selectors.length
    (fun j hj V' τ h => selector_step hV hσ k sc hj V' τ h) V₂ σ₂ (by simpa [selPairs] using i₂)
  refine ⟨A₃, σ₃, ?_, h₃, by rw [comPairsT_none]; exact o₃⟩
  have hs : p.opening.selectorComs.zipIdx.flatMap (fun (a, j) =>
      p.opening.selectorPC p.opening.msmFrame k j a) =
        (List.range p.protocol.selectors.length).flatMap fun j =>
          p.opening.selectorPC p.opening.msmFrame k j
          (p.fixedCom (p.protocol.selectors.getD j 0)) := by
    change (p.protocol.selectors.map p.fixedCom).zipIdx.flatMap _ = _
    rw [List.flatMap_def, zipIdx_map_range _ 0, List.length_map, ← List.flatMap_def]
    refine List.flatMap_congr fun j hj => ?_
    have hj := List.mem_range.mp hj
    rw [getD_lt _ _ (by simpa using hj), getD_lt _ _ hj, List.getElem_map]
  unfold OpeningSchedule.linearizedPC
  rw [hs, toACodeL_append, toACodeL_append, toACodeL_flatMap, toACodeL_flatMap, List.append_assoc,
    semL_append_next _ r₁]
  exact (semL_append_next _ r₂).trans r₃

/-! ### All commitments -/

/-- **The two kinds of commitments with a slot**: one with an address has one pair, itself; a
    committed instance column has none. -/
theorem slot_kinds (p : Plan) (vk : VerifyingKey (Fr r) G) (a : OpenArg G) (sc : Fr r)
    (c : CommitSlot) :
    (comRef p.addresses p.protocol (some c) = .identity ∧ comPairsT p vk a sc (some c) = []) ∨
      ∃ ad, comRef p.addresses p.protocol (some c) = .point ad ∧
        comPairsT p vk a sc (some c) = [(comT p vk a.1 a.2.1 a.2.2 (some c), sc)] := by
  cases c <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, rfl, rfl⟩

/-- **One entry**: the pairs of its commitment. -/
theorem entry_sem (hV : MsmVars p a V) {σ : Store} (hσ : MsmSlots g1 p vk a σ) (k : ℕ)
    {e : ℕ × ℕ × Option CommitSlot} (he : e ∈ entT p) {A : Vars} (hA : LinVars A) :
    ∃ A' σ', semL C env ω (toACodeL (p.opening.comPairsPC p.opening.msmFrame k e.1 e.2.1
          (comRef p.addresses p.protocol e.2.2))) (A ++ V) σ = .next (A' ++ V) σ' ∧
      LinVars A' ∧ PairsOut g1 k (entPairs p vk a e) σ σ' := by
  obtain ⟨s, i, c⟩ := e
  obtain ⟨S, hS, hc⟩ := entT_mem he
  have hSm := List.mem_of_getElem? hS
  have hs : s < p.sets.length := (List.getElem?_eq_some_iff.mp hS).1
  have hi : i < p.opening.x1Count :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hc).1 (coms_le_x1Count hSm)
  have hsc : ∀ τ : Store, (∀ reg i, reg ≠ "msm" → τ (.mem reg i) = σ (.mem reg i)) →
      Ev env (A ++ V) τ (p.opening.scalarOf s i)
        (powT (cutT p) a.1.x1 i * powT (cutT p) a.1.x4 s) := fun τ hτ =>
    scalar_ev (hV.own hA) (hσ.keep hτ).x1 hs hi
  unfold entPairs
  dsimp only
  rcases c with _ | c
  · exact linearized_sem hV hσ k hA (hsc σ fun _ _ _ => rfl)
  · rcases slot_kinds p vk a (powT (cutT p) a.1.x1 i * powT (cutT p) a.1.x4 s) c with
      ⟨h₁, h₂⟩ | ⟨ad, h₁, h₂⟩
    · rw [h₁, h₂]
      exact ⟨A, σ, rfl, hA, .nil⟩
    · have hQ := hσ.coms.named S hSm c (List.mem_of_getElem? hc) ad h₁
      rw [h₁, h₂]
      obtain ⟨σ', r, o⟩ := pair_sem (C := C) (env := env) (ω := ω) p.opening (A ++ V) (k := k)
        (src := ph ad) hQ hsc
      exact ⟨A, σ', r, hA, o⟩

/-- **The entries, one after the other**, with the number of the next pair. -/
theorem entries_sem (hV : MsmVars p a V) : ∀ (es : List (ℕ × ℕ × Option CommitSlot)) (k : ℕ)
    (A : Vars) (σ : Store), (∀ e ∈ es, e ∈ entT p) → LinVars A → MsmSlots g1 p vk a σ →
    ∃ A' σ', semL C env ω (toACodeL (p.opening.pairsPC p.opening.msmFrame k
          (es.map fun e => (e.1, e.2.1, comRef p.addresses p.protocol e.2.2)))) (A ++ V) σ =
        .next (A' ++ V) σ' ∧ LinVars A' ∧ PairsOut g1 k (es.flatMap (entPairs p vk a)) σ σ'
  | [], k, A, σ, _, hA, _ => ⟨A, σ, rfl, hA, .nil⟩
  | e :: es, k, A, σ, he, hA, hσ => by
      obtain ⟨A₁, σ₁, r₁, h₁, o₁⟩ := entry_sem (C := C) (env := env) (ω := ω) hV hσ k
        (he e (by simp)) hA
      obtain ⟨A₂, σ₂, r₂, h₂, o₂⟩ := entries_sem hV es (k + (entPairs p vk a e).length) A₁ σ₁
        (fun e he' => he e (by simp [he'])) h₁ (hσ.keep fun reg i hr => o₁.other hr i)
      refine ⟨A₂, σ₂, ?_, h₂, by rw [List.flatMap_cons]; exact o₁.append o₂⟩
      rw [entPairs, comPairsT_length] at r₂
      rw [List.map_cons, OpeningSchedule.pairsPC, toACodeL_append, semL_append_next _ r₁]
      exact r₂

/-- **The code writes the pairs `msmPairsT`.**

    Reading: the powers of `x4` and the two factors of the linearization are in variables, the
    powers of `x1`, the buckets and the points in the store. Then the statements before the call
    write pair `i` to the words `5i … 5i+4` of the region `msm`, change no other slot, and declare
    only variables `lin_query_scalar_k` and `lin_cur_scalar_k`.

    Used by `finalMsm_refines`. -/
theorem msmPairs_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (p : Plan) (hs : OpenShape p)
    (vk : VerifyingKey (Fr r) G) (a : OpenArg G) (V : Vars) (σ : Store)
    (hr : look V "r" = some rW)
    (h4 : ∀ s, 1 ≤ s → s ≤ p.sets.length →
      look V (Midfall.Ir.idxName "x4_pow_" s) = some (wd (powT (cutT p) a.1.x4 s)))
    (hl : look V "lin_x_split" = some (wd a.2.2.1))
    (ho : look V "lin_one_minus_x_n" = some (wd a.2.2.2))
    (h1 : RepX1 p a.1.x1 σ)
    (hb : ∀ j < p.protocol.selectors.length, σ (.mem "sel" j) = wd (a.2.1.buckets.getD j 0))
    (hc : ComsAt g1 p vk a σ) :
    ∃ A σ', semL C env ω (toACodeL (p.opening.pairsPC p.opening.msmFrame 0 p.opening.entries ++
        Midfall.Ir.pairPC p.opening.msmFrame (p.opening.msmTerms - 1) (p.opening.adr .fCom)
          ("data", p.opening.ix .fCom)
          (Midfall.Ir.pv (Midfall.Ir.idxName "x4_pow_" p.opening.sets.length)))) V σ =
        .next (A ++ V) σ' ∧
      (∀ b ∈ A, ∃ k, b.1 = Midfall.Ir.OpeningSchedule.linQ k ∨
        b.1 = Midfall.Ir.OpeningSchedule.linC k) ∧
      (∀ i q, (msmPairsT p vk a)[i]? = some q →
        (∀ j < 4, σ' (.mem "msm" (5 * i + j)) = ptWord g1 q.1 j) ∧
          σ' (.mem "msm" (5 * i + 4)) = wd q.2) ∧
      ∀ k, ¬ regionW "msm" 0 (5 * p.opening.msmTerms) k → σ' k = σ k := by
  have hV : MsmVars p a V := ⟨hr, h4, hl, ho⟩
  have hσ : MsmSlots g1 p vk a σ := ⟨h1, hb, hc⟩
  obtain ⟨A, σ₁, r₁, hA, o₁⟩ := entries_sem (C := C) (env := env) (ω := ω) hV (entT p) 0 [] σ
    (fun _ h => h) (fun b hb => by simp at hb) hσ
  rw [← entries_eq] at r₁
  have hσ₁ := hσ.keep fun reg i hr => o₁.other hr i
  -- the pair of `f_com`: the last power exists, because there is a point set
  have hn : p.opening.sets.length = p.sets.length := by rw [sched_sets, List.length_map]
  have hlen := entPairs_length p vk a
  have hx : ∀ τ : Store, Ev env (A ++ V) τ (pv (idxName "x4_pow_" p.opening.sets.length))
      (powT (cutT p) a.1.x4 p.sets.length) := fun τ => by
    rw [hn]; exact .var ((hV.own hA).x4 p.sets.length (sets_pos hs) (Nat.le_refl _))
  obtain ⟨σ₂, r₂, o₂⟩ := pair_sem (C := C) (env := env) (ω := ω) p.opening (A ++ V)
    (k := p.opening.msmTerms - 1) (src := p.opening.adr .fCom) (sl := ("data", p.opening.ix .fCom))
    (Q := a.1.ptNamed p.protocol .fCom) (s := powT (cutT p) a.1.x4 p.sets.length)
    (e := pv (idxName "x4_pow_" p.opening.sets.length)) hσ₁.coms.fCom fun τ _ => hx τ
  have hk : p.opening.msmTerms - 1 = 0 + ((entT p).flatMap (entPairs p vk a)).length := by omega
  rw [hk] at o₂
  have o := o₁.append o₂
  rw [← msmPairsT_eq] at o
  refine ⟨A, σ₂, ?_, hA, fun i q hq => by simpa using o.1 i q hq, fun k hk => o.2 k ?_⟩
  · rw [toACodeL_append]
    exact (semL_append_next _ r₁).trans r₂
  · rw [(msmPairsT_sum p vk a).2]
    exact hk

end

end Midfall.Proofs.Algebra.Stages
