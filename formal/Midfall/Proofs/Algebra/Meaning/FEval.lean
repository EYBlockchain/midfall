import Midfall.Proofs.Algebra.Meaning.FEvalSet

/-!
# Midfall.Proofs.Algebra.Meaning.FEval: the code of `f(x3)` computes the Reference's `fEval`

## Purpose
**The theorem of the block** `Midfall.Ir.fEvalPC` (opening, sub-block 8): for every list of
non-empty point sets, its meaning is what the Reference verifier's `fEval` computes. Where `fEval`
returns a value, the code ends normally with that value's word at `F_EVAL_MPTR`; where `fEval`
fails, the code rejects. Layer: algebra (SPEC §3, §5.6, §11).

## Main definitions
* `pointsOf rot sets`: the point sets as the Reference holds them, from rotation indices.
* `FEvalReads …`: the words the block reads, each the word of a field element of the Reference.

## Main statements
* `sets_sem`: the meaning of the list of sets is the Reference's loop.
* `fEval_sem`: **the block computes `fEval`.**
* `fEval_ok_iff`: `fEval` returns a value exactly when every set is `Good`: its points are distinct
  and `x3` is none of them.
* `fEval_reject_iff`: **the block rejects exactly when `x3` is a point of a set, or a set repeats a
  point.**

## Proof strategy
Induction over the sets. The builder prints the last set first and the Reference folds over the
reversed list, so in both the first set of the list comes last: `foldlM` over `reverse (x :: xs)` is
the fold over `reverse xs`, then one step. One step is `set_sem` for the code and
`refStep_ok`/`refStep_bad` for the Reference, both split by `Good`.

## Assumptions
Honest precompiles; the helper table has `scalar_inv`; the words read are the words of the
Reference's values (`FEvalReads`); the shapes of the lists agree; every set has a point.
**No exclusion is used**: `x3` and the points are arbitrary.

## References
SPEC §5.6, §8, §10 (A1–A3); deployed contract lines 3022–3183; Rust
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:1285-1511`; `Midfall.Halo2.MultiPrepare.fEval`
(`proofs/src/poly/kzg/mod.rs:471-482`); PLAN §7.1 (trial T2).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Halo2

/-- **The point sets as the Reference holds them**: each rotation index replaced by its point. -/
def pointsOf (rot : Nat → Scal) (sets : List (List Nat)) : Array (Array Scal) :=
  (sets.map fun ix => (ix.map rot).toArray).toArray

/-- A mapped list, by index. -/
theorem map_range_getD {α β : Type} (f : α → β) (d : α) (l : List α) :
    (List.range l.length).map (fun j => f (l.getD j d)) = l.map f :=
  List.ext_getElem (by simp) fun i h _ => by
    have hi : i < l.length := by simpa using h
    simp [hi]

/-- Reading a concatenation past its first part. -/
theorem getD_append_add {α : Type} (d : α) (l l' : List α) (k : Nat) :
    (l ++ l').getD (l.length + k) d = l'.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]

/-- Reading a concatenation in its first part. -/
theorem getD_append_lt {α : Type} (d : α) (l l' : List α) {k : Nat} (h : k < l.length) :
    (l ++ l').getD k d = l.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- One step of the Reference's loop, for a set given by indices, on a good set and on any other. -/
theorem refStep_set (rot : Nat → Scal) (ix : List Nat) (es : Array Scal) (q x2 x3 acc : Scal)
    (hm : 0 < ix.length) (he : es.size = ix.length) :
    (Good ix.length (fun j => rot (ix.getD j 0)) x3 →
      refStep x2 x3 acc (((ix.map rot).toArray, es), q) = .ok (acc * x2 +
        setVal ix.length (fun j => rot (ix.getD j 0)) (fun j => es.toList.getD j 0) q x3)) ∧
    (¬ Good ix.length (fun j => rot (ix.getD j 0)) x3 → ∃ f,
      refStep x2 x3 acc (((ix.map rot).toArray, es), q) = .error f) := by
  have h₁ := map_range_getD rot 0 ix
  have h₂ : ((List.range ix.length).map fun j => es.toList.getD j 0).toArray = es := by
    rw [← he, ← Array.length_toList, map_range_getD (fun a => a), List.map_id']
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := refStep_ok _ hm _ (fun j => es.toList.getD j 0) q x2 x3 acc h
    rwa [h₁, h₂] at this
  · have := refStep_bad _ hm _ (fun j => es.toList.getD j 0) q x2 x3 acc h
    rwa [h₁, h₂] at this

/-- The Reference's loop over the sets, from the accumulator `acc`. -/
def refLoop (rot : Nat → Scal) (x2 x3 acc : Scal) (sets : List (List Nat))
    (es : List (Array Scal)) (qs : List Scal) : Except Fault Scal :=
  (((sets.map fun ix => (ix.map rot).toArray).zip es).zip qs).reverse.foldlM (refStep x2 x3) acc

/-- **The Reference's `fEval` is the loop**, from 0. -/
theorem fEval_loop (rot : Nat → Scal) (x2 x3 : Scal) (sets : List (List Nat))
    (evals : Array (Array Scal)) (qs : List Scal) :
    MultiPrepare.fEval (pointsOf rot sets) evals qs x2 x3 =
      refLoop rot x2 x3 0 sets evals.toList qs := fEval_eq ..

/-- The first set comes last. -/
theorem refLoop_cons (rot : Nat → Scal) (x2 x3 acc : Scal) (ix : List Nat)
    (sets : List (List Nat)) (e : Array Scal) (es : List (Array Scal)) (q : Scal)
    (qs : List Scal) : refLoop rot x2 x3 acc (ix :: sets) (e :: es) (q :: qs) =
      (refLoop rot x2 x3 acc sets es qs).bind
        fun v => refStep x2 x3 v (((ix.map rot).toArray, e), q) := by
  simp only [refLoop, List.map_cons, List.zip_cons_cons, List.reverse_cons, List.foldlM_append,
    List.foldlM_cons, List.foldlM_nil]
  change Except.bind _ _ = _
  congr 1; funext v
  change Except.bind _ _ = _
  cases refStep x2 x3 v (((ix.map rot).toArray, e), q) <;> rfl

section
variable {C : Ctx} {env : ExecEnv} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}
  {P : FEvalPlan} {rot : Nat → Scal} {x2 x3 : Scal} {qp : U256} {n : Nat}

/-- **The meaning of the list of sets is the Reference's loop.**

    In words: from variables with `f_eval = acc`, the blocks of the sets end normally with only
    `f_eval` changed, to the loop's value, when the loop returns one, and reject when it fails.

    Hypotheses, for sets numbered from `s` whose evaluations start at number `off`: `hne`, no set is
    empty; `hix`, the indices are those of declared points; `he`, `hq`, one array of evaluations
    of the set's size and one proof evaluation per set; `hw`, `hp`, the words read.

    Used by `fEval_body`. -/
theorem sets_sem (hP : Midfall.Spec.HonestPrecompiles Pc product)
    (hF : C.F.lookup "scalar_inv" = some (siSig P.siA).2) {V : Vars} {σ : Store} {acc : Scal}
    (hO : Outer n rot x2 x3 qp V) (hf : Holds V "f_eval" acc) (site : Nat) :
    ∀ (sets : List (List Nat)) (es : List (Array Scal)) (qs : List Scal) (s off : Nat),
    (∀ ix ∈ sets, 0 < ix.length) → (∀ ix ∈ sets, ∀ i ∈ ix, i < n) →
    es.map Array.size = sets.map List.length → qs.length = sets.length →
    (∀ k < (es.flatMap Array.toList).length,
      σ (.mem "data" (dataIx P.dataA P.evalsA + (off + k))) =
        wd ((es.flatMap Array.toList).getD k 0)) →
    (∀ k < qs.length, qW env.calldata qp (s + k) = wd (qs.getD k 0)) →
    (∀ v, refLoop rot x2 x3 acc sets es qs = .ok v → ∃ σ',
      semL C env (Oracle.ordinary Pc) (toACodeL (setsPC P s off site sets)) V σ =
        .next (vset V "f_eval" (wd v)) σ' ∧ SameData σ σ') ∧
    (∀ f, refLoop rot x2 x3 acc sets es qs = .error f →
      semL C env (Oracle.ordinary Pc) (toACodeL (setsPC P s off site sets)) V σ = .reject)
  | [], es, qs, s, off, _, _, he, hq, _, _ => by
      -- no set: the loop returns `acc`, the code is empty
      obtain rfl : es = [] := by simpa using he
      obtain rfl : qs = [] := by simpa using hq
      refine ⟨fun v hv => ⟨σ, ?_, fun _ _ => rfl⟩, fun f hf => by cases hf⟩
      obtain rfl : acc = v := by cases hv; rfl
      rw [vset_self V _ _ hf]; rfl
  | ix :: sets, [], _, _, _, _, _, he, _, _, _ => by simp at he
  | ix :: sets, _, [], _, _, _, _, _, hq, _, _ => by simp at hq
  | ix :: sets, e :: es, q :: qs, s, off, hne, hix, he, hq, hw, hp => by
      obtain ⟨he₀, he⟩ : e.size = ix.length ∧ es.map Array.size = sets.map List.length := by
        simpa using he
      have hm := hne ix (by simp)
      -- the other sets first
      obtain ⟨ih₁, ih₂⟩ := sets_sem hP hF hO hf site sets es qs (s + 1) (off + ix.length)
        (fun jx h => hne jx (by simp [h])) (fun jx h => hix jx (by simp [h])) he (by simpa using hq)
        (fun k hk => by
          have := hw (e.toList.length + k) (by
            rw [List.flatMap_cons, List.length_append]; omega)
          rw [List.flatMap_cons, getD_append_add, Array.length_toList, he₀] at this
          rwa [Nat.add_assoc])
        (fun k hk => by
          have := hp (k + 1) (by simpa using hk)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
      rw [refLoop_cons, setsPC_cons, toACodeL_append]
      cases hL : refLoop rot x2 x3 acc sets es qs with
      | error f =>
          refine ⟨fun v hv => (by cases hv), fun _ _ => ?_⟩
          rw [semL_append, ih₂ f hL]
      | ok v =>
          -- then this one, from `f_eval = v`
          obtain ⟨σ₁, h₁, hσ⟩ := ih₁ v hL
          have hg : Grows (In ["f_eval"]) V (vset V "f_eval" (wd v)) :=
            (grows_assign V _ _).mono (by rintro _ rfl; decide)
          have hO' : Outer n rot x2 x3 qp (vset V "f_eval" (wd v)) := by
            simpa using Outer.grows (V := []) (A₀ := V) (by simpa using hO) hg
          have hset := set_sem (site := site + sets.length) (e := fun j => e.toList.getD j 0)
            hP hF hm (fun j hj => hix ix (by simp) _ (by
              simp [List.getD_eq_getElem?_getD, hj])) hO' (hf.set v)
            (SetWords.same (P := P) (s := s) (off := off) (q := q) ⟨fun j hj => by
              have hj' : j < e.toList.length := by simpa [he₀] using hj
              have := hw j (by rw [List.flatMap_cons, List.length_append]; omega)
              rwa [List.flatMap_cons, getD_append_lt _ _ _ hj'] at this,
              by simpa using hp 0 (by simp)⟩ hσ)
          have href := refStep_set rot ix e q x2 x3 v hm he₀
          rw [semL_append_next _ h₁, toACodeL, toACodeL, semL_single]
          by_cases hgood : Good ix.length (fun j => rot (ix.getD j 0)) x3
          · obtain ⟨σ₂, h₂, hσ₂⟩ := hset.1 hgood
            simp only [Except.bind, href.1 hgood]
            refine ⟨fun w hw' => ⟨σ₂, ?_, fun k hk => (hσ₂ k hk).trans (hσ k hk)⟩,
              fun f hf' => by cases hf'⟩
            cases hw'
            rw [h₂, vset_vset_same]
          · obtain ⟨f, hf'⟩ := href.2 hgood
            simp only [Except.bind, hf']
            exact ⟨fun w hw' => (by cases hw'), fun _ _ => hset.2 hgood⟩

/-- **The words the block reads.** Each hypothesis says that one word, or one run of words, holds
    the canonical representative of the value the Reference uses at the same place. -/
structure FEvalReads (P : FEvalPlan) (env : ExecEnv) (V : Vars) (σ : Store) (rot : Nat → Scal)
    (x2 x3 : Scal) (evals : Array (Array Scal)) (qs : List Scal) (qp : U256) : Prop where
  /-- The variable `r` of the enclosing block holds the scalar modulus. -/
  r : look V "r" = some rW
  /-- `X2_MPTR` holds the challenge `x2`. -/
  x2 : σ (.mem "data" (dataIx P.dataA P.x2A)) = wd x2
  /-- `X3_MPTR` holds the challenge `x3`. -/
  x3 : σ (.mem "data" (dataIx P.dataA P.x3A)) = wd x3
  /-- `Q_EVAL_CPTR_MPTR` holds the calldata position `qp` of the proof's evaluations. -/
  ptr : σ (.mem "data" (dataIx P.dataA P.qCptrA)) = qp
  /-- `ROT_POINTS_MPTR` holds the rotation points, in the order of the distinct rotations. -/
  rot : ∀ i < P.nRot, σ (.mem "data" (dataIx P.dataA P.rotA + i)) = wd (rot i)
  /-- `Q_EVAL_SET_MPTR` holds the evaluations of the sets' polynomials at their points, set after
      set. -/
  evals : ∀ k < (evals.toList.flatMap Array.toList).length,
    σ (.mem "data" (dataIx P.dataA P.evalsA + k)) =
      wd ((evals.toList.flatMap Array.toList).getD k 0)
  /-- Calldata from `qp` holds the proof's evaluations at `x3`, one per set. -/
  proof : ∀ s < qs.length, qW env.calldata qp s = wd (qs.getD s 0)

/-- **The meaning of the block before the store**: its variables, then the Reference's loop. -/
theorem fEval_body {V : Vars} {σ : Store} {evals : Array (Array Scal)} {qs : List Scal}
    (hP : Midfall.Spec.HonestPrecompiles Pc product)
    (hF : C.F.lookup "scalar_inv" = some (siSig P.siA).2) (site : Nat)
    (hne : ∀ ix ∈ P.sets, 0 < ix.length) (hix : ∀ ix ∈ P.sets, ∀ i ∈ ix, i < P.nRot)
    (hE : evals.toList.map Array.size = P.sets.map List.length) (hQ : qs.length = P.sets.length)
    (hW : FEvalReads P env V σ rot x2 x3 evals qs qp) :
    (∀ v, MultiPrepare.fEval (pointsOf rot P.sets) evals qs x2 x3 = .ok v → ∃ A σ',
      semL C env (Oracle.ordinary Pc) (toACodeL (fHeadPC P ++ setsPC P 0 0 site P.sets)) V σ =
        .next (A ++ V) σ' ∧ Holds A "f_eval" v ∧ SameData σ σ') ∧
    (∀ f, MultiPrepare.fEval (pointsOf rot P.sets) evals qs x2 x3 = .error f →
      semL C env (Oracle.ordinary Pc) (toACodeL (fHeadPC P ++ setsPC P 0 0 site P.sets)) V σ =
        .reject) := by
  let A₀ : Vars := [("Q_EVAL_CPTR", qp), ("f_eval", wd 0), ("x3", wd x3), ("x2", wd x2)]
  have r₀ : Runs C env (Oracle.ordinary Pc) V σ ((fHeadPC P).take 4) [] A₀ :=
    (((Runs.let (A := []) (e := dataP P "X2_MPTR" P.x2A) hW.x2).append
      (Runs.let (e := dataP P "X3_MPTR" P.x3A) hW.x3)).append (Runs.let .zero)).append
      (Runs.letW (e := dataP P "Q_EVAL_CPTR_MPTR" P.qCptrA) hW.ptr)
  obtain ⟨A, r₁, v₁, g₁⟩ := runs_lets (C := C) (env := env) (ω := Oracle.ordinary Pc) (V := V)
    (σ := σ) "rot_pt_" 0 (fun i => .load (padd (pn "ROT_POINTS_MPTR" P.rotA) (pm (32 * i))) "data"
      (dataIx P.dataA P.rotA + i)) rot A₀ P.nRot (by simp) (fun j hj _ _ _ => hW.rot j hj)
  have hf : Holds A "f_eval" 0 := Holds.keep (by simp [Holds, A₀, look_cons]) g₁ (by decide)
  have hO : Outer P.nRot rot x2 x3 qp (A ++ V) :=
    { r := (g₁.look V (by decide)).trans (by simpa [A₀, look_cons] using hW.r)
      x2 := Holds.own (Holds.keep (by simp [Holds, A₀, look_cons]) g₁ (by decide)) V
      x3 := Holds.own (Holds.keep (by simp [Holds, A₀, look_cons]) g₁ (by decide)) V
      qp := (g₁.look V (by decide)).trans (by simp [A₀, look_cons])
      rot := fun i hi => (v₁ i hi).own V }
  have hsets := sets_sem (P := P) hP hF (σ := σ) hO (hf.own V) site P.sets evals.toList qs 0 0 hne
    hix hE hQ (by simpa using hW.evals) (by simpa using hW.proof)
  have r₂ : semL C env (Oracle.ordinary Pc) (toACodeL (fHeadPC P)) V σ = _ := r₀.append r₁
  rw [toACodeL_append, semL_append_next _ r₂]
  rw [fEval_loop]
  refine ⟨fun v hv => ?_, hsets.2⟩
  obtain ⟨σ', h, hσ⟩ := hsets.1 v hv
  exact ⟨_, σ', by rw [h, vset_own V _ (by rw [hf]; simp)], hf.set v, hσ⟩

/-- **The block computes the Reference's `fEval`.**

    In words: take any plan whose sets are not empty and use declared rotation points, any
    challenges `x2`, `x3`, any rotation points and any evaluations of the right shapes. If the
    Reference's `fEval` returns the value `v`, the code ends normally, with the outer variables
    unchanged, the canonical representative of `v` at `F_EVAL_MPTR`, and every other word unchanged
    except in the frame of `scalar_inv`. If `fEval` fails, the code rejects.

    Hypotheses:
    * `hP`: the precompiles are honest (`scalar_inv` calls modular exponentiation);
    * `hF`: the helper table has the printed entry of `scalar_inv`;
    * `hne`: no set is empty (Rust's emitter panics on one);
    * `hix`: every rotation index is below `nRot`, the number of declared points;
    * `hE`: one array of evaluations per set, of the set's size;
    * `hQ`: one proof evaluation per set;
    * `hW`: the words read are those of the Reference's values.

    What it does not say: that the words read are right (the blocks before this one), nor anything
    about gas or the words of `fr` afterwards. It does not assume that `x3` is outside the sets or
    that the points are distinct: see `fEval_reject_iff`.

    Used by the composition of the opening. -/
theorem fEval_sem {V : Vars} {σ : Store} {evals : Array (Array Scal)} {qs : List Scal}
    (hP : Midfall.Spec.HonestPrecompiles Pc product)
    (hF : C.F.lookup "scalar_inv" = some (siSig P.siA).2) (site : Nat)
    (hne : ∀ ix ∈ P.sets, 0 < ix.length) (hix : ∀ ix ∈ P.sets, ∀ i ∈ ix, i < P.nRot)
    (hE : evals.toList.map Array.size = P.sets.map List.length) (hQ : qs.length = P.sets.length)
    (hW : FEvalReads P env V σ rot x2 x3 evals qs qp) :
    (∀ v, MultiPrepare.fEval (pointsOf rot P.sets) evals qs x2 x3 = .ok v → ∃ σ',
      (fEvalPC P site).toACode.sem C env (Oracle.ordinary Pc) V σ = .next V σ' ∧
      σ' (.mem "data" (dataIx P.dataA P.fEvalA)) = wd v ∧
      ∀ k, k ≠ .mem "data" (dataIx P.dataA P.fEvalA) → (∀ i, k ≠ .mem "fr" i) → σ' k = σ k) ∧
    (∀ f, MultiPrepare.fEval (pointsOf rot P.sets) evals qs x2 x3 = .error f →
      (fEvalPC P site).toACode.sem C env (Oracle.ordinary Pc) V σ = .reject) := by
  have hb := fEval_body hP hF site hne hix hE hQ hW
  rw [fEvalPC, fEvalBodyPC, PCode.toACode, ACode.sem, toACodeL_append]
  refine ⟨fun v hv => ?_, fun f hf => by rw [semL_append, hb.2 f hf]; rfl⟩
  obtain ⟨A, σ₁, h, hv', hσ⟩ := hb.1 v hv
  have he : (pv "f_eval").toAExpr.eval env (A ++ V) σ₁ = wd v := Ev.var (hv'.own V)
  refine ⟨σ₁.set (.mem "data" (dataIx P.dataA P.fEvalA)) (wd v), ?_, by simp [Store.set],
    fun k hk hk' => by simp [Store.set, hk, hσ k hk']⟩
  rw [semL_append_next _ h, toACodeL, toACodeL, semL_single, PCode.toACode, ACode.sem, he,
    blockRes_next, restoreV_own _ _ _ rfl]

/-! ### When it fails -/

/-- The Reference's loop returns a value exactly when every set is good. -/
theorem refLoop_ok_iff (acc : Scal) : ∀ (sets : List (List Nat)) (es : List (Array Scal))
    (qs : List Scal), (∀ ix ∈ sets, 0 < ix.length) → es.map Array.size = sets.map List.length →
    qs.length = sets.length → ((∃ v, refLoop rot x2 x3 acc sets es qs = .ok v) ↔
      ∀ ix ∈ sets, Good ix.length (fun j => rot (ix.getD j 0)) x3)
  | [], es, qs, _, _, _ => ⟨fun _ _ h => by simp at h, fun _ => ⟨acc, by simp [refLoop]; rfl⟩⟩
  | ix :: sets, [], _, _, he, _ => by simp at he
  | ix :: sets, _, [], _, _, hq => by simp at hq
  | ix :: sets, e :: es, q :: qs, hne, he, hq => by
      obtain ⟨he₀, he⟩ : e.size = ix.length ∧ es.map Array.size = sets.map List.length := by
        simpa using he
      have ih := refLoop_ok_iff acc sets es qs (fun jx h => hne jx (by simp [h])) he
        (by simpa using hq)
      rw [refLoop_cons, List.forall_mem_cons, ← ih]
      cases refLoop rot x2 x3 acc sets es qs with
      | error f => simp [Except.bind]
      | ok v =>
          have href := refStep_set rot ix e q x2 x3 v (hne ix (by simp)) he₀
          by_cases hg : Good ix.length (fun j => rot (ix.getD j 0)) x3
          · exact ⟨fun _ => ⟨hg, v, rfl⟩, fun _ => ⟨_, href.1 hg⟩⟩
          · obtain ⟨f, hf⟩ := href.2 hg
            exact ⟨fun ⟨w, hw⟩ => by simp [Except.bind, hf] at hw, fun h => absurd h.1 hg⟩

/-- **`fEval` returns a value exactly when every set is `Good`**: its points are distinct and `x3`
    is none of them. -/
theorem fEval_ok_iff {evals : Array (Array Scal)} {qs : List Scal} {sets : List (List Nat)}
    (hne : ∀ ix ∈ sets, 0 < ix.length)
    (hE : evals.toList.map Array.size = sets.map List.length) (hQ : qs.length = sets.length) :
    (∃ v, MultiPrepare.fEval (pointsOf rot sets) evals qs x2 x3 = .ok v) ↔
      ∀ ix ∈ sets, Good ix.length (fun j => rot (ix.getD j 0)) x3 := by
  rw [fEval_loop]
  exact refLoop_ok_iff 0 sets evals.toList qs hne hE hQ

/-- **When the block rejects**: exactly when `x3` is a point of a set, or a set repeats a point. The
    hypotheses are those of `fEval_sem`. -/
theorem fEval_reject_iff {V : Vars} {σ : Store} {evals : Array (Array Scal)} {qs : List Scal}
    (hP : Midfall.Spec.HonestPrecompiles Pc product)
    (hF : C.F.lookup "scalar_inv" = some (siSig P.siA).2) (site : Nat)
    (hne : ∀ ix ∈ P.sets, 0 < ix.length) (hix : ∀ ix ∈ P.sets, ∀ i ∈ ix, i < P.nRot)
    (hE : evals.toList.map Array.size = P.sets.map List.length) (hQ : qs.length = P.sets.length)
    (hW : FEvalReads P env V σ rot x2 x3 evals qs qp) :
    (fEvalPC P site).toACode.sem C env (Oracle.ordinary Pc) V σ = .reject ↔
      ∃ ix ∈ P.sets, ¬ Good ix.length (fun j => rot (ix.getD j 0)) x3 := by
  have h := fEval_sem hP hF site hne hix hE hQ hW
  have hok := fEval_ok_iff (rot := rot) (x2 := x2) (x3 := x3) hne hE hQ
  cases hL : MultiPrepare.fEval (pointsOf rot P.sets) evals qs x2 x3 with
  | ok v =>
      obtain ⟨σ', h', _⟩ := h.1 v hL
      rw [h']
      have := hok.mp ⟨v, hL⟩
      simpa using this
  | error f =>
      rw [h.2 f hL]
      simpa using mt hok.mpr (by simp [hL])

end

end Midfall.Proofs.Algebra
