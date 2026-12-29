import MidfallSecurity.Assembly.Bad
import MidfallSecurity.Piop.Permutation.Adapter
import MidfallSecurity.Piop.Permutation.Bridge
import MidfallSecurity.Piop.Logup.Rows
import MidfallSecurity.Abstract.RowIdentitiesAux

/-!
# Assembly.Identities: from abstract identity values to the layer B, C and D hypotheses (S4-S6)

## What this file is

W7.S5 of `docs/security/DELEGATION.md`.  The abstract verifier (`Abs.AcceptsZS`) records the
values `Formulas.identitiesOf` computes for the gate, permutation, LogUp and trash identities.
This file turns those values, together with the evaluation data of the proof (the fields of
`FormsEnv`), into the hypotheses of the three layer theorems:

* layer B (`Vanishing.vanishing_layer_sound`): `SelectorsLinear` and the quotient check
  `QuotientCheck` on `flatIdentities` of the extracted polynomial environment (`extractEnv`);
* layer C (`Permutation.perm_sound_polys`): the sigma labels, the vanishing identities and the
  bad-set alternatives `CopySatisfied ∨ β ∈ badBeta ∨ γ ∈ badGamma`;
* layer D (`Logup.lookups_sound`): the row identities read from the vanishing lookup polynomials
  and the bad-set alternatives `LookupSatisfied ∨ θ ∈ ⋃ badTheta ∨ β ∈ ⋃ badBeta`.

## What it is for

S4, S5 and S6 of `docs/security/F-assembly.md` §3.3 and the assembly `Assembly/AbsSound.lean`
(W7.S6).  The hypotheses of the individual layer theorems are proved as separate lemmas
(`identities_abs`, `perm_sound_of_vanishes`, `lookup_sound_of_vanishes`) so that the assembly can
apply them after `vanishing_layer_sound` has produced the `ZeroOnRows` facts.

## Where it sits

Imports `Assembly/Bad` (the definitions of `flatIdentities`, `linPolyOf`, ...), the layer
adapters (`Permutation.Adapter`, `Logup.Rows`) and the layer A bridge lemmas
(`Abstract.RowIdentitiesAux`).  Nothing imports it yet.

## How to read it

`FormsEnv` is the data that the opening step (`Opening.Abs.opening_abs` / `Assembly.Explained`)
must supply: the evaluation arrays are the values of the extracted environment's polynomials at
the opened points, and the permutation, lookup and trash scalars are the values of their slot
polynomials at `x`.

## What it does not do

It does not prove that the abstract opening claims are true (W7.S2/W7.S3); that is the hypothesis
`hlinEval` of `identities_abs` (together with `hForms`).  The match between the own formulas of
`Formulas.identitiesOf` and the flat polynomial list is isolated in `identities_values`; see the
report for whether it is proved here or left as a helper.  The bad-set counts and the tie of the
bad sets to `Layers.BadChallenge` are `Assembly.Bad` and `Assembly.AbsSound`.

## Trust

All declarations except `identities_values` are proved with no `sorry`; `identities_values`
(the formula-to-`identityEntries` comparison) is the clearly named remaining helper.  The
no-`sorry` core `identities_abs_of_list` takes its equality as a hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Vanishing Midfall.Security.Logup
open Midfall.Security.Permutation Midfall.Security.Opening Midfall.Security.Abstract
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

attribute [local instance] Classical.propDecidable

/-! ## The evaluation data of an accepted proof -/

/-- **The evaluation data tied to the extracted environment.**  The opening step produces these
facts for the accepted proof: the fixed, advice and instance evaluation arrays are the values
of the environment's columns at the opened points, the sigma and permutation-product evaluations
are those of `C.sigmaPoly` and the message polynomials, and the lookup and trash evaluations are
the evaluations of the polynomials they name. -/
structure FormsEnv (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (inst : Array (Fr p)) (ch : Challenges (Fr p)) (pr : Abs.Proof (Fr p) G₁)
    (env : PolyEnv (Fr p)) (polys : ℕ → Polynomial (Fr p)) : Prop where
  /-- The environment's generator is the circuit's. -/
  omega : env.ω = C.ω
  /-- The fixed, advice and instance arrays are the values of the erased environment. -/
  evals : ∃ (ie : List (Fr p)),
    Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x
        (Formulas.splitEvals vk F pr.evals).committed = some ie ∧
      EvalsTrue (env.eraseSimple C.cs) C.cs ch.x
        (Formulas.splitEvals vk F pr.evals).advice.toArray
        (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F pr.evals).fixedRead).toArray
        ie.toArray ch.user
  /-- The sigma evaluations have the permutation columns' length. -/
  sigma_len : (Formulas.splitEvals vk F pr.evals).sigma.length =
    C.cs.permutation.columns.size
  /-- The sigma evaluations are `C.sigmaPoly` at `x`. -/
  sigma : ∀ j < C.cs.permutation.columns.size,
    (Formulas.splitEvals vk F pr.evals).sigma.getD j 0 = (C.sigmaPoly j).eval ch.x
  /-- The permutation product evaluations are the product polynomials at `x`, `ω x` and the
      last rotation. -/
  perm : ∀ i < permSetsC C,
    (Formulas.splitEvals vk F pr.evals).perm.getD (3 * i) 0 =
      (polys (idxPermProdC C i)).eval ch.x ∧
    (Formulas.splitEvals vk F pr.evals).perm.getD (3 * i + 1) 0 =
      (polys (idxPermProdC C i)).eval (C.ω * ch.x) ∧
    (i + 1 < permSetsC C →
      (Formulas.splitEvals vk F pr.evals).perm.getD (3 * i + 2) 0 =
        (polys (idxPermProdC C i)).eval (C.ω⁻¹ ^ (C.blinding + 1) * ch.x))
  /-- The lookup evaluations are those of the multiplicity, helpers and accumulator
      polynomials. -/
  lookup : ∀ (l : Fin C.cs.lookups.size) (cl : LogupChunkedArgument (Fr p)),
    (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok cl →
      let L := C.cs.lookups[l.1]'l.2
      let ev := (Formulas.splitEvals vk F pr.evals).lookups.getD l.1 (0, [], 0, 0)
      let Z := polys (idxLookupAccC C l.1)
      let m := polys (idxLookupMC C l.1)
      let hs := List.ofFn fun j : Fin cl.numChunks => polys (idxLookupHelperC C l.1 j.1)
      ev.1 = m.eval ch.x ∧ ev.2.1 = hs.map (eval ch.x) ∧
        ev.2.2.1 = Z.eval ch.x ∧
        ev.2.2.2 = (Z.comp (Polynomial.C C.ω * X)).eval ch.x
  /-- The trash evaluations are those of the trash slot polynomials. -/
  trash : ∀ i < C.cs.trashcans.size,
    (Formulas.splitEvals vk F pr.evals).trash.getD i 0 =
      (polys (idxTrashC C i)).eval ch.x

/-! ## Formula values are evaluations of the flat identity polynomials -/

/-- An expression readable in the key evaluates in the own formula to the denotation of the
erased environment at `x`. -/
theorem evalE_eq_denote (env : PolyEnv (Fr p)) (cs : ConstraintSystem (Fr p)) (x : Fr p)
    (ae fe ie ch : Array (Fr p)) (hE : EvalsTrue (env.eraseSimple cs) cs x ae fe ie ch)
    (e : Expression (Fr p)) (hread : e.readable cs = true) :
    Formulas.evalE ae fe ie ch e = some ((denotePoly (env.eraseSimple cs) e).eval x) := by
  rw [← RowIds.evaluate_toOption (RowIds.shape_verifier ae fe ie ch)]
  rw [evaluate_verifierCallbacks_eq (env.eraseSimple cs) cs x ae fe ie ch hE e hread]
  rfl

/-- **The gate values of the own formula are the gate identities at `x`.** -/
theorem gateValues_eq_gateEntries (env : PolyEnv (Fr p)) (cs : ConstraintSystem (Fr p))
    (x : Fr p) (ae fe ie ch : Array (Fr p))
    (hE : EvalsTrue (env.eraseSimple cs) cs x ae fe ie ch)
    (hread : ∀ g ∈ cs.gates.toList, ∀ P ∈ g.polys.toList, P.readable cs = true) :
    Formulas.gateValues cs ae fe ie ch = some (gateEntries env cs x) := by
  unfold Formulas.gateValues gateEntries
  have hgate : ∀ g ∈ cs.gates.toList,
      (g.polys.toList.mapM (Formulas.evalE ae fe ie ch)).map
          (fun es => es.map ((Formulas.gateTag g), ·)) =
        some (g.polys.toList.map fun P =>
          ((Midfall.Spec.firstSimple g).map (·.index),
            (denotePoly (env.eraseSimple cs) P).eval x)) := by
    intro g hg
    have hmap := RowIds.mapM_some_map (l := g.polys.toList)
      (g := Formulas.evalE ae fe ie ch)
      (f := fun P => (denotePoly (env.eraseSimple cs) P).eval x)
      (fun P hP => evalE_eq_denote env cs x ae fe ie ch hE P (hread g hg P hP))
    rw [hmap]
    have htagEq : Formulas.gateTag g = (Midfall.Spec.firstSimple g).map (·.index) := by
      unfold Formulas.gateTag
      rw [← List.head?_map]
      exact (firstSimple_index_eq_head g).symm
    simp [Option.map_some, htagEq]
  have h := RowIds.mapM_some_map (l := cs.gates.toList)
    (g := fun g => (g.polys.toList.mapM (Formulas.evalE ae fe ie ch)).map
      (fun es => es.map ((Formulas.gateTag g), ·)))
    (f := fun g => g.polys.toList.map fun P =>
      ((Midfall.Spec.firstSimple g).map (·.index),
        (denotePoly (env.eraseSimple cs) P).eval x)) hgate
  rw [h]
  rfl

/-- **The gate values of the own formula equal the gate entries of the extracted environment**
    under `KeyOf`'s readability and evaluation data. -/
theorem gateValues_eq_gateEntries_keyOf
    (vk : VerifyingKey (Fr p) G₁) (F : Features) (C : Circuit (Fr p)) (N : ℕ) (τ : Fr p)
    (hK : KeyOf (P := P) C F τ N vk) (env : PolyEnv (Fr p))
    (x : Fr p) (ae fe ie ch : Array (Fr p))
    (hE : EvalsTrue (env.eraseSimple C.cs) C.cs x ae fe ie ch) :
    Formulas.gateValues vk.cs ae fe ie ch = some (gateEntries env C.cs x) := by
  rw [hK.cs]
  refine gateValues_eq_gateEntries env C.cs x ae fe ie ch hE ?_
  intro g hg P hP
  apply hK.queries P
  simp only [Midfall.Spec.quotientPolys, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl ⟨g, hg, hP⟩)

/-! ## Helpers for the formula-to-identity comparison -/

/-- An expression that is readable and free of simple selectors evaluates in the own formula
    to the denotation of the unerased environment at `x`. -/
theorem evalE_eq_denote_env
    (env : PolyEnv (Fr p)) (cs : ConstraintSystem (Fr p)) (x : Fr p)
    (ae fe ie ch : Array (Fr p))
    (hE : EvalsTrue (env.eraseSimple cs) cs x ae fe ie ch)
    (e : Expression (Fr p)) (hread : e.readable cs = true)
    (hns : noSimple cs e = true) :
    Formulas.evalE ae fe ie ch e = some ((denotePoly env e).eval x) := by
  rw [evalE_eq_denote env cs x ae fe ie ch hE e hread,
    denotePoly_eraseSimple_of_noSimple env cs e hns]

/-- `Formulas.compress` of a list of expressions with known values at `x` is the evaluation at `x`
    of the polynomial compression `compP`. -/
theorem compress_eq_eval_compP
    (ae fe ie ch : Array (Fr p)) (x θ : Fr p)
    (P : Expression (Fr p) → (Fr p)[X])
    (es : Array (Expression (Fr p)))
    (h : ∀ e ∈ es.toList, Formulas.evalE ae fe ie ch e = some ((P e).eval x)) :
    Formulas.compress ae fe ie ch θ es.toList =
      some ((Midfall.Security.Logup.compP P θ es).eval x) := by
  have hmap : es.toList.mapM (Formulas.evalE ae fe ie ch) =
      some (es.toList.map fun e => (P e).eval x) :=
    RowIds.mapM_some_map h
  have hc := RowIds.compress_of_values ae fe ie ch θ es.toList
    (es.toList.map fun e => (P e).eval x) hmap
  rw [hc]
  congr 1
  have hfold : ∀ (L : List (Expression (Fr p))) (S : (Fr p)[X]) (s : Fr p),
      S.eval x = s →
      (L.foldl (fun S e => S * C θ + P e) S).eval x =
        L.foldl (fun acc e => acc * θ + (P e).eval x) s := by
    intro L
    induction L with
    | nil => intro S s hs; simpa using hs
    | cons e L ih =>
        intro S s hs
        rw [List.foldl_cons, List.foldl_cons]
        exact ih (S * C θ + P e) (s * θ + (P e).eval x) (by simp [hs])
  have hfold0 := hfold es.toList 0 0 (by simp)
  rw [List.foldl_map]
  congr 1
  rw [Midfall.Security.Logup.compP]
  exact hfold0.symm

/-- `Formulas.lookupDenominators` evaluated on known expressions is the list of evaluations at
    `x` of the polynomial denominators `densP`. -/
theorem lookupDenominators_eq_map_eval_densP
    (ae fe ie ch : Array (Fr p)) (x θ β : Fr p)
    (P : Expression (Fr p) → (Fr p)[X])
    (arg : LogupChunkedArgument (Fr p)) (hs : List (Fr p))
    (h : ∀ p ∈ arg.inputExpressionChunks.toList.zip hs,
      ∀ input ∈ p.1.toList, ∀ e ∈ input.toList,
        Formulas.evalE ae fe ie ch e = some ((P e).eval x)) :
    Formulas.lookupDenominators ae fe ie ch θ β arg hs =
      some (((arg.inputExpressionChunks.toList.zip hs).map
        fun p => densP P θ β p.1).map (List.map fun q => q.eval x)) := by
  let pairs := arg.inputExpressionChunks.toList.zip hs
  have hchunk : ∀ p ∈ pairs,
      (p.1.toList.mapM fun input =>
        (Formulas.compress ae fe ie ch θ input.toList).map (· + β)) =
        some ((densP P θ β p.1).map fun q => q.eval x) := by
    intro p hp
    have hstep : (p.1.toList.mapM fun input =>
        (Formulas.compress ae fe ie ch θ input.toList).map (· + β)) =
        some (p.1.toList.map fun input =>
          (compP P θ input + C β).eval x) := by
      apply RowIds.mapM_some_map (l := p.1.toList)
      intro input hin
      have hc := compress_eq_eval_compP ae fe ie ch x θ P input
        (fun e he => h p hp input hin e he)
      rw [hc]
      simp
    rw [hstep]
    congr 1
    simp only [densP, List.map_map, Function.comp_def]
  have houter := RowIds.mapM_some_map
    (g := fun chunk : Array (Array (Expression (Fr p))) =>
      chunk.toList.mapM fun input =>
        (Formulas.compress ae fe ie ch θ input.toList).map (· + β))
    (f := fun chunk => (densP P θ β chunk).map fun q => q.eval x)
    (l := pairs.map Prod.fst)
    (fun chunk hmem => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      exact hchunk p hp)
  unfold Formulas.lookupDenominators
  have hpair : (arg.inputExpressionChunks.toList.zip hs).map Prod.fst =
      pairs.map Prod.fst := rfl
  rw [hpair]
  refine houter.trans ?_
  congr 1
  simp only [pairs, List.map_map, Function.comp_def]

/-- Component equalities from the derived `BEq` of a query pair. -/
private theorem beq_col_rot_components {q : Column × Rotation} {col : Column} {rot : Rotation}
    (h : (q == (col, rot)) = true) :
    q.1.index = col.index ∧ q.2.int = rot.int := by
  simp [BEq.beq, instBEqColumn.beq] at h
  exact ⟨h.1.1, h.2⟩

/-- A successful `findIdx?` gives an element of the array with the sought column index and
    rotation. -/
private theorem getQueryIndex_val
    {qs : Array (Column × Rotation)} {col : Column} {rot : Rotation} {idx : ℕ}
    (h : qs.toList.findIdx? (fun q => q == (col, rot)) = some idx) :
    ∃ q, qs[idx]? = some q ∧ q.1.index = col.index ∧ q.2.int = rot.int := by
  obtain ⟨hlt, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨qs.toList[idx], ?_, ?_, ?_⟩
  · rw [← Array.getElem?_toList, List.getElem?_eq_getElem hlt]
  · exact (beq_col_rot_components hpred).1
  · exact (beq_col_rot_components hpred).2

/-- **A permutation column evaluates to the environment's column polynomial at `x`** under
    true evaluation arrays for the erased environment. -/
theorem columnEval_eq_of_evalsTrue
    (env : PolyEnv (Fr p)) (cs : ConstraintSystem (Fr p)) (x : Fr p)
    (ae fe ie ch : Array (Fr p))
    (hE : EvalsTrue (env.eraseSimple cs) cs x ae fe ie ch)
    (col : Column) (idx : ℕ)
    (hok : cs.getAnyQueryIndex col Rotation.cur = .ok idx) :
    Permutation.columnEval cs col ae fe ie =
      .ok (((env.eraseSimple cs).colPoly col).eval x) := by
  unfold Permutation.columnEval
  rw [hok]
  dsimp only [bind, Except.bind]
  cases hct : col.columnType with
  | advice a =>
      have hfind : cs.adviceQueries.toList.findIdx?
          (fun q => q == (col, Rotation.cur)) = some idx := by
        unfold ConstraintSystem.getAnyQueryIndex ConstraintSystem.getAdviceQueryIndex at hok
        rw [hct] at hok
        dsimp only at hok
        cases hq : cs.adviceQueries.toList.findIdx? (fun q => q == (col, Rotation.cur)) with
        | none => simp [hq] at hok
        | some i =>
            simp only [hq] at hok
            exact congrArg some (Except.ok.inj hok)
      obtain ⟨q, harr, hqi, hqr⟩ := getQueryIndex_val hfind
      have hv := hE.advice idx q harr
      have hv' : ae[idx]? = some (((env.eraseSimple cs).advice col.index).eval x) := by
        rw [hv]
        have hrot : ((env.eraseSimple cs).ω ^ q.2.int * x) = x := by
          rw [hqr]
          simp [Rotation.int]
        rw [hrot, hqi]
      simp [Permutation.atIndex, hv', PolyEnv.colPoly, hct]
  | fixed =>
      have hfind : cs.fixedQueries.toList.findIdx?
          (fun q => q == (col, Rotation.cur)) = some idx := by
        unfold ConstraintSystem.getAnyQueryIndex ConstraintSystem.getFixedQueryIndex at hok
        rw [hct] at hok
        dsimp only at hok
        cases hq : cs.fixedQueries.toList.findIdx? (fun q => q == (col, Rotation.cur)) with
        | none => simp [hq] at hok
        | some i =>
            simp only [hq] at hok
            exact congrArg some (Except.ok.inj hok)
      obtain ⟨q, harr, hqi, hqr⟩ := getQueryIndex_val hfind
      have hv := hE.fixed idx q harr
      have hv' : fe[idx]? =
          some (((env.eraseSimple cs).fixed col.index).eval x) := by
        rw [hv]
        have hrot : ((env.eraseSimple cs).ω ^ q.2.int * x) = x := by
          rw [hqr]
          simp [Rotation.int]
        rw [hrot, hqi]
      simp [Permutation.atIndex, hv', PolyEnv.colPoly, hct]
  | «instance» =>
      have hfind : cs.instanceQueries.toList.findIdx?
          (fun q => q == (col, Rotation.cur)) = some idx := by
        unfold ConstraintSystem.getAnyQueryIndex ConstraintSystem.getInstanceQueryIndex at hok
        rw [hct] at hok
        dsimp only at hok
        cases hq : cs.instanceQueries.toList.findIdx? (fun q => q == (col, Rotation.cur)) with
        | none => simp [hq] at hok
        | some i =>
            simp only [hq] at hok
            exact congrArg some (Except.ok.inj hok)
      obtain ⟨q, harr, hqi, hqr⟩ := getQueryIndex_val hfind
      have hv := hE.inst idx q harr
      have hv' : ie[idx]? = some (((env.eraseSimple cs).inst col.index).eval x) := by
        rw [hv]
        have hrot : ((env.eraseSimple cs).ω ^ q.2.int * x) = x := by
          rw [hqr]
          simp [Rotation.int]
        rw [hrot, hqi]
      simp [Permutation.atIndex, hv', PolyEnv.colPoly, hct]

/-- The formula Lagrange triple is the basis evaluation of the permutation argument's three
    Lagrange polynomials at `x`. -/
theorem lagrangeOf_eq_lag_basis
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (τ : Fr p) (N : ℕ) (hK : KeyOf (P := P) C F τ N vk)
    (b : ℕ) (hbf : vk.cs.blindingFactors = .ok b) (x : Fr p)
    (hx : x ^ vk.n ≠ 1) :
    let tri := Formulas.lagrangeOf vk.domain b x
    tri.l0 = (Permutation.lag C.ω C.n 0).eval x ∧
    tri.lLast = (Permutation.lag C.ω C.n (C.n - (C.blinding + 1))).eval x ∧
    tri.lBlind = ∑ r ∈ Finset.Ico (C.n - C.blinding) C.n,
      (Permutation.lag C.ω C.n r).eval x := by
  obtain ⟨b', hb', hlt⟩ := hK.shape.blinding
  have hbeq : b' = b := by
    rw [hbf] at hb'
    exact (Except.ok.inj hb').symm
  have hxn : vk.n = 2 ^ C.k := by
    rw [VerifyingKey.n, hK.domain.rows]
  have hbn : b + 1 < 2 ^ C.k := by
    rw [hbeq, hxn] at hlt
    exact hlt
  have hx2 : x ^ 2 ^ C.k ≠ 1 := by
    rwa [← hxn]
  have hbl : C.blinding = b := by
    unfold Circuit.blinding
    rw [← hK.cs, hbf]
  have hL1 := lagrangeTriple_eq vk x b hbf
  rw [hxn] at hL1
  have hL2 := lagrangeTriple_eq_basis (vk := vk) (k := C.k) (b := b) (ω := C.ω)
    hK.domain hbf hbn x hx2
  have htri := Except.ok.inj (hL1.symm.trans hL2)
  refine ⟨?_, ?_, ?_⟩
  · change (Formulas.lagrangeOf vk.domain b x).l0 = _
    rw [htri]
    simp [Permutation.lag, Circuit.n]
  · change (Formulas.lagrangeOf vk.domain b x).lLast = _
    rw [htri]
    simp [Permutation.lag, Circuit.n, hbl]
  · change (Formulas.lagrangeOf vk.domain b x).lBlind = _
    rw [htri]
    simp [Permutation.lag, Circuit.n, hbl]

/-- A member of a zip has its first component in the left list. -/
private theorem mem_left_of_mem_zip {α β : Type} {l1 : List α} {l2 : List β} {p : α × β}
    (h : p ∈ l1.zip l2) : p.1 ∈ l1 := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h
  have hi1 : i < l1.length := by
    have hlen : i < (l1.zip l2).length := hi
    simp [List.length_zip] at hlen
    exact hlen.1
  rw [List.mem_iff_getElem]
  refine ⟨i, hi1, ?_⟩
  rw [List.getElem_zip] at hget
  simpa using congrArg Prod.fst hget

/-- The column polynomial of an environment with simple selectors erased is unchanged for a
    column that is not a simple selector. -/
theorem colPoly_eraseSimple_of_notSelector
    (env : PolyEnv (Fr p)) (cs : ConstraintSystem (Fr p)) (col : Column)
    (h : match col.columnType with
      | .fixed => cs.hasSimpleSelectorCol col.index = false
      | _ => True) :
    (env.eraseSimple cs).colPoly col = env.colPoly col := by
  unfold PolyEnv.colPoly PolyEnv.eraseSimple
  cases hct : col.columnType with
  | advice _ => rfl
  | fixed =>
      simp only [hct] at h
      simp [h]
  | «instance» => rfl

/-- **The formula value of one lookup is the evaluation of its identity polynomials.**  The
    expressions of the lookup are assumed readable and free of simple selectors, and every value
    read is the evaluation at `x` of the corresponding polynomial. -/
theorem lookupValues_eq_lookupPolys
    (env : PolyEnv (Fr p)) (cs : ConstraintSystem (Fr p)) (x : Fr p)
    (ae fe ie ch : Array (Fr p))
    (hE : EvalsTrue (env.eraseSimple cs) cs x ae fe ie ch)
    (tri : LagrangeTriple (Fr p)) (θ β : Fr p)
    (arg : LogupChunkedArgument (Fr p))
    (ev : Fr p × List (Fr p) × Fr p × Fr p)
    (l0 lLast lBlind Z Zω m : (Fr p)[X]) (hs : List (Fr p)[X])
    (hread : ∀ e : Expression (Fr p),
      (e = arg.selector ∨ e ∈ arg.tableExpressions.toList ∨
        ∃ c ∈ arg.inputExpressionChunks.toList, ∃ input ∈ c.toList, e ∈ input.toList) →
      e.readable cs = true)
    (hns : ∀ e : Expression (Fr p),
      (e = arg.selector ∨ e ∈ arg.tableExpressions.toList ∨
        ∃ c ∈ arg.inputExpressionChunks.toList, ∃ input ∈ c.toList, e ∈ input.toList) →
      noSimple cs e = true)
    (hl0 : tri.l0 = l0.eval x) (hlLast : tri.lLast = lLast.eval x)
    (hlBlind : tri.lBlind = lBlind.eval x)
    (hZ : ev.2.2.1 = Z.eval x) (hZω : ev.2.2.2 = Zω.eval x)
    (hm : ev.1 = m.eval x) (hh : ev.2.1 = hs.map (eval x)) :
    Formulas.lookupValues ae fe ie ch tri θ β arg ev =
      some ((lookupPolys (denotePoly env) θ β l0 lLast lBlind Z Zω m hs arg).map (eval x)) := by
  let P : Expression (Fr p) → (Fr p)[X] := denotePoly env
  let chunks := arg.inputExpressionChunks.toList
  let pairs := chunks.zip hs
  have htable : Formulas.compress ae fe ie ch θ arg.tableExpressions.toList =
      some ((compP P θ arg.tableExpressions).eval x) := by
    apply compress_eq_eval_compP ae fe ie ch x θ P arg.tableExpressions
    intro e he
    exact evalE_eq_denote_env env cs x ae fe ie ch hE e
      (hread e (Or.inr (Or.inl he))) (hns e (Or.inr (Or.inl he)))
  have hsel : Formulas.evalE ae fe ie ch arg.selector = some ((P arg.selector).eval x) :=
    evalE_eq_denote_env env cs x ae fe ie ch hE arg.selector
      (hread _ (Or.inl rfl)) (hns _ (Or.inl rfl))
  have hden : Formulas.lookupDenominators ae fe ie ch θ β arg ev.2.1 =
      some (pairs.map fun p => (densP P θ β p.1).map (eval x)) := by
    have h0 := lookupDenominators_eq_map_eval_densP ae fe ie ch x θ β P arg ev.2.1
      (by
        intro p hp input hin e he
        have hp1 : p.1 ∈ arg.inputExpressionChunks.toList := mem_left_of_mem_zip hp
        exact evalE_eq_denote_env env cs x ae fe ie ch hE e
          (hread e (Or.inr (Or.inr ⟨p.1, hp1, input, hin, he⟩)))
          (hns e (Or.inr (Or.inr ⟨p.1, hp1, input, hin, he⟩))))
    rw [hh] at h0 ⊢
    rw [h0]
    congr 1
    rw [List.zip_map_right]
    simp [List.map_map, Function.comp_def, pairs, chunks]
  rcases ev with ⟨mval, hsl, zx, zwx⟩
  simp only at hm hh hZ hZω hden
  subst mval
  subst hsl
  subst zx
  subst zwx
  have hden' : Formulas.lookupDenominators ae fe ie ch θ β arg (hs.map (eval x)) =
      some (pairs.map fun p => (densP P θ β p.1).map (eval x)) := hden
  have hzip : ((hs.map (eval x)).zip
      (pairs.map fun p => (densP P θ β p.1).map (eval x))) =
      pairs.map fun p => (p.2.eval x, (densP P θ β p.1).map (eval x)) := by
    have h1 := RowIds.zip_snd_dens_of_pairs chunks hs
      (fun c : Array (Array (Expression (Fr p))) => (densP P θ β c).map (eval x))
    dsimp only [pairs]
    rw [List.zip_map_left, h1, List.map_map]
    simp [List.map_map, Function.comp_def]
  unfold Formulas.lookupValues
  dsimp only
  rw [htable, hsel, hden']
  simp only [Option.bind_some, Bind.bind, Option.bind]
  congr 1
  have hfirst : (tri.l0 + tri.lLast) * Z.eval x = ((l0 + lLast) * Z).eval x := by
    rw [hl0, hlLast]; simp
  have hsum_poly : ∀ (L : List (Fr p)[X]),
      (L.sum).eval x = (L.map (eval x)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons q L ih => simp [Polynomial.eval_add, ih]
  have hhz : ((hs.map (eval x)).zip
      (pairs.map fun p => (densP P θ β p.1).map (eval x))).map Prod.fst =
      pairs.map fun p => p.2.eval x := by
    rw [hzip, List.map_map]
    apply List.map_congr_left
    intro p _
    rfl
  have hhelpers :
      ((hs.map (eval x)).zip
        (pairs.map fun p => (densP P θ β p.1).map (eval x))).map (fun (h, fs) =>
          h * fs.prod - ((List.range fs.length).map fun j => (fs.eraseIdx j).prod).sum) =
      pairs.map fun p =>
        (p.2 * (densP P θ β p.1).prod -
          Midfall.Proofs.Algebra.Stages.othersSum (densP P θ β p.1)).eval x := by
    rw [hzip, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_def]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, eval_list_prod, eval_othersSum]
    rw [← RowIds.sum_eraseIdx_eq_othersSum ((densP P θ β p.1).map (eval x))]
  have hlast :
      ((Zω.eval x - Z.eval x - (P arg.selector).eval x *
          (((hs.map (eval x)).zip
            (pairs.map fun p => (densP P θ β p.1).map (eval x))).map Prod.fst).sum) *
          ((compP P θ arg.tableExpressions).eval x + β) + m.eval x) *
        (1 - (tri.lLast + tri.lBlind)) =
      (((Zω - Z - P arg.selector * (pairs.map Prod.snd).sum) *
          (compP P θ arg.tableExpressions + C β) + m) *
        (1 - (lLast + lBlind))).eval x := by
    rw [hhz, hlLast, hlBlind]
    have hsum_eval : ((pairs.map Prod.snd).sum).eval x =
        (pairs.map fun p => p.2.eval x).sum := by
      rw [hsum_poly, List.map_map]
      simp [Function.comp_def]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_C]
    rw [hsum_eval]
  simp only [lookupPolys, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, hfirst, hhelpers, hlast]
  rfl

/-- **The formula value of one trash argument is the evaluation of its trash identity.** -/
theorem trashValues_eq_trashIdentity
    (env : PolyEnv (Fr p)) (cs : ConstraintSystem (Fr p)) (x : Fr p)
    (ae fe ie ch : Array (Fr p))
    (hE : EvalsTrue (env.eraseSimple cs) cs x ae fe ie ch)
    (r : Fr p) (arg : TrashArgument (Fr p)) (t : (Fr p)[X]) (te : Fr p)
    (hread : ∀ e : Expression (Fr p),
      (e = arg.selector ∨ e ∈ arg.constraintExpressions.toList) → e.readable cs = true)
    (hns : ∀ e : Expression (Fr p),
      (e = arg.selector ∨ e ∈ arg.constraintExpressions.toList) → noSimple cs e = true)
    (ht : te = t.eval x) :
    Formulas.trashValues ae fe ie ch r arg te =
      some ((trashIdentity env arg r t).eval x) := by
  have hread' : arg.selector.readable cs = true ∧
      ∀ c ∈ arg.constraintExpressions, c.readable cs = true := by
    refine ⟨hread _ (Or.inl rfl), fun c hc => hread c (Or.inr ?_)⟩
    simpa using hc
  have hns' : noSimple cs arg.selector = true ∧
      ∀ c ∈ arg.constraintExpressions, noSimple cs c = true := by
    refine ⟨hns _ (Or.inl rfl), fun c hc => hns c (Or.inr ?_)⟩
    simpa using hc
  have htex : Trash.expressions (⟨te⟩ : Trash.Eval (Fr p)) arg r ae fe ie ch =
      .ok #[((trashIdentity env arg r t).eval x)] := by
    apply trash_expressions_eq_identity env cs arg r x (⟨te⟩ : Trash.Eval (Fr p)) t
      ae fe ie ch hE hread' hns'
    simpa using ht
  obtain ⟨v, hv, hes⟩ := RowIds.trash_ok ae fe ie ch r arg (⟨te⟩ : Trash.Eval (Fr p))
    #[((trashIdentity env arg r t).eval x)] htex
  have hv_eq : v = (trashIdentity env arg r t).eval x := by
    have h := congrArg (fun a : Array (Fr p) => a.toList) hes
    simp at h
    exact h.symm
  rw [hv, hv_eq]

/-- **The formula permutation values are the evaluations at `x` of the permutation identity
    polynomials.** -/
theorem permValues_eq_permIdentitiesC
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (τ : Fr p) (N : ℕ) (hK : KeyOf (P := P) C F τ N vk)
    (env : PolyEnv (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (ch : Challenges (Fr p)) (b : ℕ) (hbf : vk.cs.blindingFactors = .ok b)
    (hx : ch.x ^ vk.n ≠ 1)
    (ae fe ie : Array (Fr p)) (sig pe : List (Fr p))
    (hE : EvalsTrue (env.eraseSimple C.cs) C.cs ch.x ae fe ie ch.user)
    (hsig_len : sig.length = C.cs.permutation.columns.size)
    (hsig : ∀ j < C.cs.permutation.columns.size,
      sig.getD j 0 = (C.sigmaPoly j).eval ch.x)
    (hperm : ∀ i < permSetsC C,
      pe.getD (3 * i) 0 = (polys (idxPermProdC C i)).eval ch.x ∧
      pe.getD (3 * i + 1) 0 = (polys (idxPermProdC C i)).eval (C.ω * ch.x) ∧
      (i + 1 < permSetsC C →
        pe.getD (3 * i + 2) 0 =
          (polys (idxPermProdC C i)).eval (C.ω⁻¹ ^ (C.blinding + 1) * ch.x)))
    (hcol : ∀ j : Fin C.cs.permutation.columns.size,
      ∃ idx, C.cs.getAnyQueryIndex (C.cs.permutation.columns[j]) Rotation.cur = .ok idx)
    (delta : Fr p) (hD : delta = C.δ) :
    Formulas.permValues C.cs (circDeg C) (permSetsC C) pe sig ae fe ie
      (Formulas.lagrangeOf vk.domain b ch.x) ch.β ch.γ ch.x delta =
    some ((permIdentitiesC env C polys ch).map (eval ch.x)) := by
  subst delta
  obtain ⟨b', hb', hlt⟩ := hK.shape.blinding
  have hbeq : b' = b := by
    rw [hbf] at hb'
    exact (Except.ok.inj hb').symm
  have hxn : vk.n = C.n := by
    rw [VerifyingKey.n, hK.domain.rows, Circuit.n]
  have hbl : C.blinding = b := by
    unfold Circuit.blinding
    rw [← hK.cs, hbf]
  have hbn : b + 1 < C.n := by
    rw [hbeq, hxn] at hlt
    exact hlt
  have hxn' : ch.x ^ C.n ≠ 1 := by rwa [← hxn]
  have hdeg : 3 ≤ circDeg C := by
    have h := hK.shape.trace.degree
    unfold circDeg
    rw [← hK.cs, hK.degree]
    exact h
  have hL : 0 < circDeg C - 2 := by omega
  let P : PermPolys (Fr p) C.cs.permutation.columns.size := permPolysC env C polys
  let sigArr : Array (Fr p) := sig.toArray
  let pc : Permutation.CommonEvaluated (Fr p) := { permutationEvals := sigArr }
  let sets : Array (Permutation.SetEvaluated (Fr p)) := (permSetsOf pe (permSetsC C)).toArray
  have hcol' : ∀ j : Fin C.cs.permutation.columns.size,
      Permutation.columnEval C.cs (C.cs.permutation.columns[j]) ae fe ie =
        .ok ((P.col j).eval ch.x) := by
    intro j
    obtain ⟨idx, hok⟩ := hcol j
    have hce := columnEval_eq_of_evalsTrue env C.cs ch.x ae fe ie ch.user hE
      (C.cs.permutation.columns[j]) idx hok
    rw [hce]
    congr 1
    have hmem : C.cs.permutation.columns[j] ∈ C.cs.permutation.columns := by
      rw [← Array.mem_toList_iff]
      have hmemL : C.cs.permutation.columns.toList[j.val]'(by simpa using j.isLt) ∈
          C.cs.permutation.columns.toList := List.getElem_mem _
      simpa [Array.getElem_toList] using hmemL
    have hnot : match (C.cs.permutation.columns[j]).columnType with
        | .fixed => C.cs.hasSimpleSelectorCol (C.cs.permutation.columns[j]).index = false
        | _ => True := by
      have hns := hK.perm.noSelector (C.cs.permutation.columns[j]) hmem
      cases hct : (C.cs.permutation.columns[j]).columnType <;> simp_all
    have hpoly := colPoly_eraseSimple_of_notSelector env C.cs (C.cs.permutation.columns[j]) hnot
    simp only [P, permPolysC, hpoly]
    rfl
  have hsig_arr : sigArr = Array.ofFn fun j : Fin C.cs.permutation.columns.size =>
      (P.sigma j).eval ch.x := by
    apply Array.ext
    · simp [sigArr, hsig_len]
    · intro i h1 h2
      have hi : i < C.cs.permutation.columns.size := by simpa [sigArr] using h2
      have hi' : i < sig.length := by simpa [hsig_len] using hi
      have hiA : i < sig.toArray.size := by simpa using hi'
      rw [List.getElem_toArray hiA]
      simp only [Array.getElem_ofFn]
      have hR : (P.sigma ⟨i, hi⟩).eval ch.x = (C.sigmaPoly i).eval ch.x := rfl
      rw [hR]
      have hsig_i := hsig i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] at hsig_i
      exact hsig_i
  have hsets : sets = Array.ofFn (n := permSetsC C) fun s : Fin (permSetsC C) =>
      { permutationProductEval := (P.z s).eval ch.x
        permutationProductNextEval := (P.z s).eval (C.ω * ch.x)
        permutationProductLastEval :=
          if (s : ℕ) + 1 < permSetsC C then
            some ((P.z s).eval (C.ω⁻¹ ^ (C.blinding + 1) * ch.x)) else none } := by
    apply Array.toList_inj.mp
    simp only [sets, Array.toList_ofFn, permSetsOf]
    simp
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < permSetsC C := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hp := hperm i hi
      simp only [List.getD_eq_getElem?_getD, inv_pow] at hp ⊢
      simp only [P, permPolysC]
      rw [hp.1, hp.2.1]
      by_cases hlast : i + 1 < permSetsC C
      · simp only [hlast, ite_true, hp.2.2 hlast]
      · simp only [hlast, ite_false]
  have htri := lagrangeOf_eq_lag_basis F vk C τ N hK b hbf ch.x hx
  have hl0 : (Formulas.lagrangeOf vk.domain b ch.x).l0 =
      (Permutation.lag C.ω C.n 0).eval ch.x := htri.1
  have hlLast : (Formulas.lagrangeOf vk.domain b ch.x).lLast =
      (Permutation.lag C.ω C.n (C.n - (C.blinding + 1))).eval ch.x := htri.2.1
  have hlBlind : (Formulas.lagrangeOf vk.domain b ch.x).lBlind =
      ∑ r ∈ Finset.Ico (C.n - C.blinding) C.n,
        (Permutation.lag C.ω C.n r).eval ch.x := htri.2.2
  have hexpr := expressions_eq_eval C.cs (circDeg C) C.n C.blinding
    (permSetsC C) C.ω C.δ P ae fe ie sigArr sets
    (Formulas.lagrangeOf vk.domain b ch.x).l0
    (Formulas.lagrangeOf vk.domain b ch.x).lLast
    (Formulas.lagrangeOf vk.domain b ch.x).lBlind ch.β ch.γ ch.x
    hL (by omega) rfl hcol' hsig_arr hsets hl0 hlLast hlBlind
  have hexpr' : Permutation.expressions C.cs (circDeg C) sets pc ae fe ie
      (Formulas.lagrangeOf vk.domain b ch.x).l0
      (Formulas.lagrangeOf vk.domain b ch.x).lLast
      (Formulas.lagrangeOf vk.domain b ch.x).lBlind ch.β ch.γ ch.x C.δ =
      .ok ((permIdentitiesC env C polys ch).map (eval ch.x)).toArray := by
    simpa [pc, sigArr, permIdentitiesC] using hexpr
  have hres := RowIds.perm_ok C.cs (circDeg C) (permSetsC C) pe sig ae fe ie
    (Formulas.lagrangeOf vk.domain b ch.x) ch.β ch.γ ch.x C.δ sets pc
    ((permIdentitiesC env C polys ch).map (eval ch.x)).toArray hL rfl rfl hexpr'
  simpa [pc] using hres

/-- A successful `Option` walk succeeds on each element. -/
private theorem mapM_option_some_of_some {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM g = some ys → ∀ a ∈ l, ∃ b, g a = some b
  | [], _, _, _, ha => by simp at ha
  | a :: l, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : g a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM g with
      | none => simp [ha, hl] at h
      | some bs =>
        have hy : ys = b :: bs := by simpa [ha, hl] using h.symm
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨b, ha⟩
        · exact mapM_option_some_of_some hl x hx'

/-- A column member of a list lies in the window of its chunk. -/
private theorem mem_drop_take_div {α : Type} (l : List α) {L : ℕ} (hL : 0 < L) {j : ℕ}
    (hj : j < l.length) : l[j] ∈ (l.drop (j / L * L)).take L := by
  rw [List.mem_iff_getElem]
  refine ⟨j % L, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]
    have hmod := Nat.mod_lt j hL
    have hdm := Nat.div_add_mod j L
    rw [mul_comm] at hdm
    omega
  · rw [List.getElem_take, List.getElem_drop]
    have hdm := Nat.div_add_mod j L
    rw [mul_comm] at hdm
    simp only [hdm]

/-- A successful `Formulas.columnValue` gives a successful `Permutation.columnEval`. -/
private theorem exists_columnEval_of_columnValue {cs : ConstraintSystem (Fr p)} {c : Column}
    {ae fe ie : Array (Fr p)} {v : Fr p}
    (h : Formulas.columnValue cs ae fe ie c = some v) :
    ∃ idx, cs.getAnyQueryIndex c Rotation.cur = .ok idx ∧
      Permutation.columnEval cs c ae fe ie = .ok v := by
  unfold Formulas.columnValue at h
  cases hq : cs.getAnyQueryIndex c Rotation.cur with
  | error _ => simp [hq] at h
  | ok idx =>
    simp only [hq] at h
    refine ⟨idx, rfl, ?_⟩
    unfold Permutation.columnEval
    rw [hq]
    dsimp only [bind, Except.bind]
    cases hct : c.columnType with
    | advice a =>
        simp only [hct] at h
        simp only [hct, Permutation.atIndex]
        rw [h]
    | fixed =>
        simp only [hct] at h
        simp only [hct, Permutation.atIndex]
        rw [h]
    | «instance» =>
        simp only [hct] at h
        simp only [hct, Permutation.atIndex]
        rw [h]

/-- **Every column read by a successful `Formulas.permValues` evaluates.** -/
theorem permValues_columns_ok
    (cs : ConstraintSystem (Fr p)) (deg k : ℕ) (pe sig : List (Fr p))
    (ae fe ie : Array (Fr p)) (tri : LagrangeTriple (Fr p)) (β γ x δ : Fr p)
    (ps : List (Fr p))
    (hL : 0 < deg - 2)
    (hk : k = Formulas.permValues.numChunks cs.permutation.columns.toList.length (deg - 2))
    (hs : sig.length = cs.permutation.columns.size)
    (hps : Formulas.permValues cs deg k pe sig ae fe ie tri β γ x δ = some ps) :
    ∀ col ∈ cs.permutation.columns.toList, ∃ v, Formulas.columnValue cs ae fe ie col = some v := by
  let L := deg - 2
  let cols := cs.permutation.columns.toList
  let N := Formulas.permValues.numChunks cols.length L
  let nc := min k (min (Formulas.permValues.numChunks cols.length L)
    (Formulas.permValues.numChunks sig.length L))
  have hnc : nc = N := by
    have hN : Formulas.permValues.numChunks sig.length L = N := by
      simp only [Formulas.permValues.numChunks, N, cols, hs, Array.length_toList, L]
    have hk' : k = N := by
      simp only [N, Formulas.permValues.numChunks, cols, L]
      exact hk
    have hNdef : N = Formulas.permValues.numChunks cols.length L := rfl
    simp only [nc, hN, hk', ← hNdef]
    simp
  have hL' : deg - 2 ≠ 0 := by omega
  unfold Formulas.permValues at hps
  dsimp only at hps
  rw [if_neg hL'] at hps
  simp only [Option.bind_eq_bind] at hps
  obtain ⟨prods, hprods, hps'⟩ := Option.bind_eq_some_iff.mp hps
  have hbody : ∀ c ∈ List.range nc, ∀ col ∈ (cols.drop (c * L)).take L,
      ∃ v, Formulas.columnValue cs ae fe ie col = some v := by
    intro c hc col hcol
    obtain ⟨b, hb⟩ := mapM_option_some_of_some hprods c hc
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨vs, hvs, -⟩ := hb
    obtain ⟨v, hv⟩ := mapM_option_some_of_some hvs col hcol
    exact ⟨v, hv⟩
  intro col hcol
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hcol
  have hLpos : 0 < L := hL
  have hle : cols.length ≤ N * L := by
    have hmod := Nat.mod_lt (cols.length + L - 1) hLpos
    have hdm := Nat.div_add_mod (cols.length + L - 1) L
    rw [mul_comm] at hdm
    simp only [N, Formulas.permValues.numChunks]
    omega
  have hdiv : j / L < N := by
    rw [Nat.div_lt_iff_lt_mul hLpos]
    exact lt_of_lt_of_le hj hle
  have hlt_nc : j / L < nc := by
    rw [hnc]
    exact hdiv
  have hmem := mem_drop_take_div cols hLpos hj
  refine hbody (j / L) (List.mem_range.mpr hlt_nc) col ?_
  rw [← hget]
  exact hmem

/-- All slots of `evalReads` are scalar slots. -/
theorem evalReads_all_fr (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    ∀ s ∈ evalReads vk F, s = WireSlot.fr := by
  intro s hs
  unfold evalReads at hs
  simp only [List.mem_append, List.mem_flatMap, List.mem_replicate] at hs
  rcases hs with (((((hs | hs) | hs) | hs) | hs) | hs) | ⟨n, _, hs⟩ <;> simp_all

/-- Length of `scalarsOf` of a list whose messages are all scalars. -/
private theorem scalarsOf_length_of_all_fr {ms : List (Msg (Fr p) G₁)}
    (h : ∀ m ∈ ms, ∃ x, m = Msg.fr x) :
    (scalarsOf (G₁ := G₁) ms).length = ms.length := by
  have hf : ∀ (l : List (Msg (Fr p) G₁)), (∀ m ∈ l, ∃ x, m = Msg.fr x) →
      (l.filterMap fun m => match m with
        | .fr s => some s
        | .g1 _ => none).length = l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons m l ih =>
        intro hl
        obtain ⟨x, rfl⟩ := hl m (by simp)
        have hrest : ∀ m' ∈ l, ∃ y, m' = Msg.fr y := fun m' hm' => hl m' (by simp [hm'])
        simp [ih hrest]
  unfold scalarsOf
  exact hf ms h

/-- **The parsed evaluations have the schedule's evaluation length.** -/
theorem parse_evals_length (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (ms : List (Msg (Fr p) G₁)) (hms : ms.map Msg.slot = schedule vk F) :
    (Abs.parse vk F ms).evals.length = (evalReads vk F).length := by
  set nC := (commitReads vk F).length
  set nE := (evalReads vk F).length
  let sl := (ms.drop nC).take nE
  have hslot : sl.map Msg.slot = evalReads vk F := by
    have h1 : (ms.drop nC).map Msg.slot = (schedule vk F).drop nC := by
      rw [← hms, List.map_drop]
    have h2 : (schedule vk F).drop nC = evalReads vk F ++ openReads (pointSetCount vk F) := by
      unfold schedule
      rw [show nC = (commitReads vk F).length from rfl]
      rw [List.append_assoc, List.drop_left]
    calc sl.map Msg.slot = ((ms.drop nC).map Msg.slot).take nE := by
          simp [sl, List.map_take]
      _ = ((schedule vk F).drop nC).take nE := by rw [h1]
      _ = (evalReads vk F ++ openReads (pointSetCount vk F)).take nE := by rw [h2]
      _ = evalReads vk F := List.take_left
  have hall : ∀ m ∈ sl, ∃ x, m = Msg.fr x := by
    intro m hm
    have hmem : Msg.slot m ∈ sl.map Msg.slot := List.mem_map_of_mem (f := Msg.slot) hm
    rw [hslot] at hmem
    have hfr := evalReads_all_fr vk F _ hmem
    cases m with
    | g1 _ => simp [Msg.slot] at hfr
    | fr x => exact ⟨x, rfl⟩
  have hlen : sl.length = nE := by
    have hmslen : ms.length = (schedule vk F).length := by
      simpa using congrArg List.length hms
    have hsch : (schedule vk F).length =
        nC + nE + (openReads (pointSetCount vk F)).length := by
      unfold schedule nC nE
      simp [List.length_append]
      omega
    have hmslen2 : ms.length = nC + nE + (openReads (pointSetCount vk F)).length := by
      rw [hmslen, hsch]
    simp only [sl, List.length_take, List.length_drop]
    omega
  change (scalarsOf sl).length = nE
  rw [scalarsOf_length_of_all_fr hall, hlen]

/-- **The trash evaluations of `splitEvals` have one entry per trash argument** when the
    evaluations have their scheduled length. -/
theorem splitEvals_trash_length (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (evals : List (Fr p)) (hlen : evals.length = (evalReads vk F).length) :
    (Formulas.splitEvals vk F evals).trash.length = vk.cs.trashcans.size := by
  have hbase : (committedInstanceEvals vk F) + vk.cs.adviceQueries.size + fixedEvals vk +
      vk.permutation.commitments.size + permEvals (permSets vk) +
      ((helperCounts vk).map (· + 3)).sum + vk.cs.trashcans.size =
      (evalReads vk F).length := by
    unfold evalReads
    simp only [List.length_append, List.length_replicate, List.length_flatMap]
  simp only [Formulas.splitEvals, List.length_take, List.length_drop]
  have hge : ((helperCounts vk).map (· + 3)).sum ≤
      evals.length - (committedInstanceEvals vk F + vk.cs.adviceQueries.size +
        fixedEvals vk + vk.permutation.commitments.size + permEvals (permSets vk)) := by
    omega
  omega

/-- Pointwise values of a successful `Option` walk. -/
private theorem mapM_some_get? {α β : Type} {F : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM F = some ys →
      ys.length = l.length ∧
        ∀ i (hi : i < l.length), ∃ y, F l[i] = some y ∧ ys[i]? = some y
  | [], ys, h => by
      simp [pure, Except.pure] at h
      subst h
      exact ⟨rfl, fun i hi => by simp at hi⟩
  | a :: l, ys, h => by
      rw [List.mapM_cons] at h
      cases ha : F a with
      | none => simp [ha] at h
      | some b =>
        cases hl : l.mapM F with
        | none => simp [ha, hl] at h
        | some bs =>
          have hy : ys = b :: bs := by simpa [ha, hl] using h.symm
          subst ys
          obtain ⟨hlenl, hgetl⟩ := mapM_some_get? (F := F) hl
          refine ⟨by simp [hlenl], fun i hi => ?_⟩
          cases i with
          | zero => exact ⟨b, ha, rfl⟩
          | succ i =>
              have hi' : i < l.length := by simpa using hi
              obtain ⟨y, hyF, hy⟩ := hgetl i hi'
              exact ⟨y, by simpa using hyF, by simpa using hy⟩

/-- **The trash values of the formula are the trash identities' evaluations.** -/
theorem trashValues_eq_trashIdentitiesC
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (τ : Fr p) (N : ℕ) (hK : KeyOf (P := P) C F τ N vk)
    (env : PolyEnv (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (ch : Challenges (Fr p)) (pr : Abs.Proof (Fr p) G₁)
    (ae fe ie : Array (Fr p))
    (hE : EvalsTrue (env.eraseSimple C.cs) C.cs ch.x ae fe ie ch.user)
    (tr : List (Fr p))
    (hlen : (Formulas.splitEvals vk F pr.evals).trash.length = C.cs.trashcans.size)
    (htr : List.mapM (fun x : Fr p × TrashArgument (Fr p) =>
        Formulas.trashValues ae fe ie ch.user ch.trash x.2 x.1)
        ((Formulas.splitEvals vk F pr.evals).trash.zip C.cs.trashcans.toList) = some tr)
    (htev : ∀ i < C.cs.trashcans.size,
        (Formulas.splitEvals vk F pr.evals).trash.getD i 0 =
          (polys (idxTrashC C i)).eval ch.x) :
    tr = (trashIdentitiesC env C polys ch.trash).map (eval ch.x) := by
  let te := (Formulas.splitEvals vk F pr.evals).trash
  let args := C.cs.trashcans.toList
  let tfun : Fin C.cs.trashcans.size → (Fr p)[X] :=
    fun i => polys (idxTrashC C i.1)
  have hread_arg : ∀ arg ∈ args, ∀ e : Expression (Fr p),
      (e = arg.selector ∨ e ∈ arg.constraintExpressions.toList) →
        e.readable C.cs = true := by
    intro arg harg e he
    apply hK.queries e
    simp only [Midfall.Spec.quotientPolys, List.mem_append, List.mem_flatMap]
    refine Or.inr ?_
    refine ⟨arg, harg, ?_⟩
    rcases he with rfl | hm
    · simp
    · simp [hm]
  have hns_arg : ∀ arg ∈ args, ∀ e : Expression (Fr p),
      (e = arg.selector ∨ e ∈ arg.constraintExpressions.toList) →
        noSimple C.cs e = true := by
    intro arg harg e he
    have hs := hK.selectors.2.2 arg (Array.mem_toList_iff.mp harg)
    rcases he with rfl | hm
    · exact hs.1
    · exact hs.2 e (Array.mem_toList_iff.mp (by simpa using hm))
  have hzip_len : (te.zip args).length = args.length := by
    rw [List.length_zip]
    exact min_eq_right (by
      show C.cs.trashcans.toList.length ≤ (Formulas.splitEvals vk F pr.evals).trash.length
      rw [hlen]
      simp)
  have hargs_len : args.length = C.cs.trashcans.size := by simp [args]
  obtain ⟨htr_len, htr_get⟩ := mapM_some_get? htr
  have htr_len' : tr.length = args.length := htr_len.trans hzip_len
  apply List.ext_getElem
  · simp [trashIdentitiesC, trashIdentities, htr_len', hargs_len]
  · intro i h1 h2
    have hiZip : i < (te.zip args).length := by rw [← htr_len]; simpa using h1
    have hiArgs : i < args.length := by rwa [← hzip_len]
    have hiTrash : i < C.cs.trashcans.size := by simpa [hargs_len] using hiArgs
    have hiTe' : i < te.length := by
      have hle : (te.zip args).length ≤ te.length := by rw [List.length_zip]; exact min_le_left _ _
      exact lt_of_lt_of_le hiZip hle
    obtain ⟨y, hyF, hytr⟩ := htr_get i hiZip
    have hzipget := List.getElem_zip (l := te) (l' := args) (i := i) (h := hiZip)
    have hyPair : Formulas.trashValues ae fe ie ch.user ch.trash (args[i]'hiArgs)
        (te[i]'hiTe') = some y := by
      change Formulas.trashValues ae fe ie ch.user ch.trash
        (te.zip args)[i].2 (te.zip args)[i].1 = some y at hyF
      rw [hzipget] at hyF
      exact hyF
    have hargx : (args[i]'hiArgs) ∈ args := List.getElem_mem hiArgs
    have htei : (te[i]'hiTe') = (tfun ⟨i, hiTrash⟩).eval ch.x := by
      have hgetd : te.getD i 0 = (te[i]'hiTe') := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiTe']
        rfl
      rw [← hgetd]
      simpa [tfun, hiTrash] using htev i hiTrash
    have hval := trashValues_eq_trashIdentity env C.cs ch.x ae fe ie ch.user hE
      ch.trash (args[i]'hiArgs) (tfun ⟨i, hiTrash⟩) (te[i]'hiTe')
      (fun e he => hread_arg _ hargx e he)
      (fun e he => hns_arg _ hargx e he)
      htei
    have hy_eq : y = (trashIdentity env (args[i]'hiArgs) ch.trash
        (tfun ⟨i, hiTrash⟩)).eval ch.x := by
      rw [hval] at hyPair
      exact (Option.some.inj hyPair).symm
    have hytr' : tr[i] = y := by
      rw [List.getElem?_eq_getElem h1] at hytr
      exact Option.some.inj hytr
    rw [hytr', hy_eq]
    simp only [trashIdentitiesC, trashIdentities, List.getElem_map, List.getElem_ofFn]
    have harg_eq : args[i]'hiArgs = C.cs.trashcans[i]'hiTrash := by
      simp [args]
    rw [harg_eq]
    rfl

/-- Length of `Formulas.cut` is the number of block sizes. -/
private theorem cut_length {α : Type} : ∀ (ks : List ℕ) (l : List α),
    (Formulas.cut ks l).length = ks.length
  | [], _ => rfl
  | k :: ks, l => by
      simp [Formulas.cut, cut_length ks]

/-- The lookup values of `splitEvals` have one entry per lookup (whatever the evaluations). -/
theorem splitEvals_lookups_length (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (evals : List (Fr p)) :
    (Formulas.splitEvals vk F evals).lookups.length = vk.cs.lookups.size := by
  unfold Formulas.splitEvals
  dsimp only
  simp only [List.length_map, List.length_zip]
  rw [cut_length]
  simp only [List.length_map]
  rw [min_self, helperCounts]
  simp

/-- The fields of a successful chunking: selector and table are unchanged, the inputs
    concatenate back. -/
theorem chunkByDegree_fields {F : Type} {l : LogupBatchedArgument F} {deg : ℕ}
    {cl : LogupChunkedArgument F} (h : l.chunkByDegree deg = .ok cl) :
    cl.selector = l.selector ∧ cl.tableExpressions = l.tableExpressions ∧
      (cl.inputExpressionChunks.toList.map Array.toList).flatten = l.inputExpressions.toList := by
  refine ⟨?_, ?_, chunkByDegree_flatten h⟩
  · unfold LogupBatchedArgument.chunkByDegree at h
    obtain ⟨nb, _, h⟩ := Midfall.Proofs.bind_ok h
    obtain ⟨cs, _, h⟩ := Midfall.Proofs.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h]
  · unfold LogupBatchedArgument.chunkByDegree at h
    obtain ⟨nb, _, h⟩ := Midfall.Proofs.bind_ok h
    obtain ⟨cs, _, h⟩ := Midfall.Proofs.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h]

/-- An `Except.toOption = some` is an `ok`. -/
private theorem eq_ok_of_toOption {α ε : Type} {x : Except ε α} {a : α}
    (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | error _ => simp at h
  | ok b =>
      simp only [Except.toOption, Option.some.injEq] at h
      rw [h]

/-- **The lookup values of the formula are the lookup identities' evaluations.** -/
theorem lookupValues_eq_lookupIdentitiesC
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (τ : Fr p) (N : ℕ) (hK : KeyOf (P := P) C F τ N vk)
    (env : PolyEnv (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (ch : Challenges (Fr p)) (pr : Abs.Proof (Fr p) G₁)
    (ae fe ie : Array (Fr p)) (tri : LagrangeTriple (Fr p))
    (hE : EvalsTrue (env.eraseSimple C.cs) C.cs ch.x ae fe ie ch.user)
    (hl0 : tri.l0 = (Permutation.lag C.ω C.n 0).eval ch.x)
    (hlLast : tri.lLast = (Permutation.lag C.ω C.n (C.n - (C.blinding + 1))).eval ch.x)
    (hlBlind : tri.lBlind = ∑ r ∈ Finset.Ico (C.n - C.blinding) C.n,
      (Permutation.lag C.ω C.n r).eval ch.x)
    (chunked : List (LogupChunkedArgument (Fr p))) (lk : List (List (Fr p)))
    (hchunk : List.mapM (fun l : LogupBatchedArgument (Fr p) =>
        (l.chunkByDegree (circDeg C)).toOption) C.cs.lookups.toList = some chunked)
    (hlk : List.mapM (fun x : (Fr p × List (Fr p) × Fr p × Fr p) ×
        LogupChunkedArgument (Fr p) =>
        Formulas.lookupValues ae fe ie ch.user tri ch.θ ch.β x.2 x.1)
        ((Formulas.splitEvals vk F pr.evals).lookups.zip chunked) = some lk)
    (hlookup_evals : ∀ (l : Fin C.cs.lookups.size) (cl : LogupChunkedArgument (Fr p)),
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok cl →
      let ev := (Formulas.splitEvals vk F pr.evals).lookups.getD l.1 (0, [], 0, 0)
      let Z := polys (idxLookupAccC C l.1)
      let m := polys (idxLookupMC C l.1)
      let hs := List.ofFn fun j : Fin cl.numChunks => polys (idxLookupHelperC C l.1 j.1)
      ev.1 = m.eval ch.x ∧ ev.2.1 = hs.map (eval ch.x) ∧ ev.2.2.1 = Z.eval ch.x ∧
        ev.2.2.2 = (Z.comp (Polynomial.C C.ω * Polynomial.X)).eval ch.x) :
    lk.flatten = (lookupIdentitiesC env C polys ch).map (eval ch.x) := by
  let Ls := C.cs.lookups
  let n := Ls.size
  let te := (Formulas.splitEvals vk F pr.evals).lookups
  let lags := lagPieces C
  have hte_len : te.length = n := by
    rw [show te.length = vk.cs.lookups.size from splitEvals_lookups_length vk F pr.evals]
    rw [hK.cs]
  obtain ⟨hchunk_len0, hchunk_get⟩ := mapM_some_get? hchunk
  have hchunk_len : chunked.length = n := by
    rw [hchunk_len0]
    rfl
  have hzip_len : (te.zip chunked).length = n := by
    rw [List.length_zip, hte_len, hchunk_len]
    simp
  obtain ⟨hlk_len0, hlk_get⟩ := mapM_some_get? hlk
  have hlk_len : lk.length = n := by
    rw [hlk_len0, hzip_len]
  -- the chunking of index `i`
  have hchunk_i : ∀ i : Fin n,
      (Ls[i.1]'i.2).chunkByDegree (circDeg C) = .ok (chunked[i.1]'(by omega)) := by
    intro i
    have hiList : i.1 < Ls.toList.length := by simpa [n] using i.isLt
    obtain ⟨cl', hto, hget⟩ := hchunk_get i.1 hiList
    have hget' : chunked[i.1]? = some cl' := by
      have hidx : i.1 < chunked.length := by omega
      rw [List.getElem?_eq_getElem hidx] at hget ⊢
      exact hget
    have hcl : cl' = chunked[i.1]'(by omega) := by
      have hidx : i.1 < chunked.length := by omega
      rw [List.getElem?_eq_getElem hidx] at hget'
      exact (Option.some.inj hget').symm
    subst hcl
    have hto' : (Ls.toList[i.1]'(by simpa [n] using i.isLt)).chunkByDegree (circDeg C) = .ok
        (chunked[i.1]'(by omega)) := eq_ok_of_toOption hto
    simpa [Ls, Array.getElem_toList] using hto'
  -- the pointwise lookup value
  have hpoint : ∀ i : Fin n,
      ∃ ys : List (Fr p),
        Formulas.lookupValues ae fe ie ch.user tri ch.θ ch.β
          (chunked[i.1]'(by omega)) (te[i.1]'(by rw [hte_len]; exact i.isLt)) = some ys ∧
        lk[i.1]'(by rw [hlk_len]; exact i.isLt) = ys := by
    intro i
    have hiZip : i.1 < (te.zip chunked).length := by rw [hzip_len]; exact i.isLt
    obtain ⟨ys, hval, hget⟩ := hlk_get i.1 hiZip
    have hget' : lk[i.1]? = some ys := by
      rw [List.getElem?_eq_getElem (by rw [hlk_len]; exact i.isLt)] at hget ⊢
      exact hget
    have hlkval : lk[i.1]'(by rw [hlk_len]; exact i.isLt) = ys := by
      rw [List.getElem?_eq_getElem (by rw [hlk_len]; exact i.isLt)] at hget'
      exact Option.some.inj hget'
    have hzipget : (te.zip chunked)[i.1]'(by rw [hzip_len]; exact i.isLt) =
        (te[i.1]'(by rw [hte_len]; exact i.isLt), chunked[i.1]'(by omega)) := by
      rw [List.getElem_zip]
    have hval' : Formulas.lookupValues ae fe ie ch.user tri ch.θ ch.β
        (chunked[i.1]'(by omega)) (te[i.1]'(by rw [hte_len]; exact i.isLt)) = some ys := by
      change Formulas.lookupValues ae fe ie ch.user tri ch.θ ch.β
        (te.zip chunked)[i.1].2 (te.zip chunked)[i.1].1 = some ys at hval
      rw [hzipget] at hval
      exact hval
    exact ⟨ys, hval', hlkval⟩
  -- the pointwise identity law
  have hlki : ∀ i : Fin n,
      lk[i.1]'(by rw [hlk_len]; exact i.isLt) =
        (lookupPolys (denotePoly env) ch.θ ch.β lags.1 lags.2.1 lags.2.2
          (polys (idxLookupAccC C i.1))
          ((polys (idxLookupAccC C i.1)).comp (Polynomial.C C.ω * Polynomial.X))
          (polys (idxLookupMC C i.1))
          (List.ofFn fun j : Fin (chunked[i.1]'(by omega)).numChunks =>
            polys (idxLookupHelperC C i.1 j.1))
          (chunked[i.1]'(by omega))).map (eval ch.x) := by
    intro i
    obtain ⟨ys, hval, hlkval⟩ := hpoint i
    rw [hlkval]
    let L : LogupBatchedArgument (Fr p) := Ls[i.1]'i.2
    let cl : LogupChunkedArgument (Fr p) := chunked[i.1]'(by omega)
    have hck : L.chunkByDegree (circDeg C) = .ok cl := hchunk_i i
    have hfields := chunkByDegree_fields hck
    have hLmem : L ∈ C.cs.lookups.toList := by
      have hL : L = C.cs.lookups[i.1]'i.2 := rfl
      rw [hL]
      have hi : i.1 < C.cs.lookups.toList.length := by simpa [n, Ls] using i.isLt
      have hget := List.getElem_mem hi
      simpa [Array.getElem_toList] using hget
    -- expression readers
    have hread_L : ∀ e : Expression (Fr p),
        (e = L.selector ∨ e ∈ L.tableExpressions.toList ∨
          ∃ input ∈ L.inputExpressions.toList, e ∈ input.toList) →
          e.readable C.cs = true := by
      intro e he
      apply hK.queries e
      simp only [Midfall.Spec.quotientPolys, List.mem_append, List.mem_flatMap]
      refine Or.inl (Or.inr ?_)
      refine ⟨L, hLmem, ?_⟩
      rcases he with rfl | hmem | ⟨input, hin, hein⟩
      · exact Or.inl (by simp)
      · exact Or.inr (by simpa using hmem)
      · exact Or.inl (by
          simp only [List.mem_cons]
          right
          exact List.mem_flatMap.mpr ⟨input, hin, hein⟩)
    have hns_L : ∀ e : Expression (Fr p),
        (e = L.selector ∨ e ∈ L.tableExpressions.toList ∨
          ∃ input ∈ L.inputExpressions.toList, e ∈ input.toList) →
          noSimple C.cs e = true := by
      intro e he
      have hs := hK.selectors.2.1 L (Array.mem_toList_iff.mp hLmem)
      rcases hs with ⟨hsel, hins, htab⟩
      rcases he with rfl | hmem | ⟨input, hin, hein⟩
      · exact hsel
      · exact htab e (Array.mem_toList_iff.mp (by simpa using hmem))
      · exact hins input (Array.mem_toList_iff.mp hin) e (Array.mem_toList_iff.mp hein)
    have hread_cl : ∀ e : Expression (Fr p),
        (e = cl.selector ∨ e ∈ cl.tableExpressions.toList ∨
          ∃ c ∈ cl.inputExpressionChunks.toList,
            ∃ input ∈ c.toList, e ∈ input.toList) →
          e.readable C.cs = true := by
      intro e he
      apply hread_L e
      rcases he with rfl | hmem | ⟨c, hc, input, hin, hein⟩
      · exact Or.inl (by rw [hfields.1])
      · exact Or.inr (Or.inl (by rw [← hfields.2.1]; exact hmem))
      · refine Or.inr (Or.inr ?_)
        have hcList : c.toList ∈ cl.inputExpressionChunks.toList.map Array.toList := by
          exact List.mem_map.mpr ⟨c, hc, rfl⟩
        have hinFlat : input ∈ (cl.inputExpressionChunks.toList.map Array.toList).flatten :=
          List.mem_flatten.mpr ⟨c.toList, hcList, hin⟩
        rw [hfields.2.2] at hinFlat
        exact ⟨input, hinFlat, hein⟩
    have hns_cl : ∀ e : Expression (Fr p),
        (e = cl.selector ∨ e ∈ cl.tableExpressions.toList ∨
          ∃ c ∈ cl.inputExpressionChunks.toList,
            ∃ input ∈ c.toList, e ∈ input.toList) →
          noSimple C.cs e = true := by
      intro e he
      apply hns_L e
      rcases he with rfl | hmem | ⟨c, hc, input, hin, hein⟩
      · exact Or.inl (by rw [hfields.1])
      · exact Or.inr (Or.inl (by rw [← hfields.2.1]; exact hmem))
      · refine Or.inr (Or.inr ?_)
        have hcList : c.toList ∈ cl.inputExpressionChunks.toList.map Array.toList := by
          exact List.mem_map.mpr ⟨c, hc, rfl⟩
        have hinFlat : input ∈ (cl.inputExpressionChunks.toList.map Array.toList).flatten :=
          List.mem_flatten.mpr ⟨c.toList, hcList, hin⟩
        rw [hfields.2.2] at hinFlat
        exact ⟨input, hinFlat, hein⟩
    -- the evaluation data
    have hiTe : i.1 < te.length := by rw [hte_len]; exact i.isLt
    have hgetd : te.getD i.1 (0, [], 0, 0) = te[i.1]'hiTe := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiTe]
      rfl
    have hev := hlookup_evals ⟨i.1, i.isLt⟩ cl hck
    simp only [] at hev
    rw [hgetd] at hev
    obtain ⟨hm, hh, hZ, hZω⟩ := hev
    -- rewrite to the pair and apply the one-lookup lemma
    have hval' : Formulas.lookupValues ae fe ie ch.user tri ch.θ ch.β cl
        (te[i.1]'hiTe) = some ys := hval
    have hlookup := lookupValues_eq_lookupPolys env C.cs ch.x ae fe ie ch.user hE tri
      ch.θ ch.β cl (te[i.1]'hiTe)
      lags.1 lags.2.1 lags.2.2
      (polys (idxLookupAccC C i.1))
      ((polys (idxLookupAccC C i.1)).comp (Polynomial.C C.ω * Polynomial.X))
      (polys (idxLookupMC C i.1))
      (List.ofFn fun j : Fin cl.numChunks => polys (idxLookupHelperC C i.1 j.1))
      hread_cl hns_cl
      (by simpa [lags, lagPieces] using hl0)
      (by simpa [lags, lagPieces] using hlLast)
      (by simpa [lags, lagPieces, Polynomial.eval_finsetSum] using hlBlind)
      hZ
      (by simpa [Polynomial.comp, Polynomial.eval_comp] using hZω)
      hm hh
    rw [hval'] at hlookup
    exact Option.some.inj hlookup
  -- assemble
  let tgt : Fin n → List (Fr p) := fun i =>
    (lookupPolys (denotePoly env) ch.θ ch.β lags.1 lags.2.1 lags.2.2
      (polys (idxLookupAccC C i.1))
      ((polys (idxLookupAccC C i.1)).comp (Polynomial.C C.ω * Polynomial.X))
      (polys (idxLookupMC C i.1))
      (List.ofFn fun j : Fin (chunked[i.1]'(by omega)).numChunks =>
        polys (idxLookupHelperC C i.1 j.1))
      (chunked[i.1]'(by omega))).map (eval ch.x)
  have hlk_eq : lk = List.ofFn tgt := by
    apply List.ext_getElem
    · simp [hlk_len]
    · intro i h1 h2
      have hi : i < n := by rw [← hlk_len]; exact h1
      simp only [List.getElem_ofFn]
      exact hlki ⟨i, hi⟩
  rw [hlk_eq, List.ofFn_eq_map, List.flatten_eq_flatMap, List.flatMap_map]
  unfold lookupIdentitiesC
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro l hl
  have hck : (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) =
      .ok (chunked[l.1]'(by omega)) := by
    simpa [Ls] using hchunk_i l
  simp only [hck]
  dsimp only [id, tgt, lags]

/-! ## Quotient-check arithmetic -/

/-- A list sum over a range as a Finset sum. -/
private theorem list_sum_range_eq' (n : ℕ) (f : ℕ → Fr p) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- **The tag bound of the flat identity list**: every gate tag is below the number of fixed
commitments. -/
theorem identityEntries_tag_bound (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (x : Fr p)
    (perm lookup : List (Fr p)[X]) (r : Fr p) (t : Fin C.cs.trashcans.size → (Fr p)[X])
    (bound : ℕ)
    (hgate : ∀ g ∈ C.cs.gates.toList, ∀ P ∈ g.polys.toList, ∀ s,
      Midfall.Spec.firstSimple g = some s → s.index < bound)
    {e : Option ℕ × Fr p} (he : e ∈ identityEntries env C.cs x perm lookup r t)
    {s : ℕ} (hs : e.1 = some s) : s < bound := by
  unfold identityEntries at he
  rcases List.mem_append.mp he with hg | hr
  · unfold gateEntries at hg
    obtain ⟨g, hgmem, hge⟩ := List.mem_flatMap.mp hg
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hge
    cases hfs : Midfall.Spec.firstSimple g with
    | none => simp [hfs] at hs
    | some sel =>
      have hss : some sel.index = some s := by simpa [hfs] using hs
      have hseq : sel.index = s := Option.some.inj hss
      rw [← hseq]
      exact hgate g hgmem P hP sel hfs
  · rw [List.mem_map] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    simp at hs

/-- `Bad.linEvalOf` in the Finset form of `quotientCheck_of_linearization`. -/
theorem linEvalOf_eq_finset (ch : Challenges (Fr p)) (arr : Array (Option ℕ × Fr p)) :
    linEvalOf ch arr.toList =
      - ∑ j ∈ Finset.univ.filter (fun j : Fin arr.size => arr[j].1 = none),
          ch.y ^ (arr.size - 1 - j.val) * arr[j].2 := by
  unfold linEvalOf
  let f : ℕ → Fr p := fun j => match arr[j]? with
    | some (none, e) => ch.y ^ (arr.size - 1 - j) * e
    | _ => 0
  have hL : ((List.range arr.toList.length).map fun j =>
        match arr.toList[j]? with
        | some (none, e) => ch.y ^ (arr.toList.length - 1 - j) * e
        | _ => 0).sum = ∑ j ∈ Finset.range arr.size, f j := by
    rw [list_sum_range_eq']
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < arr.size := by simpa using Finset.mem_range.mp hj
    have hj' : j < arr.toList.length := by simpa using hjlt
    simp [List.getElem?_eq_getElem hj', Array.getElem?_toList,
      Array.getElem?_eq_getElem hjlt, Array.length_toList, f]
  rw [neg_inj]
  refine hL.trans ?_
  rw [Finset.sum_filter]
  let g : ℕ → Fr p := fun j => if hj : j < arr.size then
      (if arr[(⟨j, hj⟩ : Fin arr.size)].1 = none then
        ch.y ^ (arr.size - 1 - j) * arr[(⟨j, hj⟩ : Fin arr.size)].2 else 0) else 0
  have hfin : (∑ a : Fin arr.size,
        (if arr[a].1 = none then ch.y ^ (arr.size - 1 - a.val) * arr[a].2 else 0))
      = ∑ j ∈ Finset.range arr.size, g j := by
    rw [← Fin.sum_univ_eq_sum_range g arr.size]
    apply Finset.sum_congr rfl
    intro a _
    simp only [g, a.isLt, dif_pos]
  rw [hfin]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < arr.size := Finset.mem_range.mp hj
  have hget : arr[j]? = some (arr[(⟨j, hjlt⟩ : Fin arr.size)]) :=
    Array.getElem?_eq_getElem hjlt
  simp only [g, dif_pos hjlt, f, hget]
  rcases hval : arr[(⟨j, hjlt⟩ : Fin arr.size)] with ⟨tag, e⟩
  simp only [hval] at hget ⊢
  cases tag with
  | none => simp [hget]
  | some c => simp [hget]

/-- The fixed-column batch of `linPolyOf` as a Fin sum. -/
theorem fixedBatch_eq_finset (ch : Challenges (Fr p)) (arr : Array (Option ℕ × Fr p)) (c : ℕ) :
    ((List.range arr.toList.length).map fun j =>
        match arr.toList[j]? with
        | some (some c', e) => if c' = c then ch.y ^ (arr.toList.length - 1 - j) * e else 0
        | _ => 0).sum =
      ∑ j ∈ Finset.univ.filter (fun j : Fin arr.size => arr[j].1 = some c),
        ch.y ^ (arr.size - 1 - j.val) * arr[j].2 := by
  let f : ℕ → Fr p := fun j => match arr[j]? with
    | some (some c', e) => if c' = c then ch.y ^ (arr.size - 1 - j) * e else 0
    | _ => 0
  have hL : ((List.range arr.toList.length).map fun j =>
        match arr.toList[j]? with
        | some (some c', e) => if c' = c then ch.y ^ (arr.toList.length - 1 - j) * e else 0
        | _ => 0).sum = ∑ j ∈ Finset.range arr.size, f j := by
    rw [list_sum_range_eq']
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < arr.size := by simpa using Finset.mem_range.mp hj
    have hj' : j < arr.toList.length := by simpa using hjlt
    simp [List.getElem?_eq_getElem hj', Array.getElem?_toList,
      Array.getElem?_eq_getElem hjlt, Array.length_toList, f]
  refine hL.trans ?_
  rw [Finset.sum_filter]
  let g : ℕ → Fr p := fun j => if hj : j < arr.size then
      (if arr[(⟨j, hj⟩ : Fin arr.size)].1 = some c then
        ch.y ^ (arr.size - 1 - j) * arr[(⟨j, hj⟩ : Fin arr.size)].2 else 0) else 0
  have hfin : (∑ a : Fin arr.size,
        (if arr[a].1 = some c then ch.y ^ (arr.size - 1 - a.val) * arr[a].2 else 0))
      = ∑ j ∈ Finset.range arr.size, g j := by
    rw [← Fin.sum_univ_eq_sum_range g arr.size]
    apply Finset.sum_congr rfl
    intro a _
    simp only [g, a.isLt, dif_pos]
  rw [hfin]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < arr.size := Finset.mem_range.mp hj
  have hget : arr[j]? = some (arr[(⟨j, hjlt⟩ : Fin arr.size)]) :=
    Array.getElem?_eq_getElem hjlt
  simp only [g, dif_pos hjlt, f, hget]
  rcases hval : arr[(⟨j, hjlt⟩ : Fin arr.size)] with ⟨tag, e⟩
  simp only [hval] at hget ⊢
  cases tag with
  | none => simp [hget]
  | some c' =>
    by_cases hc : c' = c <;> simp [hget, hc]

/-- The evaluation of the linearisation polynomial of `Bad` as the two sums of the
linearisation equation. -/
theorem eval_linPolyOf_eq (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (ch : Challenges (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (arr : Array (Option ℕ × Fr p)) :
    (linPolyOf C F vk ch polys arr.toList).eval ch.x =
      (∑ i : Fin (quotientLimbsC C F),
        (1 - ch.x ^ C.n) * (ch.x ^ (C.n - 1)) ^ i.val *
          (polys (idxLimbC C F i.val)).eval ch.x) +
      ∑ c ∈ Finset.range vk.fixedCommitments.size,
        (∑ j ∈ Finset.univ.filter (fun j : Fin arr.size => arr[j].1 = some c),
          ch.y ^ (arr.size - 1 - j.val) * arr[j].2) * (C.fixedPoly c).eval ch.x := by
  have eval_list_sum : ∀ (L : List (Fr p)[X]),
      (L.sum).eval ch.x = (L.map fun p => p.eval ch.x).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih => simp [ih]
  unfold linPolyOf
  simp only [Polynomial.eval_add]
  congr 1
  · rw [eval_list_sum, List.map_map, list_sum_range_eq']
    have hm : ∀ i ∈ Finset.range (quotientLimbsC C F),
        ((fun p : (Fr p)[X] => p.eval ch.x) ∘
          (fun i => Polynomial.C ((1 - ch.x ^ C.n) * (ch.x ^ (C.n - 1)) ^ i) *
            polys (idxLimbC C F i))) i =
        (1 - ch.x ^ C.n) * (ch.x ^ (C.n - 1)) ^ i *
          (polys (idxLimbC C F i)).eval ch.x := by
      intro i hi
      simp [Polynomial.eval_mul]
    rw [Finset.sum_congr rfl hm]
    exact (Fin.sum_univ_eq_sum_range (fun i =>
      (1 - ch.x ^ C.n) * (ch.x ^ (C.n - 1)) ^ i *
        (polys (idxLimbC C F i)).eval ch.x) (quotientLimbsC C F)).symm
  · rw [eval_list_sum, List.map_map, list_sum_range_eq']
    have hm : ∀ c ∈ Finset.range vk.fixedCommitments.size,
        ((fun p : (Fr p)[X] => p.eval ch.x) ∘
          (fun c => Polynomial.C (((List.range arr.toList.length).map fun j =>
            match arr.toList[j]? with
            | some (some c', e) => if c' = c then ch.y ^ (arr.toList.length - 1 - j) * e else 0
            | _ => 0).sum) * C.fixedPoly c)) c =
        (((List.range arr.toList.length).map fun j =>
            match arr.toList[j]? with
            | some (some c', e) => if c' = c then ch.y ^ (arr.toList.length - 1 - j) * e else 0
            | _ => 0).sum) * (C.fixedPoly c).eval ch.x := by
      intro c hc
      simp [Polynomial.eval_mul]
    have hsum := Finset.sum_congr rfl hm
    simp only [Function.comp_apply, Polynomial.eval_mul] at hsum ⊢
    refine hsum.trans ?_
    apply Finset.sum_congr rfl
    intro c hc
    rw [← fixedBatch_eq_finset ch arr c]

/-- `linEvalOf ch arr.toList` is the `linEval` row of `Abs.AcceptsZS` on `arr`. -/
theorem linEvalOf_eq_linEvalFormula (ch : Challenges (Fr p))
    (arr : Array (Option ℕ × Fr p)) :
    linEvalOf ch arr.toList =
      - ((List.range arr.size).map fun j =>
          match arr[j]? with
          | some (none, e) => ch.y ^ (arr.size - 1 - j) * e
          | _ => 0).sum := by
  unfold linEvalOf
  simp only [Array.length_toList]
  congr 2
  apply List.map_congr_left
  intro j hj
  simp only [Array.getElem?_toList]
  rfl

/-- **The quotient check of layer B from the abstract identity values.** -/
theorem hcheck_of_identities
    (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (ch : Challenges (Fr p)) (env : PolyEnv (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (arr : Array (Option ℕ × Fr p)) (linVal : Fr p)
    (henv : env.fixed = C.fixedPoly)
    (hids : arr.toList = identityEntries env C.cs ch.x
      (permIdentitiesC env C polys ch) (lookupIdentitiesC env C polys ch)
      ch.trash (fun i => polys (idxTrashC C i)))
    (hVE : linVal = linEvalOf ch arr.toList)
    (hlinEval : (linPolyOf C F vk ch polys arr.toList).eval ch.x = linVal)
    (htag : ∀ g ∈ C.cs.gates.toList, ∀ P ∈ g.polys.toList, ∀ s,
      Midfall.Spec.firstSimple g = some s → s.index < vk.fixedCommitments.size) :
    QuotientCheck C.n (combine (flatIdentities env C polys ch) ch.y)
      (limbPolys C F polys) ch.x := by
  let perm := permIdentitiesC env C polys ch
  let lookup := lookupIdentitiesC env C polys ch
  let t : Fin C.cs.trashcans.size → (Fr p)[X] := fun i => polys (idxTrashC C i)
  let I : List (Fr p)[X] := flatIdentities env C polys ch
  have hI : I = gateIdentities env C.cs ++ perm ++ lookup ++
      trashIdentities env C.cs ch.trash t := by
    simp [I, flatIdentities, trashIdentitiesC, perm, lookup, t]
  -- the linearisation equation
  have hsum := eval_linPolyOf_eq C F vk ch polys arr
  have hLE : (∑ i : Fin (quotientLimbsC C F),
        (1 - ch.x ^ C.n) * (ch.x ^ (C.n - 1)) ^ i.val *
          (polys (idxLimbC C F i.val)).eval ch.x) +
      ∑ c ∈ Finset.range vk.fixedCommitments.size,
        (∑ j ∈ Finset.univ.filter (fun j : Fin arr.size => arr[j].1 = some c),
          ch.y ^ (arr.size - 1 - j.val) * arr[j].2) * (C.fixedPoly c).eval ch.x =
      - ∑ j ∈ Finset.univ.filter (fun j : Fin arr.size => arr[j].1 = none),
          ch.y ^ (arr.size - 1 - j.val) * arr[j].2 := by
    calc _ = (linPolyOf C F vk ch polys arr.toList).eval ch.x := hsum.symm
      _ = linVal := hlinEval
      _ = linEvalOf ch arr.toList := hVE
      _ = _ := linEvalOf_eq_finset ch arr
  have hqs : ∀ s, (env.fixed s).eval ch.x = (C.fixedPoly s).eval ch.x := by
    intro s
    rw [henv]
  have hlinEq : (∑ i : Fin (quotientLimbsC C F),
        (1 - ch.x ^ C.n) * (ch.x ^ (C.n - 1)) ^ i.val *
          ((limbPolys C F polys) i).eval ch.x) +
      ∑ s ∈ Finset.range vk.fixedCommitments.size,
        (∑ j ∈ Finset.univ.filter (fun j : Fin arr.size => arr[j].1 = some s),
          ch.y ^ (arr.size - 1 - j.val) * arr[j].2) * (env.fixed s).eval ch.x =
      - ∑ j ∈ Finset.univ.filter (fun j : Fin arr.size => arr[j].1 = none),
          ch.y ^ (arr.size - 1 - j.val) * arr[j].2 := by
    have hL : (∑ i : Fin (quotientLimbsC C F),
        (1 - ch.x ^ C.n) * (ch.x ^ (C.n - 1)) ^ i.val *
          ((limbPolys C F polys) i).eval ch.x) =
        (∑ i : Fin (quotientLimbsC C F),
          (1 - ch.x ^ C.n) * (ch.x ^ (C.n - 1)) ^ i.val *
            (polys (idxLimbC C F i.val)).eval ch.x) := by
      rfl
    rw [hL]
    simpa [hqs] using hLE
  -- the entries are true for the flat list
  have hEntry : EntriesTrue (fun s => (env.fixed s).eval ch.x) ch.x arr.toList
      I := by
    have h := identityEntries_true env C.cs ch.x perm lookup ch.trash t
    rw [← hids] at h
    rw [← hI] at h
    exact h
  -- the tag bound
  have htagFin : ∀ (j : Fin arr.size) (s : ℕ), arr[j].1 = some s →
      s ∈ Finset.range vk.fixedCommitments.size := by
    intro j s hs
    rw [Finset.mem_range]
    have hmem : arr[j] ∈ arr.toList := by
      have hj' : j.val < arr.toList.length := by simpa using j.2
      have := List.getElem_mem (l := arr.toList) (n := j.val) hj'
      simpa using this
    rw [hids] at hmem
    exact identityEntries_tag_bound env C ch.x perm lookup ch.trash t
      vk.fixedCommitments.size htag hmem hs
  have hq := quotientCheck_of_linearization (n := C.n) (x := ch.x) (y := ch.y) arr
    (gateIdentities env C.cs ++ perm ++ lookup ++ trashIdentities env C.cs ch.trash t)
    (Finset.range vk.fixedCommitments.size) htagFin
    (fun s => (env.fixed s).eval ch.x) (limbPolys C F polys) hEntry hlinEq
  simpa [I, hI] using hq

/-! ## Layer C: permutation soundness from vanishing identities -/

/-- The number of chunks covers the columns: `m ≤ ceil(m / L) * L` for `0 < L`. -/
theorem le_mul_divCeil {m L : ℕ} (hL : 0 < L) : m ≤ (m + L - 1) / L * L := by
  have h := Nat.div_add_mod (m + L - 1) L
  have hmod := Nat.mod_lt (m + L - 1) hL
  have hmul : (m + L - 1) / L * L = L * ((m + L - 1) / L) := Nat.mul_comm _ _
  omega

/-- `permTau` is the cell permutation `sigmaPerm` of `KeyOf.perm`. -/
theorem permTau_eq_sigmaPerm (C : Circuit (Fr p)) (h : PermutationOk C) :
    permTau C = sigmaPerm C h := by
  have hspec : permSpec C := ⟨sigmaPerm C h, fun c => sigmaPerm_apply_val C h c⟩
  unfold permTau
  rw [dif_pos hspec]
  apply Equiv.ext
  intro c
  apply Prod.ext <;> apply Fin.ext
  · have h1 := (Classical.choose_spec hspec) c
    have h2 := sigmaPerm_apply_val C h c
    exact congrArg (fun x : ℕ × ℕ => x.1) (h1.trans h2.symm)
  · have h1 := (Classical.choose_spec hspec) c
    have h2 := sigmaPerm_apply_val C h c
    exact congrArg (fun x : ℕ × ℕ => x.2) (h1.trans h2.symm)

/-- The permutation labels guard of `KeyOf`. -/
theorem permGuard_of_keyOf {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk) :
    permGuard C :=
  ⟨labelsOk_of_keyOf hK, ⟨sigmaPerm C hK.perm, fun c => sigmaPerm_apply_val C hK.perm c⟩⟩

/-- The column values of the permutation polynomials of the extracted environment at the
circuit's generator. -/
def permColValC (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (c : Cell C.cs.permutation.columns.size C.usable) : Fr p :=
  ((permPolysC env C polys).col c.1).eval (C.ω ^ (c.2 : ℕ))

/-- **Layer C from vanishing permutation polynomials.**  `perm_sound_polys` applied to the
extracted environment gives the copy constraints or one of the two bad challenge sets of layer C
(in the form used by `Bad`). -/
theorem perm_sound_of_vanishes
    (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (ch : Challenges (Fr p)) (env : PolyEnv (Fr p)) (polys : ℕ → Polynomial (Fr p))
    {τ : Fr p} {N : ℕ}
    (hK : KeyOf (P := P) C F τ N vk)
    (hωenv : env.ω = C.ω)
    (hvan : ∀ q ∈ permIdentitiesC env C polys ch, ZeroOnRows C.ω C.n q) :
    CopySatisfied (permEdges C) (permColVal env C) ∨
      ch.β ∈ permBetaBad env C ∨ ch.γ ∈ permGammaBad env C ch.β := by
  have hω : IsPrimitiveRoot C.ω C.n := by
    simpa [Circuit.n] using hK.domain.primitive
  have hb : C.blinding + 1 < C.n := by
    obtain ⟨b, hbf, hbn⟩ := hK.shape.blinding
    have hbl : C.blinding = b := by
      unfold Circuit.blinding
      rw [← hK.cs, hbf]
    rw [hbl]
    have hvc : vk.n = C.n := by
      rw [VerifyingKey.n, hK.domain.rows]
      rfl
    rwa [hvc] at hbn
  have hdeg : 3 ≤ circDeg C := by
    have h := hK.shape.trace.degree
    unfold circDeg
    rw [← hK.cs, hK.degree]
    exact h
  have hL : 0 < circDeg C - 2 := by omega
  have hℓ : C.n - (C.blinding + 1) = C.usable := rfl
  have hle : C.cs.permutation.columns.size ≤
      permSetsC C * (circDeg C - 2) := by
    unfold permSetsC Permutation.numChunksOf divCeil
    exact le_mul_divCeil hL
  have htau := permTau_eq_sigmaPerm C hK.perm
  have hsg : ∀ c : Cell C.cs.permutation.columns.size C.usable,
      ((permPolysC env C polys).sigma c.1).eval (C.ω ^ (c.2 : ℕ)) =
        cellLabel C.δ C.ω (permTau C c) := by
    intro c
    change ((permPolysC env C polys).sigma c.1).eval (C.ω ^ (c.2 : ℕ)) =
      cellLabel C.δ C.ω (permTau C c)
    rw [htau]
    exact sigmaPoly_eval_eq_cellLabel_of_perm C hω hK.perm c.1 c.2
  have hvan' : ∀ q ∈ Permutation.permIdentities C.ω C.δ C.n C.blinding
      (circDeg C - 2) (permSetsC C) ch.β ch.γ (permPolysC env C polys),
      Permutation.VanishesOnDomain C.ω C.n q := by
    intro q hq
    exact hvan q hq
  have hres := perm_sound_polys hω hb hle (permPolysC env C polys) (permTau C) (permEdges C) hsg hvan'
  change CopySatisfied (permEdges C) (permColValC env C polys) ∨
      ch.β ∈ badBeta (permEdges C) (permColValC env C polys) (cellLabel C.δ C.ω) (permTau C) ∨
      ch.γ ∈ badGamma (permEdges C) (permColValC env C polys) (cellLabel C.δ C.ω) (permTau C) ch.β
    at hres
  have hfun : permColValC env C polys = permColVal env C := by
    funext c
    simp only [permColValC, permColVal, permPolysC]
    rw [hωenv]
  rw [hfun] at hres
  have hguard := permGuard_of_keyOf (P := P) hK
  rcases hres with hcopy | hβ | hγ
  · exact Or.inl hcopy
  · rw [permBetaBad, dif_pos hguard]
    exact Or.inr (Or.inl hβ)
  · rw [permGammaBad, dif_pos hguard]
    exact Or.inr (Or.inr hγ)

/-- **Copy constraints of Core's `Circuit.Satisfied` from `CopySatisfied` on the cell edges.** -/
theorem copies_of_copySatisfied
    (C : Circuit (Fr p)) (hperm : PermutationOk C) (ch : Challenges (Fr p))
    (inst : Array (Fr p)) (w : Assignment (Fr p)) (env : PolyEnv (Fr p))
    (polys : ℕ → Polynomial (Fr p))
    (hωenv : env.ω = C.ω)
    (hI : Interpolates env (C.tables ch.user inst w) C.n)
    (hcopy : CopySatisfied (permEdges C) (permColValC env C polys)) :
    ∀ c ∈ C.permCells, C.cell inst w (C.σ c) = C.cell inst w c := by
  intro c hc
  have hc1 : c.1 < C.cs.permutation.columns.size := hc.1
  have hc2 : c.2 < C.usable := hc.2
  let c0 : Cell C.cs.permutation.columns.size C.usable :=
    (⟨c.1, hc1⟩, ⟨c.2, hc2⟩)
  have hmem : (c0, permTau C c0) ∈ permEdges C := by
    unfold permEdges
    refine List.mem_map.mpr ⟨c0, Finset.mem_toList.mpr (Finset.mem_univ c0), rfl⟩
  have hcv : permColValC env C polys c0 = permColValC env C polys (permTau C c0) := hcopy _ hmem
  have htau := permTau_eq_sigmaPerm C hperm
  have hraw : (((permTau C c0).1 : ℕ), ((permTau C c0).2 : ℕ)) =
      C.σ ((c0.1 : ℕ), (c0.2 : ℕ)) := by
    rw [htau]
    exact sigmaPerm_apply_val C hperm c0
  have himg : (((permTau C c0).1 : ℕ), ((permTau C c0).2 : ℕ)) ∈ C.permCells := by
    rw [hraw]
    exact hperm.bij.1 (mem_permCells_of_cell C c0)
  have hd1 : ((permTau C c0).1 : ℕ) < C.cs.permutation.columns.size := himg.1
  have hd2 : ((permTau C c0).2 : ℕ) < C.usable := himg.2
  have hcol0 : C.cs.permutation.columns[c.1]? =
      some (C.cs.permutation.columns[c.1]'hc1) := Array.getElem?_eq_getElem hc1
  have hcol1 : C.cs.permutation.columns[((permTau C c0).1 : ℕ)]? =
      some (C.cs.permutation.columns[((permTau C c0).1 : ℕ)]'hd1) :=
    Array.getElem?_eq_getElem hd1
  have hcell0 : permColValC env C polys c0 = C.cell inst w (c.1, c.2) := by
    have h := eval_colPoly_pow C ch.user inst w env hI hcol0
      (lt_of_lt_of_le hc2 (usable_le_n C))
    rw [hωenv] at h
    simpa [permColValC, permPolysC] using h
  have hcell1 : permColValC env C polys (permTau C c0) =
      C.cell inst w (((permTau C c0).1 : ℕ), ((permTau C c0).2 : ℕ)) := by
    have h := eval_colPoly_pow C ch.user inst w env hI hcol1
      (lt_of_lt_of_le hd2 (usable_le_n C))
    rw [hωenv] at h
    simpa [permColValC, permPolysC] using h
  have hraw1 : ((permTau C c0).1 : ℕ) = (C.σ c).1 := by
    have := congrArg Prod.fst hraw
    simpa [c0] using this
  have hraw2 : ((permTau C c0).2 : ℕ) = (C.σ c).2 := by
    have := congrArg Prod.snd hraw
    simpa [c0] using this
  calc C.cell inst w (C.σ c)
      = C.cell inst w (((permTau C c0).1 : ℕ), ((permTau C c0).2 : ℕ)) := by
        rw [hraw1, hraw2]
    _ = permColValC env C polys (permTau C c0) := hcell1.symm
    _ = permColValC env C polys c0 := hcv.symm
    _ = C.cell inst w (c.1, c.2) := hcell0

/-! ## Layer D: lookups from vanishing lookup polynomials -/

/-- **Layer D from vanishing lookup polynomials.**  For every lookup, the chunks are given by
`cl`, the chunking succeeds (`hcl`), and the lookup identity polynomials vanish on the rows
(`hvan`).  The row reading of `Lookup/Rows.lean` gives `RowIdentities` for each lookup, then
`Logup.lookups_sound` gives the alternatives in terms of the row data and the bad sets. -/
theorem lookup_sound_of_vanishes
    (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {τ : Fr p} {N : ℕ} (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (env : PolyEnv (Fr p)) (polys : ℕ → Polynomial (Fr p)) (w : Assignment (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hωenv : env.ω = C.ω)
    (hI : Interpolates env (C.tables ch.user inst w) C.n)
    (cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p))
    (hcl : ∀ l : Fin C.cs.lookups.size, (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l))
    (hvan : ∀ P ∈ lookupIdentitiesC env C polys ch, ZeroOnRows C.ω C.n P) :
    (∀ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.LookupSatisfied C.usable (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l))) ∨
    ch.θ ∈ (⋃ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.badTheta C.usable
        (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l))) ∨
    ch.β ∈ (⋃ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.badBeta C.usable C.n (Midfall.Security.Logup.LookupChunks.chunkOf (cl l))
        (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l)) ch.θ
        (fun i => (polys (idxLookupMC C l.1)).eval (C.ω ^ i))) := by
  have hω : IsPrimitiveRoot C.ω C.n := by
    simpa [Circuit.n] using hK.domain.primitive
  have hb : C.blinding + 1 < C.n := by
    obtain ⟨b, hbf, hbn⟩ := hK.shape.blinding
    have hbl : C.blinding = b := by
      unfold Circuit.blinding
      rw [← hK.cs, hbf]
    rw [hbl]
    have hvc : vk.n = C.n := by
      rw [VerifyingKey.n, hK.domain.rows]
      rfl
    rwa [hvc] at hbn
  have hzero : 0 < C.usable := by
    unfold Circuit.usable
    omega
  have hl0 : (lagPieces C).1 = Permutation.lag C.ω C.n 0 := rfl
  have hlLast : (lagPieces C).2.1 = Permutation.lag C.ω C.n C.usable := rfl
  have husable_eq : C.n - C.blinding = C.usable + 1 := by
    unfold Circuit.usable
    omega
  have hlBlind : (lagPieces C).2.2 =
      ∑ r ∈ Finset.Ico (C.usable + 1) C.n, Permutation.lag C.ω C.n r := by
    unfold lagPieces
    rw [husable_eq]
  have hrow : ∀ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.RowIdentities C.usable C.n (Midfall.Security.Logup.LookupChunks.chunkOf (cl l))
        (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l)).sel
        (fun i j => Midfall.Security.Logup.compress ch.θ ((Midfall.Security.Logup.lookupRows C ch.user inst w (cl l)).input i j))
        (fun i => Midfall.Security.Logup.compress ch.θ ((Midfall.Security.Logup.lookupRows C ch.user inst w (cl l)).table i))
        (fun i => (polys (idxLookupMC C l.1)).eval (C.ω ^ i)) ch.β
        (fun c i => (List.ofFn fun j : Fin (cl l).numChunks =>
          polys (idxLookupHelperC C l.1 j.1)).getD c.val 0 |>.eval (C.ω ^ i))
        (fun i => (polys (idxLookupAccC C l.1)).eval (C.ω ^ i)) := by
    intro l
    let L := C.cs.lookups[l.1]'l.2
    let Z := polys (idxLookupAccC C l.1)
    let m := polys (idxLookupMC C l.1)
    let hs : List (Fr p)[X] :=
      List.ofFn fun j : Fin (cl l).numChunks => polys (idxLookupHelperC C l.1 j.1)
    have hvanL : ∀ q ∈ lookupPolys (denotePoly env) ch.θ ch.β
        (lagPieces C).1 (lagPieces C).2.1 (lagPieces C).2.2
        Z (Z.comp (Polynomial.C C.ω * X)) m hs (cl l), ZeroOnRows C.ω C.n q := by
      intro q hq
      have hmem : q ∈ lookupIdentitiesC env C polys ch := by
        unfold lookupIdentitiesC
        apply List.mem_flatMap.mpr
        refine ⟨l, List.mem_finRange l, ?_⟩
        simp only
        have hok := hcl l
        rw [hok]
        simpa [L, Z, m, hs, lagPieces] using hq
      exact hvan q hmem
    have hslen : hs.length = Midfall.Security.Logup.LookupChunks.numLookupChunks (cl l) := by
      simp [hs, Midfall.Security.Logup.LookupChunks.numLookupChunks, LogupChunkedArgument.numChunks]
    exact Midfall.Security.Logup.rowIdentities_of_denotePoly C ch.user inst w (cl l) env hωenv hI
      ch.θ ch.β (lagPieces C).1 (lagPieces C).2.1 (lagPieces C).2.2
      Z (Z.comp (Polynomial.C C.ω * X)) m hs hω hzero hl0 hlLast hlBlind rfl hslen hvanL
  by_cases hall : ∀ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.LookupSatisfied C.usable (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l))
  · exact Or.inl hall
  · push_neg at hall
    obtain ⟨l, hl⟩ := hall
    rcases Midfall.Security.Logup.lookup_sound (hrow l) with hs | hθ | hβ
    · exact absurd hs hl
    · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨l, hθ⟩))
    · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, hβ⟩))

/-- **The identity values of `Formulas.identitiesOf` are the flat list of
`identityEntries`.**  (Helper for `identities_abs`: the formula-to-polynomial comparison of the
four families, isolated so that the assembly can also replace it by a direct characterisation of
`Formulas.identitiesOf`.)  The statement is the exact equality needed by
`hcheck_of_identities`; its proof is the remaining piece reported by W7.S5. -/
theorem identities_values
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (τ : Fr p) (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (C : Circuit (Fr p)) (N : ℕ) (ms : List (Msg (Fr p) G₁))
    (ρ : Reps (P := P) τ N ms) (env : PolyEnv (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms)
    (henv : env = extractEnv (P := P) C τ N ms ρ ch.user inst)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F)
    (hids : Formulas.identitiesOf E.delta vk F inst ch pr.evals = some V.ids.toList)
    (hForms : FormsEnv C vk F inst ch pr env ρ.poly)
    (hx : ch.x ^ vk.n ≠ 1) :
    V.ids.toList = identityEntries env C.cs ch.x
      (permIdentitiesC env C ρ.poly ch) (lookupIdentitiesC env C ρ.poly ch)
      ch.trash (fun i => ρ.poly (idxTrashC C i)) := by
  sorry

/-- **The identity values of `Formulas.identitiesOf` are the flat list of
`identityEntries`**, with the required `DeltaOf` hypothesis relating the environment's delta to
the circuit's. -/
theorem identities_values_of_delta
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (τ : Fr p) (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (C : Circuit (Fr p)) (N : ℕ) (ms : List (Msg (Fr p) G₁))
    (ρ : Reps (P := P) τ N ms) (env : PolyEnv (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hD : DeltaOf E C)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms)
    (henv : env = extractEnv (P := P) C τ N ms ρ ch.user inst)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F)
    (hids : Formulas.identitiesOf E.delta vk F inst ch pr.evals = some V.ids.toList)
    (hForms : FormsEnv C vk F inst ch pr env ρ.poly)
    (hx : ch.x ^ vk.n ≠ 1) :
    V.ids.toList = identityEntries env C.cs ch.x
      (permIdentitiesC env C ρ.poly ch) (lookupIdentitiesC env C ρ.poly ch)
      ch.trash (fun i => ρ.poly (idxTrashC C i)) := by
  -- Destruct the `identitiesOf` computation.
  unfold Formulas.identitiesOf at hids
  dsimp only at hids
  simp only [Option.bind_eq_bind] at hids
  rw [Option.bind_eq_some_iff] at hids
  obtain ⟨bf, hbfOpt, hids⟩ := hids
  rw [Option.bind_eq_some_iff] at hids
  obtain ⟨ieL, hieOpt, hids⟩ := hids
  rw [Option.bind_eq_some_iff] at hids
  obtain ⟨gates, hgateOpt, hids⟩ := hids
  rw [Option.bind_eq_some_iff] at hids
  obtain ⟨perm, hpermOpt, hids⟩ := hids
  rw [Option.bind_eq_some_iff] at hids
  obtain ⟨chunked, hchunkOpt, hids⟩ := hids
  rw [Option.bind_eq_some_iff] at hids
  obtain ⟨lk, hlkOpt, hids⟩ := hids
  rw [Option.bind_eq_some_iff] at hids
  obtain ⟨tr, htrOpt, hids⟩ := hids
  have hids_eq : gates ++ (perm ++ lk.flatten ++ tr).map (none, ·) = V.ids.toList := by
    simpa using hids
  have hbf : vk.cs.blindingFactors = .ok bf := by
    cases h : vk.cs.blindingFactors with
    | error _ => simp [h] at hbfOpt
    | ok b =>
        have hb : b = bf := by simpa [h] using hbfOpt
        rw [hb]
  let e := Formulas.splitEvals vk F pr.evals
  let ae := e.advice.toArray
  let fe := (Formulas.fixedEvalsOf vk.cs e.fixedRead).toArray
  obtain ⟨ie0, hie0, hE0⟩ := hForms.evals
  have hie_eq : ie0 = ieL := Option.some.inj (hie0.symm.trans hieOpt)
  subst ieL
  let ie := ie0.toArray
  have hE : EvalsTrue (env.eraseSimple C.cs) C.cs ch.x ae fe ie ch.user := hE0
  have hcs : vk.cs = C.cs := hK.cs
  have hdegC : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hK.cs, hK.degree]
  have hdeg' : vk.csDegree = circDeg C := hdegC.symm
  have hpermSets : permSets vk = permSetsC C := by
    unfold permSets permSetsC
    rw [hK.cs, hdeg']
  have hgateOpt' : Formulas.gateValues vk.cs ae fe ie ch.user = some gates := by
    simpa [e, ae, fe, ie] using hgateOpt
  have hgates_eq : gates = gateEntries env C.cs ch.x := by
    have h := gateValues_eq_gateEntries_keyOf vk F C N τ hK env ch.x ae fe ie ch.user hE
    exact Option.some.inj (hgateOpt'.symm.trans h)
  have hpermOptC : Formulas.permValues C.cs (circDeg C) (permSetsC C) e.perm e.sigma
      ae fe ie (Formulas.lagrangeOf vk.domain bf ch.x) ch.β ch.γ ch.x E.delta = some perm := by
    simpa [e, ae, fe, ie, hcs, hdeg', hpermSets] using hpermOpt
  have hLdeg : 0 < circDeg C - 2 := by
    have hd : 3 ≤ circDeg C := by
      have h := hK.shape.trace.degree
      unfold circDeg
      rw [← hK.cs, hK.degree]
      exact h
    omega
  have hkperm : permSetsC C = Formulas.permValues.numChunks
      C.cs.permutation.columns.toList.length (circDeg C - 2) := by
    unfold permSetsC Permutation.numChunksOf divCeil Formulas.permValues.numChunks
    rw [Array.length_toList]
  have hslength : e.sigma.length = C.cs.permutation.columns.size := by
    simpa [e, hcs] using hForms.sigma_len
  have hcols_ok := permValues_columns_ok C.cs (circDeg C) (permSetsC C)
    e.perm e.sigma ae fe ie (Formulas.lagrangeOf vk.domain bf ch.x) ch.β ch.γ ch.x E.delta
    perm hLdeg hkperm hslength hpermOptC
  have hcol : ∀ j : Fin C.cs.permutation.columns.size,
      ∃ idx, C.cs.getAnyQueryIndex (C.cs.permutation.columns[j]) Rotation.cur = .ok idx := by
    intro j
    have hmem : C.cs.permutation.columns[j] ∈ C.cs.permutation.columns.toList := by
      have hmemL : C.cs.permutation.columns.toList[j.val]'(by simpa using j.isLt) ∈
          C.cs.permutation.columns.toList := List.getElem_mem _
      simpa [Array.getElem_toList] using hmemL
    obtain ⟨v, hv⟩ := hcols_ok (C.cs.permutation.columns[j]) hmem
    obtain ⟨idx, hok, -⟩ := exists_columnEval_of_columnValue hv
    exact ⟨idx, hok⟩
  have hsig_eq : ∀ j < C.cs.permutation.columns.size,
      e.sigma.getD j 0 = (C.sigmaPoly j).eval ch.x := by
    intro j hj
    simpa [e] using hForms.sigma j hj
  have hperm_fact : ∀ i < permSetsC C,
      e.perm.getD (3 * i) 0 = (ρ.poly (idxPermProdC C i)).eval ch.x ∧
      e.perm.getD (3 * i + 1) 0 = (ρ.poly (idxPermProdC C i)).eval (C.ω * ch.x) ∧
      (i + 1 < permSetsC C →
        e.perm.getD (3 * i + 2) 0 =
          (ρ.poly (idxPermProdC C i)).eval (C.ω⁻¹ ^ (C.blinding + 1) * ch.x)) := by
    intro i hi
    simpa [e] using hForms.perm i hi
  have hpermVal := permValues_eq_permIdentitiesC F vk C τ N hK env ρ.poly ch bf hbf hx
    ae fe ie e.sigma e.perm hE hslength hsig_eq hperm_fact hcol E.delta hD
  have hperm_eq : perm = (permIdentitiesC env C ρ.poly ch).map (eval ch.x) :=
    Option.some.inj (hpermOptC.symm.trans hpermVal)
  -- lookups
  have hchunkC : List.mapM (fun l : LogupBatchedArgument (Fr p) =>
      (l.chunkByDegree (circDeg C)).toOption) C.cs.lookups.toList = some chunked := by
    simpa [hcs, hdeg'] using hchunkOpt
  have hlkOptC : List.mapM (fun x : (Fr p × List (Fr p) × Fr p × Fr p) ×
      LogupChunkedArgument (Fr p) =>
      Formulas.lookupValues ae fe ie ch.user (Formulas.lagrangeOf vk.domain bf ch.x)
        ch.θ ch.β x.2 x.1) (e.lookups.zip chunked) = some lk := by
    simpa [e, ae, fe, ie] using hlkOpt
  have hlookup_evals : ∀ (l : Fin C.cs.lookups.size) (cl : LogupChunkedArgument (Fr p)),
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok cl →
      let ev := e.lookups.getD l.1 (0, [], 0, 0)
      let Z := ρ.poly (idxLookupAccC C l.1)
      let m := ρ.poly (idxLookupMC C l.1)
      let hs := List.ofFn fun j : Fin cl.numChunks => ρ.poly (idxLookupHelperC C l.1 j.1)
      ev.1 = m.eval ch.x ∧ ev.2.1 = hs.map (eval ch.x) ∧ ev.2.2.1 = Z.eval ch.x ∧
        ev.2.2.2 = (Z.comp (Polynomial.C C.ω * Polynomial.X)).eval ch.x := by
    intro l cl hck
    simpa [e] using hForms.lookup l cl hck
  have htri := lagrangeOf_eq_lag_basis F vk C τ N hK bf hbf ch.x hx
  have hlk_eq := lookupValues_eq_lookupIdentitiesC F vk C τ N hK env ρ.poly ch pr
    ae fe ie (Formulas.lagrangeOf vk.domain bf ch.x) hE htri.1 htri.2.1 htri.2.2
    chunked lk hchunkC hlkOptC hlookup_evals
  -- trash
  have hElen : pr.evals.length = (evalReads vk F).length := by
    rw [hpr]
    exact parse_evals_length vk F ms hms
  have hlen_trash : e.trash.length = C.cs.trashcans.size := by
    have h := splitEvals_trash_length vk F pr.evals hElen
    simpa [e, hcs] using h
  have htrOptC : List.mapM (fun x : Fr p × TrashArgument (Fr p) =>
      Formulas.trashValues ae fe ie ch.user ch.trash x.2 x.1)
      (e.trash.zip C.cs.trashcans.toList) = some tr := by
    simpa [e, ae, fe, ie, hcs] using htrOpt
  have htev : ∀ i < C.cs.trashcans.size,
      e.trash.getD i 0 = (ρ.poly (idxTrashC C i)).eval ch.x := by
    intro i hi
    simpa [e] using hForms.trash i hi
  have htr_eq := trashValues_eq_trashIdentitiesC F vk C τ N hK env ρ.poly ch pr
    ae fe ie hE tr hlen_trash htrOptC htev
  -- assemble
  rw [← hids_eq]
  unfold identityEntries
  rw [hgates_eq, hperm_eq, hlk_eq, htr_eq]
  simp only [List.map_append, List.append_assoc]
  rfl

/-- **The core of `identities_abs`, with the identity-list equality as an explicit
hypothesis.**  This is the no-`sorry` implication: from the list equality of the abstract identity
values with `identityEntries`, the true linearisation claim and the gate-tag bound, it gives the
layer B hypotheses `hlin` and `hcheck` and returns the list equality for the C and D adapters. -/
theorem identities_abs_of_list
    (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (ch : Challenges (Fr p)) (env : PolyEnv (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (arr : Array (Option ℕ × Fr p)) (linVal : Fr p)
    (hlin : Vanishing.SelectorsLinear C.cs)
    (hfixed : env.fixed = C.fixedPoly)
    (hids : arr.toList = identityEntries env C.cs ch.x
      (permIdentitiesC env C polys ch) (lookupIdentitiesC env C polys ch)
      ch.trash (fun i => polys (idxTrashC C i)))
    (hVE : linVal = linEvalOf ch arr.toList)
    (hlinEval : (linPolyOf C F vk ch polys arr.toList).eval ch.x = linVal)
    (htag : ∀ g ∈ C.cs.gates.toList, ∀ P ∈ g.polys.toList, ∀ s,
      Midfall.Spec.firstSimple g = some s → s.index < vk.fixedCommitments.size) :
    Vanishing.SelectorsLinear C.cs ∧
      QuotientCheck C.n (combine (flatIdentities env C polys ch) ch.y)
        (limbPolys C F polys) ch.x ∧
      arr.toList = identityEntries env C.cs ch.x
        (permIdentitiesC env C polys ch) (lookupIdentitiesC env C polys ch)
        ch.trash (fun i => polys (idxTrashC C i)) :=
  ⟨hlin, hcheck_of_identities C vk F ch env polys arr linVal hfixed hids hVE hlinEval htag,
    hids⟩

/-- **`identities_abs`: from an accepted abstract state and the evaluation data of the proof,
the layer B quotient hypotheses and the identity list equality.**  The two conclusions are
exactly what the S6 assembly hands to `vanishing_layer_sound` (`hlin` and `hcheck`) and to the
permutation and lookup layers (which take the zero-on-rows consequences after `vanishing_layer_sound`
and use `perm_sound_of_vanishes` / `lookup_sound_of_vanishes`).

The hypothesis `hlinEval` is the truth of the linearisation claim: the own polynomial
`linPolyOf` of the identities and limbs evaluates at `x` to `V.linEval` (the opening claim of the
linearisation query).  `htag` bounds the gate tags by the key's fixed commitments. -/
theorem identities_abs
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (τ : Fr p) (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (C : Circuit (Fr p)) (N : ℕ) (ms : List (Msg (Fr p) G₁))
    (ρ : Reps (P := P) τ N ms) (env : PolyEnv (Fr p))
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms)
    (henv : env = extractEnv (P := P) C τ N ms ρ ch.user inst)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F)
    (hForms : FormsEnv C vk F inst ch pr env ρ.poly)
    (hx : ch.x ^ vk.n ≠ 1)
    (htag : ∀ g ∈ C.cs.gates.toList, ∀ P ∈ g.polys.toList, ∀ s,
      Midfall.Spec.firstSimple g = some s → s.index < vk.fixedCommitments.size)
    (hlinEval : (linPolyOf C F vk ch ρ.poly V.ids.toList).eval ch.x = V.linEval) :
    Vanishing.SelectorsLinear C.cs ∧
      QuotientCheck C.n (combine (flatIdentities env C ρ.poly ch) ch.y)
        (limbPolys C F ρ.poly) ch.x ∧
      V.ids.toList = identityEntries env C.cs ch.x
        (permIdentitiesC env C ρ.poly ch) (lookupIdentitiesC env C ρ.poly ch)
        ch.trash (fun i => ρ.poly (idxTrashC C i)) := by
  have hlin : Vanishing.SelectorsLinear C.cs := selectorsLinear_of_core C hK.selectors
  have hVids := identities_values E F vk τ ch inst pr V C N ms ρ env hK hfixSize hms hpr henv
    hqLimbs hA.identities hForms hx
  have hVE : V.linEval = linEvalOf ch V.ids.toList := by
    rw [linEvalOf_eq_linEvalFormula]
    exact hA.linEval
  have hfixed : env.fixed = C.fixedPoly := by
    rw [henv]
    rfl
  exact identities_abs_of_list C vk F ch env ρ.poly V.ids V.linEval hlin hfixed hVids hVE
    hlinEval htag

/-- **`identities_abs`, with `DeltaOf E C`.**  Same as `identities_abs` with the missing relation
between the environment's delta and the circuit's (proposal C27). -/
theorem identities_abs_of_delta
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (τ : Fr p) (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (C : Circuit (Fr p)) (N : ℕ) (ms : List (Msg (Fr p) G₁))
    (ρ : Reps (P := P) τ N ms) (env : PolyEnv (Fr p))
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hK : KeyOf (P := P) C F τ N vk)
    (hD : DeltaOf E C)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms)
    (henv : env = extractEnv (P := P) C τ N ms ρ ch.user inst)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F)
    (hForms : FormsEnv C vk F inst ch pr env ρ.poly)
    (hx : ch.x ^ vk.n ≠ 1)
    (htag : ∀ g ∈ C.cs.gates.toList, ∀ P ∈ g.polys.toList, ∀ s,
      Midfall.Spec.firstSimple g = some s → s.index < vk.fixedCommitments.size)
    (hlinEval : (linPolyOf C F vk ch ρ.poly V.ids.toList).eval ch.x = V.linEval) :
    Vanishing.SelectorsLinear C.cs ∧
      QuotientCheck C.n (combine (flatIdentities env C ρ.poly ch) ch.y)
        (limbPolys C F ρ.poly) ch.x ∧
      V.ids.toList = identityEntries env C.cs ch.x
        (permIdentitiesC env C ρ.poly ch) (lookupIdentitiesC env C ρ.poly ch)
        ch.trash (fun i => ρ.poly (idxTrashC C i)) := by
  have hlin : Vanishing.SelectorsLinear C.cs := selectorsLinear_of_core C hK.selectors
  have hVids := identities_values_of_delta E F vk τ ch inst pr V C N ms ρ env hK hD hfixSize
    hms hpr henv hqLimbs hA.identities hForms hx
  have hVE : V.linEval = linEvalOf ch V.ids.toList := by
    rw [linEvalOf_eq_linEvalFormula]
    exact hA.linEval
  have hfixed : env.fixed = C.fixedPoly := by
    rw [henv]
    rfl
  exact identities_abs_of_list C vk F ch env ρ.poly V.ids V.linEval hlin hfixed hVids hVE
    hlinEval htag

end Midfall.Security.Assembly
