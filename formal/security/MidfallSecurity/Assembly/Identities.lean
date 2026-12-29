import MidfallSecurity.Assembly.Bad
import MidfallSecurity.Piop.Permutation.Adapter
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

end Midfall.Security.Assembly
