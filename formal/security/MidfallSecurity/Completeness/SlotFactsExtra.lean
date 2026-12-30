import MidfallSecurity.Completeness.Stages

set_option autoImplicit false

namespace Midfall.Security.Completeness

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security.Abstract Midfall.Security.Assembly
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {C : Circuit (Fr p)} {N : ℕ}

/-- `adviceCommitOrder` and the verifier's `adviceReadOrder` are the same order. -/
theorem adviceCommitOrder_eq_readOrder (cs : ConstraintSystem (Fr p)) :
    adviceCommitOrder cs = adviceReadOrder cs := rfl


/-- The element of a list found by `findIdx?`, together with its image under a map. -/
theorem getElem?_map_of_findIdx? {α β : Type} (l : List α) (p : α → Bool) (f : α → β) {i : Nat}
    (h : l.findIdx? p = some i) :
    ∃ x, l[i]? = some x ∧ p x = true ∧ (l.map f)[i]? = some (f x) := by
  obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨l[i], List.getElem?_eq_getElem hi, hp, ?_⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- Mapping a flatMap is flatMapping the composed map. -/
theorem flatMap_map_eq_map_flatMap {α β γ : Type} (xs : List α) (f : α → List β) (g : β → γ) :
    xs.flatMap (fun x => (f x).map g) = (xs.flatMap f).map g := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp only [List.flatMap_cons, List.map_append, ih]

theorem comPolys_prod_getElem? (h : Honest C N) {i : ℕ} (hi : i < permSetsOf C) :
    (comPolys C h)[(adviceCommitOrder C.cs).length + C.cs.lookups.size + i]? =
      some (h.prod i) := by
  unfold comPolys
  have hadv : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hadv]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right
    (l₁ := (adviceCommitOrder C.cs).map h.advice) (by simp [List.length_map]; omega)]
  have hidx1 : (adviceCommitOrder C.cs).length + C.cs.lookups.size + i -
      ((adviceCommitOrder C.cs).map h.advice).length =
      C.cs.lookups.size + i := by simp [List.length_map]; omega
  rw [hidx1]
  rw [List.getElem?_append_right
    (l₁ := List.map h.mult (List.range C.cs.lookups.size)) (by simp [List.length_map])]
  have hidx2 : C.cs.lookups.size + i -
      (List.map h.mult (List.range C.cs.lookups.size)).length = i := by simp [List.length_map]
  rw [hidx2]
  rw [List.getElem?_append_left (l₁ := List.map h.prod (List.range (permSetsOf C)))
    (by simpa using hi)]
  simp [List.getElem?_map, List.getElem?_range hi]

theorem zip_range_flatMap_succ_length (ns : List ℕ)
    (F : ℕ → ℕ → (Fr p)[X]) (G : ℕ → (Fr p)[X]) :
    ((((List.range ns.length).zip ns).flatMap fun e =>
        (List.range e.2).map (F e.1) ++ [G e.1])).length = (ns.map (· + 1)).sum := by
  rw [List.length_flatMap]
  have hmap : (((List.range ns.length).zip ns).map fun e =>
      ((List.range e.2).map (F e.1) ++ [G e.1]).length) = ns.map (· + 1) := by
    have h := map_zip_range (xs := ns) (f := fun n => n + 1)
    rw [← h]
    apply List.map_congr_left
    intro e _
    simp [List.length_append, List.length_map, List.length_range]
  rw [hmap]

theorem slotCommit_permProduct (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof i : ℕ) (hi : i < permSetsOf C) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.permProduct proof i) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.permProduct proof i) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, a, hget, hQ⟩ := hsc
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hlen : (adviceReadOrder vk.cs).length = (adviceCommitOrder C.cs).length := by
    rw [hk.cs, ← adviceCommitOrder_eq_readOrder C.cs]
  have hlen2 : vk.cs.lookups.size = C.cs.lookups.size := by rw [hk.cs]
  rw [hlen, hlen2] at hget
  have hcom := comPolys_prod_getElem? h hi
  rw [hcom] at hget
  have ha : a = h.prod i := (Option.some.inj hget).symm
  rw [← hQ, ha]

/-- At an advice position, `comPolys` reads the honest advice polynomial. -/
theorem comPolys_advice_getElem? (h : Honest C N) {a : ℕ}
    (ha : a < (adviceCommitOrder C.cs).length) :
    (comPolys C h)[a]? = some (h.advice ((adviceCommitOrder C.cs)[a])) := by
  unfold comPolys
  have hpref : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hpref]
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (l₁ := (adviceCommitOrder C.cs).map h.advice)
    (by simpa using ha)]
  simp [List.getElem?_map, List.getElem?_eq_getElem ha]

/-- Direct index formula for the advice block of `comPolys`. -/
theorem comPolys_advice_getElem?_map (h : Honest C N) {a : ℕ}
    (ha : a < (adviceCommitOrder C.cs).length) :
    (comPolys C h)[a]? = some (h.advice ((adviceCommitOrder C.cs)[a])) :=
  comPolys_advice_getElem? h ha

theorem comPolys_mult_getElem? (h : Honest C N) {l : ℕ} (hl : l < C.cs.lookups.size) :
    (comPolys C h)[(adviceCommitOrder C.cs).length + l]? = some (h.mult l) := by
  unfold comPolys
  have hadv : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hadv]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right
    (l₁ := (adviceCommitOrder C.cs).map h.advice) (by simp)]
  have hidx : (adviceCommitOrder C.cs).length + l -
      ((adviceCommitOrder C.cs).map h.advice).length = l := by simp
  rw [hidx]
  rw [List.getElem?_append_left (l₁ := List.map h.mult (List.range C.cs.lookups.size))
    (by simpa using hl)]
  simp [List.getElem?_map, List.getElem?_range hl]

theorem slotCommit_lookupM (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof l : ℕ) (hl : l < C.cs.lookups.size) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.lookupM proof l) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.lookupM proof l) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, a, hget, hQ⟩ := hsc
  have hlen : (adviceReadOrder vk.cs).length = (adviceCommitOrder C.cs).length := by
    rw [hk.cs, ← adviceCommitOrder_eq_readOrder C.cs]
  rw [hlen] at hget
  have hcom := comPolys_mult_getElem? h hl
  rw [hcom] at hget
  have ha : a = h.mult l := (Option.some.inj hget).symm
  rw [← hQ, ha]

theorem slotCommit_advice (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof col : ℕ) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.advice proof col) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.advice proof col) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, hbind⟩ := hsc
  cases hpos : Formulas.adviceCommitPos vk.cs col with
  | none => simp [hpos] at hbind
  | some a =>
    simp only [hpos, Option.bind_some] at hbind
    cases hget : (comPolys C h)[a]? with
    | none => simp [hget] at hbind
    | some f =>
      simp only [hget, Option.map_some, Option.some.injEq] at hbind
      have hpos' : (adviceCommitOrder C.cs).findIdx? (fun i => i == col) = some a := by
        have hpos0 : (adviceReadOrder C.cs).findIdx? (fun i => i == col) = some a := by
          rw [hk.cs] at hpos
          simpa [Formulas.adviceCommitPos] using hpos
        rwa [adviceCommitOrder_eq_readOrder]
      obtain ⟨x, hxget, hpx, -⟩ := getElem?_map_of_findIdx? (adviceCommitOrder C.cs)
        (fun i => i == col) h.advice hpos'
      have hxlt : a < (adviceCommitOrder C.cs).length :=
        (List.findIdx?_eq_some_iff_getElem.mp hpos').1
      have hxcol : x = col := by simpa using hpx
      have hcom := comPolys_advice_getElem? h hxlt
      rw [List.getElem?_eq_getElem hxlt] at hxget
      have hxeq : (adviceCommitOrder C.cs)[a] = x := Option.some.inj hxget
      rw [hxeq, hxcol] at hcom
      rw [hget] at hcom
      have hf : f = h.advice col := Option.some.inj hcom
      rw [← hbind, hf]

end Midfall.Security.Completeness
