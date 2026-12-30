import MidfallSecurity.Completeness.Stages

set_option autoImplicit false

namespace Midfall.Security.Completeness

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security.Abstract Midfall.Security.Assembly Midfall.Security.Opening
open Polynomial
open Midfall.Gen (ProtocolPlan)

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

/-- Accessing a block of a `flatMap` at its offset. -/
theorem flatMap_getElem?_take {α β : Type} (L : List α) (B : α → List β) :
    ∀ (i : ℕ) (hi : i < L.length) (j : ℕ) (hj : j < (B (L[i]'hi)).length),
      (L.flatMap B)[((L.take i).map fun a => (B a).length).sum + j]? =
        (B (L[i]'hi))[j]? := by
  intro i
  induction L generalizing i with
  | nil => intro hi; simp at hi
  | cons a t ih =>
    intro hi j hj
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        List.flatMap_cons]
      change (B a ++ List.flatMap B t)[j]? = (B a)[j]?
      rw [List.getElem?_append_left (by simpa using hj)]
    | succ i' =>
      have hi' : i' < t.length := by simpa using hi
      have hrec := ih i' hi' j hj
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
      have hlen : (B a).length ≤ (B a).length + ((t.take i').map fun a => (B a).length).sum + j := by omega
      rw [List.getElem?_append_right hlen]
      have hsub : (B a).length + ((t.take i').map fun a => (B a).length).sum + j -
          (B a).length = ((t.take i').map fun a => (B a).length).sum + j := by omega
      rw [hsub]
      exact hrec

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

theorem zip_range_block_take_sum (ns : List ℕ)
    (F : ℕ → ℕ → (Fr p)[X]) (G : ℕ → (Fr p)[X]) :
    ∀ (l : ℕ), l ≤ ns.length →
      ((((List.range ns.length).zip ns).take l).map fun e =>
          ((List.range e.2).map (F e.1) ++ [G e.1]).length).sum =
        ((ns.take l).map (· + 1)).sum := by
  intro l
  induction l generalizing ns with
  | zero => intro _; simp
  | succ l ih =>
    intro hl
    cases ns with
    | nil => simp at hl
    | cons a t =>
      have hl' : l ≤ t.length := by simpa using hl
      have hzip : (List.range (a :: t).length).zip (a :: t) =
          (0, a) :: (((List.range t.length).zip t).map (Prod.map Nat.succ id)) := by
        simp only [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons]
        rw [List.zip_map_left]
      rw [hzip]
      have htake : ((0, a) :: (((List.range t.length).zip t).map
          (Prod.map Nat.succ id))).take (l + 1) =
          (0, a) :: ((((List.range t.length).zip t).map
            (Prod.map Nat.succ id)).take l) := by
        simp
      rw [htake]
      rw [List.map_cons, List.sum_cons]
      have hhead : ((List.range a).map (F 0) ++ [G 0]).length = a + 1 := by
        simp [List.length_append, List.length_map, List.length_range]
      rw [hhead]
      have htail : ((((List.range t.length).zip t).map
          (Prod.map Nat.succ id)).take l).map (fun e =>
            ((List.range e.2).map (F e.1) ++ [G e.1]).length) =
          (((List.range t.length).zip t).take l).map (fun e =>
            ((List.range e.2).map (F e.1) ++ [G e.1]).length) := by
        rw [← List.map_take, List.map_map]
        apply List.map_congr_left
        intro e _
        simp [Function.comp_def, Prod.map, List.length_append, List.length_map,
          List.length_range]
      rw [htail, ih t hl']
      simp [List.take_succ_cons, List.map_cons, List.sum_cons]

theorem comPolys_helper_getElem? (h : Honest C N) {l j : ℕ}
    (hl : l < C.cs.lookups.size)
    (hj : j < (helperCountsOf C).getD l 0) :
    (comPolys C h)[(adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).take l |>.map (· + 1)).sum + j]? = some (h.helper l j) := by
  unfold comPolys
  have hadv : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hadv]
  simp only [List.append_assoc]
  have hhcLen : (helperCountsOf C).length = C.cs.lookups.size := by simp [helperCountsOf]
  have hl' : l < (helperCountsOf C).length := by omega
  have hgd : (helperCountsOf C).getD l 0 = (helperCountsOf C)[l]'hl' := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']; rfl
  have hjget : j < (helperCountsOf C)[l]'hl' := by rwa [← hgd]
  have hjlt : j < ((helperCountsOf C)[l]'hl').succ := by omega
  let L := (List.range C.cs.lookups.size).zip (helperCountsOf C)
  have hLlen : l < L.length := by
    simp [L, List.length_zip, hhcLen]
    exact hl
  have hLget : L[l]'hLlen = (l, (helperCountsOf C)[l]'hl') := by
    simp [L, List.getElem_zip]
  let B : ℕ × ℕ → List (Polynomial (Fr p)) := fun e =>
    (List.range e.2).map (h.helper e.1) ++ [h.acc e.1]
  have hblockLen : (B (L[l]'hLlen)).length = ((helperCountsOf C)[l]'hl') + 1 := by
    rw [hLget]
    simp [B, List.length_append, List.length_map, List.length_range]
  have hjblk : j < (B (L[l]'hLlen)).length := by rw [hblockLen]; exact hjlt
  have hflat := flatMap_getElem?_take L B l hLlen j hjblk
  have hflat' : (L.flatMap B)[((L.take l).map fun a => (B a).length).sum + j]? =
      some (h.helper l j) := by
    rw [hflat, hLget]
    simp only [B]
    rw [List.getElem?_append_left (by simp [List.length_map, List.length_range]; exact hjget)]
    simp [List.getElem?_map, List.getElem?_range, hjget]
  have hsumTake : (((L.take l).map fun a => (B a).length).sum) =
      ((helperCountsOf C).take l |>.map (· + 1)).sum := by
    have h := zip_range_block_take_sum (helperCountsOf C) (fun l j => h.helper l j) h.acc l
      (by omega)
    simpa [L, B, hhcLen] using h
  rw [List.getElem?_append_right (l₁ := List.map h.advice (adviceCommitOrder C.cs))
    (by simp [List.length_map]; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.mult (List.range C.cs.lookups.size))
    (by simp [List.length_map, List.length_range]; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.prod (List.range (permSetsOf C)))
    (by simp [List.length_map, List.length_range]; omega)]
  have hidx : (adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).take l |>.map (· + 1)).sum + j -
          (List.map h.advice (adviceCommitOrder C.cs)).length -
        (List.map h.mult (List.range C.cs.lookups.size)).length -
      (List.map h.prod (List.range (permSetsOf C))).length =
      ((L.take l).map fun a => (B a).length).sum + j := by
    rw [hsumTake]
    simp only [List.length_map, List.length_range]
    omega
  obtain ⟨hgetBound, -⟩ := List.getElem?_eq_some_iff.mp hflat'
  rw [hidx]
  rw [List.getElem?_append_left hgetBound]
  exact hflat'

theorem comPolys_acc_getElem? (h : Honest C N) {l : ℕ}
    (hl : l < C.cs.lookups.size) :
    (comPolys C h)[(adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).take l |>.map (· + 1)).sum + (helperCountsOf C).getD l 0]? =
      some (h.acc l) := by
  unfold comPolys
  have hadv : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hadv]
  simp only [List.append_assoc]
  have hhcLen : (helperCountsOf C).length = C.cs.lookups.size := by simp [helperCountsOf]
  have hl' : l < (helperCountsOf C).length := by omega
  have hgd : (helperCountsOf C).getD l 0 = (helperCountsOf C)[l]'hl' := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']; rfl
  rw [hgd]
  let n := (helperCountsOf C)[l]'hl'
  let L := (List.range C.cs.lookups.size).zip (helperCountsOf C)
  have hLlen : l < L.length := by
    simp [L, List.length_zip, hhcLen]
    exact hl
  have hLget : L[l]'hLlen = (l, n) := by
    simp [L, List.getElem_zip, n]
  let B : ℕ × ℕ → List (Polynomial (Fr p)) := fun e =>
    (List.range e.2).map (h.helper e.1) ++ [h.acc e.1]
  have hblockLen : (B (L[l]'hLlen)).length = n + 1 := by
    rw [hLget]
    simp [B, List.length_append, List.length_map, List.length_range, n]
  have hjblk : n < (B (L[l]'hLlen)).length := by rw [hblockLen]; omega
  have hflat := flatMap_getElem?_take L B l hLlen n hjblk
  have hflat' : (L.flatMap B)[((L.take l).map fun a => (B a).length).sum + n]? =
      some (h.acc l) := by
    rw [hflat, hLget]
    simp only [B]
    have hleft : (List.map (h.helper l) (List.range n)).length = n := by
      simp [List.length_map, List.length_range]
    rw [List.getElem?_append_right (by omega)]
    have hsub : n - (List.map (h.helper l) (List.range n)).length = 0 := by omega
    rw [hsub]
    simp
  have hsumTake : (((L.take l).map fun a => (B a).length).sum) =
      ((helperCountsOf C).take l |>.map (· + 1)).sum := by
    have h := zip_range_block_take_sum (helperCountsOf C) (fun l j => h.helper l j) h.acc l
      (by omega)
    simpa [L, B, hhcLen] using h
  rw [List.getElem?_append_right (l₁ := List.map h.advice (adviceCommitOrder C.cs))
    (by simp [List.length_map]; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.mult (List.range C.cs.lookups.size))
    (by simp [List.length_map, List.length_range]; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.prod (List.range (permSetsOf C)))
    (by simp [List.length_map, List.length_range]; omega)]
  have hidx : (adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).take l |>.map (· + 1)).sum + n -
          (List.map h.advice (adviceCommitOrder C.cs)).length -
        (List.map h.mult (List.range C.cs.lookups.size)).length -
      (List.map h.prod (List.range (permSetsOf C))).length =
      ((L.take l).map fun a => (B a).length).sum + n := by
    rw [hsumTake]
    simp only [List.length_map, List.length_range]
    omega
  obtain ⟨hgetBound, -⟩ := List.getElem?_eq_some_iff.mp hflat'
  rw [hidx]
  rw [List.getElem?_append_left hgetBound]
  exact hflat'

theorem comPolys_trash_getElem? (h : Honest C N) {i : ℕ} (hi : i < C.cs.trashcans.size) :
    (comPolys C h)[(adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).map (· + 1)).sum + i]? = some (h.trash i) := by
  unfold comPolys
  have hadv : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hadv]
  simp only [List.append_assoc]
  have hhcLen : (helperCountsOf C).length = C.cs.lookups.size := by simp [helperCountsOf]
  have hlenH : (((List.range C.cs.lookups.size).zip (helperCountsOf C)).flatMap fun e =>
      (List.range e.2).map (fun j => h.helper e.1 j) ++ [h.acc e.1]).length =
      ((helperCountsOf C).map (· + 1)).sum := by
    have := zip_range_flatMap_succ_length (helperCountsOf C) (fun l j => h.helper l j) h.acc
    rw [hhcLen] at this
    exact this
  have hlenH' : ((helperCountsOf C).map (· + 1)).sum =
      (helperCountsOf C).sum + (helperCountsOf C).length := sum_map_succ_nat _
  rw [List.getElem?_append_right (l₁ := List.map h.advice (adviceCommitOrder C.cs))
    (by simp; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.mult (List.range C.cs.lookups.size))
    (by simp [List.length_map, List.length_range]; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.prod (List.range (permSetsOf C)))
    (by simp [List.length_map, List.length_range]; omega)]
  rw [List.getElem?_append_right
    (l₁ := ((List.range C.cs.lookups.size).zip (helperCountsOf C)).flatMap fun e =>
      (List.range e.2).map (fun j => h.helper e.1 j) ++ [h.acc e.1])
    (by simp [List.length_map, List.length_range, hlenH]; omega)]
  have hidx : (adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).map (· + 1)).sum + i -
          (List.map h.advice (adviceCommitOrder C.cs)).length -
        (List.map h.mult (List.range C.cs.lookups.size)).length -
      (List.map h.prod (List.range (permSetsOf C))).length -
    (((List.range C.cs.lookups.size).zip (helperCountsOf C)).flatMap fun e =>
      (List.range e.2).map (fun j => h.helper e.1 j) ++ [h.acc e.1]).length = i := by
    rw [hlenH]
    simp only [List.length_map, List.length_range]
    omega
  rw [hidx]
  rw [List.getElem?_append_left (l₁ := List.map h.trash (List.range C.cs.trashcans.size))
    (by simpa using hi)]
  simp [List.getElem?_map, List.getElem?_range hi]

theorem slotCommit_trash (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof i : ℕ) (hi : i < C.cs.trashcans.size) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.trash proof i) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.trash proof i) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, a, hget, hQ⟩ := hsc
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hhelp : helperCountsOf C = helperCounts vk := by
    unfold helperCountsOf helperCounts
    rw [hdeg, ← hk.cs]
  have hlen : (adviceReadOrder vk.cs).length = (adviceCommitOrder C.cs).length := by
    rw [hk.cs, ← adviceCommitOrder_eq_readOrder C.cs]
  have hlen2 : vk.cs.lookups.size = C.cs.lookups.size := by rw [hk.cs]
  rw [← sum_map_succ_nat (helperCounts vk)] at hget
  rw [hlen, hlen2, ← hperm, ← hhelp] at hget
  have hcom := comPolys_trash_getElem? h hi
  rw [hcom] at hget
  have hfeq : a = h.trash i := (Option.some.inj hget).symm
  rw [hfeq] at hQ
  exact hQ.symm

theorem slotCommit_lookupHelper (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof l j : ℕ) (hl : l < C.cs.lookups.size)
    (hj : j < (helperCountsOf C).getD l 0) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.lookupHelper proof l j) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.lookupHelper proof l j) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, a, hget, hQ⟩ := hsc
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hhelp : helperCountsOf C = helperCounts vk := by
    unfold helperCountsOf helperCounts
    rw [hdeg, ← hk.cs]
  have hlen : (adviceReadOrder vk.cs).length = (adviceCommitOrder C.cs).length := by
    rw [hk.cs, ← adviceCommitOrder_eq_readOrder C.cs]
  have hlen2 : vk.cs.lookups.size = C.cs.lookups.size := by rw [hk.cs]
  rw [hlen, hlen2, ← hperm, ← hhelp, ← List.map_take] at hget
  have hcom := comPolys_helper_getElem? h hl hj
  rw [hcom] at hget
  have hfeq : a = h.helper l j := (Option.some.inj hget).symm
  rw [hfeq] at hQ
  exact hQ.symm

theorem slotCommit_lookupAcc (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof l : ℕ) (hl : l < C.cs.lookups.size) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.lookupAcc proof l) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.lookupAcc proof l) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, a, hget, hQ⟩ := hsc
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hhelp : helperCountsOf C = helperCounts vk := by
    unfold helperCountsOf helperCounts
    rw [hdeg, ← hk.cs]
  have hlen : (adviceReadOrder vk.cs).length = (adviceCommitOrder C.cs).length := by
    rw [hk.cs, ← adviceCommitOrder_eq_readOrder C.cs]
  have hlen2 : vk.cs.lookups.size = C.cs.lookups.size := by rw [hk.cs]
  rw [hlen, hlen2, ← hperm, ← hhelp, ← List.map_take, ← List.getD_eq_getElem?_getD] at hget
  have hcom := comPolys_acc_getElem? h hl
  rw [hcom] at hget
  have hfeq : a = h.acc l := (Option.some.inj hget).symm
  rw [hfeq] at hQ
  exact hQ.symm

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

theorem rotateOmega_value_int (d : EvaluationDomain (Fr p)) (x : Fr p) (r : Rotation) :
    d.rotateOmega x (.value r.int) = d.rotateOmega x r := by
  rfl

theorem mapIdx_flatten_eq_zip {α : Type} (g : ℕ → ℕ → List α) :
    ∀ (ns : List ℕ) (k : ℕ),
      ((ns.mapIdx fun i n => g (k + i) n).flatten =
        ((List.range' k ns.length).zip ns).flatMap fun e => g e.1 e.2) := by
  intro ns
  induction ns with
  | nil => intro k; simp
  | cons a t ih =>
    intro k
    rw [List.mapIdx_cons, List.flatten_cons, List.length_cons, List.range'_succ]
    rw [List.zip_cons_cons, List.flatMap_cons]
    simp only [Nat.add_zero]
    congr 1
    have h2 : (t.mapIdx fun i n => g (k + (i + 1)) n) =
        (t.mapIdx fun i n => g ((k + 1) + i) n) := by
      apply List.mapIdx_eq_mapIdx_iff.mpr
      intro i hi
      have hidx : k + (i + 1) = (k + 1) + i := by omega
      rw [hidx]
    rw [h2, ih (k+1)]

theorem rotateOmega_value_zero (d : EvaluationDomain (Fr p)) (x : Fr p) :
    d.rotateOmega x (.value 0) = x := by
  have h := rotateOmega_value_int d x Rotation.cur
  simpa [Rotation.int, rotateOmega_cur] using h

theorem evalsAt_eq_plan_eval (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (h : Honest C N) (inst : Array (Fr p)) (ch : Challenges (Fr p)) (τ : Fr p)
    (hk : KeyOf (P := P) C F τ N vk) :
    ((ProtocolPlan.ofKey vk F).evals.map (fun e : CommitSlot × Int =>
      (slotPoly C h (linPoly F vk C h inst ch) (.onePiece e.1 (1 : G₁))).eval
        (vk.domain.rotateOmega ch.x (.value e.2)))) = evalsAt F vk C h ch.x := by
  let val : CommitSlot × Int → Fr p := fun e =>
    (slotPoly C h (linPoly F vk C h inst ch) (.onePiece e.1 (1 : G₁))).eval
      (vk.domain.rotateOmega ch.x (.value e.2))
  let P : ProtocolPlan := ProtocolPlan.ofKey vk F
  change P.evals.map val = evalsAt F vk C h ch.x
  unfold evalsAt
  rw [ProtocolPlan.evals]
  simp only [List.map_append, List.map_map]
  have hinst :
      List.map (val ∘ fun q : ℕ × Int => (CommitSlot.instance_ 0 q.1, q.2))
          P.instanceQueries =
        List.map (fun x => 0)
          (List.filter (fun q => decide (q.1.index < committedColumns F))
            vk.cs.instanceQueries.toList) := by
    simp [P, ProtocolPlan.ofKey, Gen.queryKeys, List.filter_map, List.map_map,
      Function.comp_def, val, slotPoly]
  have hadv :
      List.map (val ∘ fun q : ℕ × Int => (CommitSlot.advice 0 q.1, q.2))
          P.adviceQueries =
        List.map (fun q => eval (vk.domain.rotateOmega ch.x q.2) (h.advice q.1.index))
          vk.cs.adviceQueries.toList := by
    simp [P, ProtocolPlan.ofKey, Gen.queryKeys, List.map_map, Function.comp_def, val,
      slotPoly, rotateOmega_value_int]
  have hfix :
      List.map (val ∘ fun q : ℕ × Int => (CommitSlot.fixed q.1, q.2)) P.fixedQueries =
        List.map (fun q => eval (vk.domain.rotateOmega ch.x q.2) (C.fixedPoly q.1.index))
          (List.filter (fun q => !vk.cs.hasSimpleSelectorCol q.1.index)
            vk.cs.fixedQueries.toList) := by
    simp [P, ProtocolPlan.ofKey, Gen.queryKeys, List.filter_map, List.map_map,
      Function.comp_def, val, slotPoly, rotateOmega_value_int]
  have hcols : vk.permutation.commitments.size = vk.cs.permutation.columns.size := by
    simpa [hk.cs] using hk.shape.trace.counts.2.1
  have hsig :
      List.map (val ∘ fun i => (CommitSlot.sigma i, 0)) (List.range P.permColumns) =
        List.map (fun j => eval ch.x (C.sigmaPoly j))
          (List.range vk.permutation.commitments.size) := by
    simp only [P, ProtocolPlan.ofKey, List.map_map, Function.comp_def]
    rw [← hcols]
    simp [val, slotPoly, rotateOmega_value_zero]
  have rot_next : vk.domain.rotateOmega ch.x (.value 1) =
      vk.domain.rotateOmega ch.x Rotation.next := by
    have h := rotateOmega_value_int vk.domain ch.x Rotation.next
    simpa [Rotation.int] using h
  have hlast_row : Permutation.negI32 (Permutation.asI32 (blinding vk + 1)) =
      -((blinding vk + 1 : ℕ) : Int) :=
    Midfall.Proofs.Algebra.Stages.lastRow_int (Midfall.Proofs.blinding_le vk)
  have hperm :
      List.map val (P.permEvals 0 P.permSets) =
        List.flatMap
          (fun i =>
            [eval ch.x (h.prod i), eval (vk.domain.rotateOmega ch.x Rotation.next) (h.prod i)] ++
              if i + 1 < permSets vk then
                [eval
                    (vk.domain.rotateOmega ch.x
                      (Rotation.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))))
                    (h.prod i)]
              else [])
          (List.range (permSets vk)) := by
    have hPset : P.permSets = permSets vk := rfl
    have hPlast : P.rotationLast = blinding vk + 1 := rfl
    rw [hPset, Midfall.Proofs.Algebra.Stages.permEvals_eq P (permSets vk) 0]
    simp only [Nat.zero_add, List.map_flatten]
    rw [← List.flatMap_def, List.flatMap_map]
    apply List.flatMap_congr
    intro i hi
    by_cases hlast : i + 1 < permSets vk
    · simp [val, slotPoly, Midfall.Proofs.Algebra.Stages.permNames, hPlast, rotateOmega_value_zero,
        rot_next, hlast_row, hlast]
    · simp [val, slotPoly, Midfall.Proofs.Algebra.Stages.permNames, hPlast, rotateOmega_value_zero,
        rot_next, hlast_row, hlast]
  have htrash :
      List.map (val ∘ fun i => (CommitSlot.trash 0 i, 0)) (List.range P.trash) =
        List.map (fun i => eval ch.x (h.trash i)) (List.range vk.cs.trashcans.size) := by
    simp [P, ProtocolPlan.ofKey, List.map_map, Function.comp_def, val, slotPoly, rotateOmega_value_zero]
  have hlook :
      List.map val (ProtocolPlan.lookupEvals 0 P.helpers) =
        List.flatMap
          (fun e : ℕ × ℕ =>
            [eval ch.x (h.mult e.1)] ++
              (List.range e.2).map (fun j => eval ch.x (h.helper e.1 j)) ++
              [eval ch.x (h.acc e.1),
                eval (vk.domain.rotateOmega ch.x Rotation.next) (h.acc e.1)])
          ((List.range vk.cs.lookups.size).zip (helperCounts vk)) := by
    have hPh : P.helpers = helperCounts vk := rfl
    rw [hPh, Midfall.Proofs.Algebra.Stages.lookupEvals_eq]
    simp only [Nat.zero_add]
    rw [List.map_flatten]
    have hmapidx : (List.map (List.map val)
        ((helperCounts vk).mapIdx fun i n =>
          Midfall.Proofs.Algebra.Stages.lookupEvalNames i n)) =
        ((helperCounts vk).mapIdx fun i n =>
          List.map val (Midfall.Proofs.Algebra.Stages.lookupEvalNames i n)) := by
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp
    rw [hmapidx]
    have hzip := mapIdx_flatten_eq_zip (fun i n =>
      List.map val (Midfall.Proofs.Algebra.Stages.lookupEvalNames i n))
      (helperCounts vk) 0
    simp only [Nat.zero_add] at hzip
    rw [hzip]
    have hlen : (helperCounts vk).length = vk.cs.lookups.size := by simp [helperCounts]
    rw [hlen, ← List.range_eq_range']
    apply List.flatMap_congr
    intro e he
    simp [val, slotPoly, Midfall.Proofs.Algebra.Stages.lookupEvalNames, rotateOmega_value_zero,
      rot_next, List.map_map, Function.comp_def]
  rw [hinst, hadv, hfix, hsig, hperm, hlook, htrash]


theorem evalNamed_eq_val_of_map (P : ProtocolPlan) (rd : Midfall.Proofs.Algebra.Stages.Reads (Fr p) G₁)
    (val : CommitSlot × Int → Fr p) (x : CommitSlot × Int)
    (hmap : P.evals.map val = rd.evals) (hx : x ∈ P.evals) :
    rd.evalNamed P x.1 x.2 = val x := by
  unfold Midfall.Proofs.Algebra.Stages.Reads.evalNamed
  rw [← hmap]
  have hidx : P.evals.idxOf x < P.evals.length := List.idxOf_lt_length_of_mem hx
  have hlen : P.evals.idxOf x < (P.evals.map val).length := by simpa using hidx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, List.getElem_map]
  simp only [Option.getD_some]
  rw [List.getElem_idxOf hidx]

theorem slotEval_honest (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (h : Honest C N) (inst : Array (Fr p)) (ch : Challenges (Fr p)) (τ : Fr p)
    (hk : KeyOf (P := P) C F τ N vk)
    (slot : CommitSlot) (rot : Rotation)
    (hs : (some slot, rot) ∈ queryShape vk F) :
    Formulas.slotEval vk F (evalsAt F vk C h ch.x) slot rot =
      some ((slotPoly C h (linPoly F vk C h inst ch) (.onePiece slot (1 : G₁))).eval
        (vk.domain.rotateOmega ch.x rot)) := by
  let val : CommitSlot × Int → Fr p := fun e =>
    (slotPoly C h (linPoly F vk C h inst ch) (.onePiece e.1 (1 : G₁))).eval
      (vk.domain.rotateOmega ch.x (.value e.2))
  let P : ProtocolPlan := ProtocolPlan.ofKey vk F
  let rd : Midfall.Proofs.Algebra.Stages.Reads (Fr p) G₁ :=
    { pts := [], evals := evalsAt F vk C h ch.x, qEvals := [], user := [],
      theta := 0, beta := 0, gamma := 0, trash := 0, y := 0, x := 0,
      x1 := 0, x2 := 0, x3 := 0, x4 := 0 }
  have hmap : P.evals.map val = rd.evals := by
    simpa [P, val, rd] using evalsAt_eq_plan_eval F vk h inst ch τ hk
  have hlen : rd.evals.length = P.evals.length := by
    rw [← hmap, List.length_map]
  have hEV := rowLin_slotEval_of_mem vk F hk.shape rd hlen slot rot hs
  rw [hEV]
  have hmem : (slot, rot.int) ∈ P.evals := by
    have hcols : vk.permutation.commitments.size = vk.cs.permutation.columns.size := by
      simpa [hk.cs] using hk.shape.trace.counts.2.1
    have hperm := Midfall.Proofs.Algebra.Stages.evals_perm vk F hcols
      (Midfall.Proofs.blinding_le vk)
    have hq_mem : (some slot, rot.int) ∈
        ((queryShape vk F).map fun q : QueryShape => (q.1, q.2.int)) := by
      apply List.mem_map.mpr
      exact ⟨(some slot, rot), hs, rfl⟩
    have hmem_perm := (hperm.mem_iff).mpr hq_mem
    rw [List.mem_append] at hmem_perm
    rcases hmem_perm with hm | hs0
    · rw [List.mem_map] at hm
      obtain ⟨e, he, hpair⟩ := hm
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
      have he1 : e.1 = slot := Option.some.inj h1
      rw [← he1, ← h2]
      exact he
    · simp at hs0
  have hval := evalNamed_eq_val_of_map P rd val (slot, rot.int) hmap hmem
  rw [hval]
  simp [val, rotateOmega_value_int]


/-- The slot evaluation of the parsed honest proof is the honest slot polynomial at the
    rotated challenge. -/
theorem slotEval_parse_honest (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (slot : CommitSlot) (rot : Rotation)
    (hs : (some slot, rot) ∈ queryShape vk F) :
    Formulas.slotEval vk F (Abs.parse vk F (honestMsgs (P := P) h τ)).evals slot rot =
      some ((slotPoly C h (linPoly F vk C h inst ch) (.onePiece slot (1 : G₁))).eval
        (vk.domain.rotateOmega ch.x rot)) := by
  have hparse := parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN
  have hev : (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = evalsAt F vk C h ch.x := by
    rw [hparse, hI.evals]
  rw [hev]
  exact slotEval_honest F vk h inst ch τ hk slot rot hs

/-- The same, with the key's `τ` and obligations available while only the key shape is needed. -/
theorem slotEval_honest_evalsAt (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (h : Honest C N) (inst : Array (Fr p)) (ch : Challenges (Fr p)) (τ : Fr p)
    (hk : KeyOf (P := P) C F τ N vk)
    (slot : CommitSlot) (rot : Rotation)
    (hs : (some slot, rot) ∈ queryShape vk F) :
    Formulas.slotEval vk F (evalsAt F vk C h ch.x) slot rot =
      some ((slotPoly C h (linPoly F vk C h inst ch) (.onePiece slot (1 : G₁))).eval
        (vk.domain.rotateOmega ch.x rot)) :=
  slotEval_honest F vk h inst ch τ hk slot rot hs


theorem parse_limbs_honest (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) :
    (Abs.parse vk F (honestMsgs (P := P) h τ)).limbs =
      h.limbs.map (fun f => commit (P := P) τ f) := by
  have hparse := parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN
  rw [hparse]
  change ((comPolys C h).drop ((comPolys C h).length - quotientLimbs vk F)).map
      (fun f => commit (P := P) τ f) = h.limbs.map (fun f => commit (P := P) τ f)
  congr 1
  let pre : List (Polynomial (Fr p)) :=
    (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) ++
    (List.range C.cs.lookups.size).map h.mult ++
    (List.range (permSetsOf C)).map h.prod ++
    ((List.range C.cs.lookups.size).zip (helperCountsOf C)).flatMap
      (fun e => (List.range e.2).map (h.helper e.1) ++ [h.acc e.1]) ++
    (List.range C.cs.trashcans.size).map h.trash
  have hcom : comPolys C h = pre ++ h.limbs := by simp [comPolys, pre, List.append_assoc]
  rw [hcom, List.length_append, ← hI.limbs, Nat.add_sub_cancel, List.drop_left]

theorem linWeightFixed_toArray (y : Fr p) (ids : List (Option ℕ × Fr p)) (c : ℕ) :
    linWeightFixed y ids.toArray c =
      ((List.range ids.length).map fun j =>
        match ids[j]? with
        | some (some c', e) => if c' = c then y ^ (ids.length - 1 - j) * e else 0
        | _ => 0).sum := by
  unfold linWeightFixed
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp
    rfl

theorem linPoly_commit_eq_linComOf (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    {ids : List (Option ℕ × Fr p)}
    (hids : idsAt F vk C h inst ch ch.x = some ids) :
    commit (P := P) τ (linPoly F vk C h inst ch) =
      Abs.linComOf vk ch.x ch.y (h.limbs.map (fun f => commit (P := P) τ f)) ids.toArray := by
  set wL : ℕ → Fr p := fun i => (1 - ch.x ^ vk.n) * (ch.x ^ (vk.n - 1)) ^ i
  set wF : ℕ → Fr p := fun c =>
    ((List.range ids.length).map fun j =>
      match ids[j]? with
      | some (some c', e) => if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
      | _ => 0).sum
  have hsumL : commit (P := P) τ
      (((List.range h.limbs.length).map fun i =>
        Polynomial.C (wL i) * h.limbs.getD i 0).sum) =
      ((List.range h.limbs.length).map fun i =>
        gsmul (wL i) (commit (P := P) τ (h.limbs.getD i 0))).prod := by
    rw [commit_list_sum, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    rw [Function.comp_apply, commit_C_mul]
  have hsumF : commit (P := P) τ
      (((List.range vk.fixedCommitments.size).map fun c =>
        Polynomial.C (wF c) * C.fixedPoly c).sum) =
      ((List.range vk.fixedCommitments.size).map fun c =>
        gsmul (wF c) (vk.fixedCommitments.getD c 1)).prod := by
    rw [commit_list_sum, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply, commit_C_mul]
    have hc' : c < vk.fixedCommitments.size := List.mem_range.mp hc
    have hcC : c < C.cs.numFixedColumns := by
      have hs := hk.fixedSize
      omega
    have hcf := hk.fixed c hcC
    have hget : vk.fixedCommitments.getD c 1 =
        commit (P := P) τ (C.fixedPoly c) := by
      rw [Array.getD_eq_getD_getElem?, hcf]
      rfl
    rw [hget]
  have hlimbProd : ((List.range (h.limbs.map (fun f => commit (P := P) τ f)).length).map
      fun i => gsmul (wL i) ((h.limbs.map (fun f => commit (P := P) τ f)).getD i 1)) =
      ((List.range h.limbs.length).map fun i =>
        gsmul (wL i) (commit (P := P) τ (h.limbs.getD i 0))) := by
    rw [List.length_map]
    apply List.map_congr_left
    intro i hi
    have hi' : i < h.limbs.length := List.mem_range.mp hi
    have hget : (h.limbs.map (fun f => commit (P := P) τ f)).getD i 1 =
        commit (P := P) τ (h.limbs.getD i 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi'),
        List.getElem_map]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rw [hget]
  unfold linPoly
  simp only [hids, Option.getD_some]
  change commit (P := P) τ
      (((List.map (fun i => Polynomial.C (wL i) * h.limbs.getD i 0)
          (List.range h.limbs.length)).sum) +
        ((List.map (fun c => Polynomial.C (wF c) * C.fixedPoly c)
          (List.range vk.fixedCommitments.size)).sum)) =
    Abs.linComOf vk ch.x ch.y (h.limbs.map (fun f => commit (P := P) τ f)) ids.toArray
  rw [commit_add, hsumL, hsumF, ← hlimbProd]
  rw [linComOf_eq (vk := vk) (x := ch.x) (y := ch.y)
    (limbs := h.limbs.map (fun f => commit (P := P) τ f)) (ids := ids.toArray)]
  have hwF_eq : wF = fun c => linWeightFixed ch.y ids.toArray c := by
    funext c
    exact (linWeightFixed_toArray ch.y ids c).symm
  rw [hwF_eq]
  rw [← msm_range_list (w := wL) (qs := h.limbs.map (fun f => commit (P := P) τ f))]
  rw [← msm_range_array (w := fun c => linWeightFixed ch.y ids.toArray c)
    (arr := vk.fixedCommitments)]
  rw [Array.length_toList]
  congr 1


noncomputable def rawUntagged (y : Fr p) (ids : List (Option ℕ × Fr p)) : List (Fr p) :=
  (List.range ids.length).map fun j =>
    match ids[j]? with
    | some (none, e) => y ^ (ids.length - 1 - j) * e
    | _ => 0

noncomputable def rawTagged (C : Circuit (Fr p)) (x y : Fr p)
    (ids : List (Option ℕ × Fr p)) : List (Fr p) :=
  (List.range ids.length).map fun j =>
    match ids[j]? with
    | some (some c, e) => (C.fixedPoly c).eval x * (y ^ (ids.length - 1 - j) * e)
    | _ => 0

noncomputable def rawWeightList (y : Fr p) (ids : List (Option ℕ × Fr p)) (c : ℕ) : Fr p :=
  ((List.range ids.length).map fun j =>
    match ids[j]? with
    | some (some c', e) => if c' = c then y ^ (ids.length - 1 - j) * e else 0
    | _ => 0).sum

theorem linEvalOf_toArray_eq (y : Fr p) (ids : List (Option ℕ × Fr p)) :
    Abs.linEvalOf y ids.toArray = -(rawUntagged y ids).sum := by
  unfold Abs.linEvalOf rawUntagged
  simp
  rfl

theorem list_sum_range_eq_local (n : ℕ) (f : ℕ → Fr p) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem list_sum_map_add_local {α : Type} (l : List α) (f g : α → Fr p) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, List.sum_cons]; ring

theorem list_sum_map_mul_left_local {α : Type} (l : List α) (a : Fr p) (f : α → Fr p) :
    (l.map fun x => a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x t ih => simp [ih, List.sum_cons, mul_add]

theorem linPoly_eval_eq_linEvalOf (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    {ids : List (Option ℕ × Fr p)}
    (hids : idsAt F vk C h inst ch ch.x = some ids)
    (htag : ∀ t ∈ ids, ∀ c, t.1 = some c → c < vk.fixedCommitments.size)
    (hquot : combined C ch.y ch.x ids = (ch.x ^ vk.n - 1) * quotEval vk.n h.limbs ch.x) :
    (linPoly F vk C h inst ch).eval ch.x = Abs.linEvalOf ch.y ids.toArray := by
  rw [linEvalOf_toArray_eq]
  unfold linPoly
  simp only [hids, Option.getD_some]
  have hcomb_split : combined C ch.y ch.x ids =
      (rawUntagged ch.y ids).sum + (rawTagged C ch.x ch.y ids).sum := by
    unfold combined rawUntagged rawTagged
    have hterm : ∀ j, (ch.y ^ (ids.length - 1 - j) *
        (match ids[j]? with
         | some (some c, e) => (C.fixedPoly c).eval ch.x * e
         | some (none, e) => e
         | none => 0)) =
        (match ids[j]? with
         | some (none, e) => ch.y ^ (ids.length - 1 - j) * e
         | _ => 0) +
        (match ids[j]? with
         | some (some c, e) => (C.fixedPoly c).eval ch.x *
             (ch.y ^ (ids.length - 1 - j) * e)
         | _ => 0) := by
      intro j
      cases hj' : ids[j]? with
      | none => simp [hj']
      | some p =>
        obtain ⟨tag, e⟩ := p
        cases tag with
        | none => simp [hj']
        | some c =>
          simp [hj']
          ring
    have hmm : (List.map (fun j => ch.y ^ (ids.length - 1 - j) *
        (match ids[j]? with
         | some (some c, e) => (C.fixedPoly c).eval ch.x * e
         | some (none, e) => e
         | none => 0)) (List.range ids.length)) =
        (List.map (fun j =>
          (match ids[j]? with
           | some (none, e) => ch.y ^ (ids.length - 1 - j) * e
           | _ => 0) +
          (match ids[j]? with
           | some (some c, e) => (C.fixedPoly c).eval ch.x *
               (ch.y ^ (ids.length - 1 - j) * e)
           | _ => 0)) (List.range ids.length)) := by
      apply List.map_congr_left
      intro j hj
      exact hterm j
    calc (List.map (fun j => ch.y ^ (ids.length - 1 - j) *
        (match ids[j]? with
         | some (some c, e) => (C.fixedPoly c).eval ch.x * e
         | some (none, e) => e
         | none => 0)) (List.range ids.length)).sum
        = (List.map (fun j =>
          (match ids[j]? with
           | some (none, e) => ch.y ^ (ids.length - 1 - j) * e
           | _ => 0) +
          (match ids[j]? with
           | some (some c, e) => (C.fixedPoly c).eval ch.x *
               (ch.y ^ (ids.length - 1 - j) * e)
           | _ => 0)) (List.range ids.length)).sum := congrArg List.sum hmm
      _ = _ := list_sum_map_add_local (List.range ids.length) _ _
  have hfixed_decomp : (rawTagged C ch.x ch.y ids).sum =
      ((List.range vk.fixedCommitments.size).map fun c =>
        (C.fixedPoly c).eval ch.x * rawWeightList ch.y ids c).sum := by
    have hrow : ∀ j, (match ids[j]? with
        | some (some c, e) => (C.fixedPoly c).eval ch.x *
            (ch.y ^ (ids.length - 1 - j) * e)
        | _ => 0) =
        ∑ c ∈ Finset.range vk.fixedCommitments.size,
          (C.fixedPoly c).eval ch.x *
            (match ids[j]? with
             | some (some c', e) => if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
             | _ => 0) := by
      intro j
      cases hj : ids[j]? with
      | none => simp [hj]
      | some p =>
        obtain ⟨tag, e⟩ := p
        cases tag with
        | none => simp [hj]
        | some c =>
          obtain ⟨hjlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
          have hmem : (some c, e) ∈ ids := by
            rw [← hget]
            exact List.getElem_mem hjlt
          have hc : c < vk.fixedCommitments.size := htag (some c, e) hmem c rfl
          rw [Finset.sum_eq_single c]
          · simp [hj]
          · intro b hb hbc
            simp [Ne.symm hbc]
          · intro hcnot
            exact absurd (Finset.mem_range.mpr hc) hcnot
    have hraw : ∀ c : ℕ, rawWeightList ch.y ids c =
        ∑ j ∈ Finset.range ids.length,
          (match ids[j]? with
           | some (some c', e) => if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
           | _ => 0) := by
      intro c
      unfold rawWeightList
      exact list_sum_range_eq_local ids.length _
    have htagged_eq : (rawTagged C ch.x ch.y ids).sum =
        ∑ j ∈ Finset.range ids.length,
          ∑ c ∈ Finset.range vk.fixedCommitments.size,
            (C.fixedPoly c).eval ch.x *
              (match ids[j]? with
               | some (some c', e) => if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
               | _ => 0) := by
      unfold rawTagged
      rw [list_sum_range_eq_local]
      apply Finset.sum_congr rfl
      intro j hj
      exact hrow j
    rw [htagged_eq, Finset.sum_comm]
    rw [list_sum_range_eq_local]
    apply Finset.sum_congr rfl
    intro c hc
    rw [hraw c, Finset.mul_sum]
  have eval_list_sum : ∀ L : List (Polynomial (Fr p)),
      (L.sum).eval ch.x = (L.map fun p => p.eval ch.x).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih => simp [ih, Polynomial.eval_add]
  have hLHS :
      eval ch.x
        ((List.map (fun i => Polynomial.C ((1 - ch.x ^ vk.n) *
            (ch.x ^ (vk.n - 1)) ^ i) * h.limbs.getD i 0)
            (List.range h.limbs.length)).sum +
          (List.map (fun c =>
            Polynomial.C (((List.range ids.length).map fun j =>
              match ids[j]? with
              | some (some c', e) =>
                  if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
              | _ => 0).sum) * C.fixedPoly c)
            (List.range vk.fixedCommitments.size)).sum) =
        ((List.range h.limbs.length).map fun i =>
          ((1 - ch.x ^ vk.n) * (ch.x ^ (vk.n - 1)) ^ i) *
            (h.limbs.getD i 0).eval ch.x).sum +
        ((List.range vk.fixedCommitments.size).map fun c =>
          (C.fixedPoly c).eval ch.x * rawWeightList ch.y ids c).sum := by
    rw [Polynomial.eval_add, eval_list_sum, eval_list_sum]
    congr 1
    · congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      simp [Polynomial.eval_mul]
    · congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro c hc
      simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_C]
      unfold rawWeightList
      rw [mul_comm]
  have hlimb :
      ((List.range h.limbs.length).map fun i =>
        ((1 - ch.x ^ vk.n) * (ch.x ^ (vk.n - 1)) ^ i) *
          (h.limbs.getD i 0).eval ch.x).sum =
      (1 - ch.x ^ vk.n) * quotEval vk.n h.limbs ch.x := by
    unfold quotEval
    rw [← list_sum_map_mul_left_local (List.range h.limbs.length)
      (1 - ch.x ^ vk.n)
      (fun i => (ch.x ^ (vk.n - 1)) ^ i * (h.limbs.getD i 0).eval ch.x)]
    congr 1
    apply List.map_congr_left
    intro i hi
    ring
  have hcombined : (ch.x ^ vk.n - 1) * quotEval vk.n h.limbs ch.x =
      (rawUntagged ch.y ids).sum + (rawTagged C ch.x ch.y ids).sum := by
    rw [← hquot, hcomb_split]
  refine Eq.trans hLHS ?_
  rw [hlimb, ← hfixed_decomp]
  have hqneg : (1 - ch.x ^ vk.n) * quotEval vk.n h.limbs ch.x =
      -(rawUntagged ch.y ids).sum - (rawTagged C ch.x ch.y ids).sum := by
    rw [show (1 : Fr p) - ch.x ^ vk.n = -(ch.x ^ vk.n - 1) by ring]
    rw [neg_mul, hcombined]
    ring
  rw [hqneg]
  ring



/-- The linearisation commitment of the parsed honest proof. -/
theorem linPoly_commit_eq_linComOf_parse (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    {ids : List (Option ℕ × Fr p)}
    (hids : idsAt F vk C h inst ch ch.x = some ids) :
    commit (P := P) τ (linPoly F vk C h inst ch) =
      Abs.linComOf vk ch.x ch.y (Abs.parse vk F (honestMsgs (P := P) h τ)).limbs
        ids.toArray := by
  rw [parse_limbs_honest E H F vk τ inst h ch hk hI hN]
  exact linPoly_commit_eq_linComOf E H F vk τ inst h ch hk hI hids

/-- The linearisation value of the honest polynomial, from the quotient identity at `x`. -/
theorem linPoly_eval_eq_linEvalOf_of_honest (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    {ids : List (Option ℕ × Fr p)}
    (hids : idsAt F vk C h inst ch ch.x = some ids)
    (htag : ∀ t ∈ ids, ∀ c, t.1 = some c → c < vk.fixedCommitments.size) :
    (linPoly F vk C h inst ch).eval ch.x = Abs.linEvalOf ch.y ids.toArray := by
  obtain ⟨ids', hids', hquot'⟩ := hI.quotient ch.x hN.xOff
  have heq : ids' = ids := Option.some.inj (hids'.symm.trans hids)
  subst heq
  exact linPoly_eval_eq_linEvalOf F vk inst h ch hids htag hquot'

end Midfall.Security.Completeness
