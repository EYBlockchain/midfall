import MidfallSecurity.Assembly.OpeningCongr
import MidfallSecurity.Assembly.Game

/-!
# Reconstruction of the challenge prefix from the challenge list

`challengeList vk ch` lists the user challenges in phase order followed by the ten named
challenges.  For the closed-form challenges `Abs.challenges`, the prefix reconstruction
`chOfPrefix` recovers the same record (`abs_challenges_eq_chOfPrefix`).  The proof is the
idempotence of the scattered user array (`scatterIndexed_rescatter`); the named challenges are
read at their offsets.
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Opening
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable {α : Type}

private def scatterList (n : ℕ) (d : α) (pairs : List (ℕ × α)) : List α :=
  pairs.foldl (fun acc e => if e.1 < n then acc.set e.1 e.2 else acc) (List.replicate n d)

private theorem scatterList_length (n : ℕ) (d : α) (pairs : List (ℕ × α)) :
    (scatterList n d pairs).length = n := by
  unfold scatterList
  have h : ∀ (pairs : List (ℕ × α)) (acc : List α), acc.length = n →
      (pairs.foldl (fun acc e => if e.1 < n then acc.set e.1 e.2 else acc) acc).length = n := by
    intro pairs
    induction pairs with
    | nil => intro acc h; simpa using h
    | cons e rest ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      split
      · simp [List.length_set, h]
      · exact h
  exact h pairs (List.replicate n d) (by simp)

private theorem getD_set_of_lt (acc : List α) (j : ℕ) (v d : α) (i : ℕ)
    (hj : j < acc.length) :
    (acc.set j v).getD i d = if j = i then v else acc.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hji : j = i
  · subst hji; simp [hj]
  · simp [hji]

private theorem scatterList_getElem? (n : ℕ) (d : α) (pairs : List (ℕ × α)) (i : ℕ)
    (hi : i < n) :
    (scatterList n d pairs)[i]? =
      some (pairs.foldl (fun v e => if e.1 = i then e.2 else v) d) := by
  unfold scatterList
  have h : ∀ (pairs : List (ℕ × α)) (acc : List α), acc.length = n →
      (pairs.foldl (fun acc e => if e.1 < n then acc.set e.1 e.2 else acc) acc)[i]? =
        some (pairs.foldl (fun v e => if e.1 = i then e.2 else v) (acc.getD i d)) := by
    intro pairs
    induction pairs with
    | nil =>
      intro acc hlen
      simp only [List.foldl_nil]
      have hi' : i < acc.length := by omega
      rw [List.getElem?_eq_getElem hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      simp
    | cons e rest ih =>
      intro acc hlen
      rw [List.foldl_cons, List.foldl_cons]
      have hlen1 : (if e.1 < n then acc.set e.1 e.2 else acc).length = n := by
        split
        · simp [List.length_set, hlen]
        · exact hlen
      have hacc1 : (if e.1 < n then acc.set e.1 e.2 else acc).getD i d =
          (if e.1 = i then e.2 else acc.getD i d) := by
        split
        · rename_i hlt
          exact getD_set_of_lt acc e.1 e.2 d i (by omega)
        · rename_i hnot
          have hne : e.1 ≠ i := by omega
          simp [hne]
      rw [ih (if e.1 < n then acc.set e.1 e.2 else acc) hlen1, hacc1]
  have h := h pairs (List.replicate n d) (by simp)
  have hd : (List.replicate n d).getD i d = d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hi]
  rw [h, hd]

private theorem array_getD_toArray (l : List α) (i : ℕ) (d : α) :
    (l.toArray).getD i d = l.getD i d := by
  by_cases hi : i < l.length
  · have hsz : i < l.toArray.size := by simpa using hi
    have hEq : l.toArray[i] = l[i] := by
      apply Option.some.inj
      rw [← Array.getElem?_eq_getElem hsz, List.getElem?_toArray, List.getElem?_eq_getElem hi]
    rw [Array.getD, dif_pos hsz]
    change l.toArray[i] = l.getD i d
    rw [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp
  · have hsz : ¬ i < l.toArray.size := by simpa using hi
    rw [Array.getD, dif_neg hsz, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)]
    simp

private theorem array_toList_getElem?_eq_getD (a : Array α) (d : α) (i : ℕ)
    (hi : i < a.size) :
    a.toList[i]? = some (a.getD i d) := by
  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hi]
  congr 1
  rw [Array.getD, dif_pos hi]
  rfl

private theorem scatterIndexed_getD (n : ℕ) (d : α) (pairs : List (ℕ × α)) (i : ℕ)
    (hi : i < n) :
    (scatterIndexed n d pairs).getD i d =
      pairs.foldl (fun v e => if e.1 = i then e.2 else v) d := by
  have h := scatterList_getElem? n d pairs i hi
  have hlen := scatterList_length n d pairs
  have hsz : i < (scatterList n d pairs).length := by omega
  change (scatterList n d pairs).toArray.getD i d = _
  rw [array_getD_toArray, List.getD_eq_getElem?_getD]
  change (scatterList n d pairs)[i]?.getD d = _
  rw [h]
  rfl

private theorem foldl_key_eq (l : List (ℕ × α)) (i : ℕ) (d hval : α)
    (h : ∀ e ∈ l, e.1 = i → e.2 = hval) :
    l.foldl (fun v e => if e.1 = i then e.2 else v) d =
      if ∃ e ∈ l, e.1 = i then hval else d := by
  induction l generalizing d with
  | nil => simp
  | cons e rest ih =>
    rw [List.foldl_cons]
    by_cases he : e.1 = i
    · have he2 : e.2 = hval := h e List.mem_cons_self he
      rw [ite_eq_left he]
      have hrest : ∀ x ∈ rest, x.1 = i → x.2 = hval := by
        intro x hx hxi
        exact h x (List.mem_cons_of_mem _ hx) hxi
      rw [he2]
      rw [ih (d := hval) hrest]
      have hx' : ∃ x ∈ e :: rest, x.1 = i := ⟨e, List.mem_cons_self, he⟩
      rw [ite_eq_left hx']
      split <;> rfl
    · rw [ite_eq_right he]
      have hrest : ∀ x ∈ rest, x.1 = i → x.2 = hval := by
        intro x hx hxi
        exact h x (List.mem_cons_of_mem _ hx) hxi
      rw [ih d hrest]
      have hiff : (∃ x ∈ e :: rest, x.1 = i) ↔ ∃ x ∈ rest, x.1 = i := by
        constructor
        · rintro ⟨x, hxm, hxi⟩
          rcases List.mem_cons.mp hxm with rfl | hxr
          · exact absurd hxi he
          · exact ⟨x, hxr, hxi⟩
        · intro hx; obtain ⟨x, hxm, hxi⟩ := hx; exact ⟨x, List.mem_cons_of_mem _ hxm, hxi⟩
      by_cases hx : ∃ x ∈ rest, x.1 = i
      · rw [ite_eq_left hx, ite_eq_left (hiff.mpr hx)]
      · rw [ite_eq_right hx, ite_eq_right (fun hh => hx (hiff.mp hh))]

private theorem scatterIndexed_rescatter (n : ℕ) (d : α) (idx : List ℕ) (vals : List α) :
    scatterIndexed n d
        (idx.zip (idx.map fun i => (scatterIndexed n d (idx.zip vals)).getD i d)) =
      scatterIndexed n d (idx.zip vals) := by
  set P : List (ℕ × α) := idx.zip vals with hP
  let v : ℕ → α := fun j => (scatterIndexed n d P).getD j d
  set Q : List (ℕ × α) := idx.zip (idx.map v) with hQ
  apply Array.ext'
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have hsz1 : (scatterIndexed n d Q).size = n := by
      unfold scatterIndexed
      change (scatterList n d Q).toArray.size = n
      rw [List.size_toArray, scatterList_length]
    have hsz2 : (scatterIndexed n d P).size = n := by
      unfold scatterIndexed
      change (scatterList n d P).toArray.size = n
      rw [List.size_toArray, scatterList_length]
    rw [array_toList_getElem?_eq_getD _ _ i (by omega),
      array_toList_getElem?_eq_getD _ _ i (by omega)]
    congr 1
    rw [scatterIndexed_getD n d Q i hi, scatterIndexed_getD n d P i hi]
    set hval : α := (scatterIndexed n d P).getD i d with hhval
    have hall : ∀ e ∈ Q, e.1 = i → e.2 = hval := by
      intro e he hei
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
      have hklen : k < idx.length := by
        have hlen : Q.length = idx.length := by
          simp [hQ, List.length_zip, List.length_map]
        omega
      have hkzip : k < (idx.zip (idx.map v)).length := by
        rw [List.length_zip, List.length_map]
        exact Nat.lt_min.mpr ⟨hklen, hklen⟩
      have hgetk := List.getElem_zip (l := idx) (l' := idx.map v) (i := k) (h := hkzip)
      have hget' : (idx.zip (idx.map v))[k]'hkzip = e := by
        simpa [Q] using hget
      have he_eq : e = (idx[k]'hklen, v (idx[k]'hklen)) := by
        rw [← hget', hgetk]
        simp [List.getElem_map, v]
      rw [he_eq] at hei ⊢
      simp only at hei ⊢
      rw [hei]
    rw [foldl_key_eq Q i d hval hall]
    rw [← scatterIndexed_getD n d P i hi]
    rw [← hhval]
    by_cases hex : ∃ e ∈ Q, e.1 = i
    · rw [ite_eq_left hex]
    · rw [ite_eq_right hex]
      have hnoQ : ¬ ∃ e ∈ idx.zip (idx.map v), e.1 = i := by
        simpa [Q] using hex
      have hi_notmem : i ∉ idx := by
        intro hmem
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
        have hkzip : k < (idx.zip (idx.map v)).length := by
          rw [List.length_zip, List.length_map]
          exact Nat.lt_min.mpr ⟨hk, hk⟩
        have hgetk := List.getElem_zip (l := idx) (l' := idx.map v) (i := k) (h := hkzip)
        have hpair : (idx[k]'hk, v (idx[k]'hk)) ∈ idx.zip (idx.map v) := by
          have hmemz := List.getElem_mem hkzip
          convert hmemz using 1
          rw [hgetk]
          simp [List.getElem_map, v]
        exact hnoQ ⟨_, hpair, hget⟩
      have hnomatchP : ¬ ∃ e ∈ P, e.1 = i := by
        rintro ⟨e, he, hei⟩
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
        have hkidx : k < idx.length := by
          have hlenP : P.length ≤ idx.length := by rw [hP, List.length_zip]; exact Nat.min_le_left _ _
          exact lt_of_lt_of_le hk hlenP
        have hkzipP : k < (idx.zip vals).length := by
          rw [hP] at hk; exact hk
        have hkvals : k < vals.length := by
          rw [List.length_zip] at hkzipP
          exact lt_of_lt_of_le hkzipP (Nat.min_le_right _ _)
        have hgetkP := List.getElem_zip (l := idx) (l' := vals) (i := k) (h := hkzipP)
        have hzipget : P[k]'hk = (idx[k]'hkidx, vals[k]'hkvals) := by
          simpa only [hP] using hgetkP
        have he1 : e.1 = idx[k]'hkidx := by
          rw [← hget, hzipget]
        have hmem : i ∈ idx := List.mem_iff_getElem.mpr ⟨k, hkidx, he1.symm.trans hei⟩
        exact hi_notmem hmem
      have hPfold : P.foldl (fun v e => if e.1 = i then e.2 else v) d = d := by
        have h := foldl_key_eq P i d d (by intro e he hei; exact absurd ⟨e, he, hei⟩ hnomatchP)
        rw [h]
        rw [ite_eq_right hnomatchP]
      have hval_d : hval = d := by
        rw [hhval]
        rw [scatterIndexed_getD n d P i hi]
        exact hPfold
      exact hval_d.symm
  · have hsz1 : (scatterIndexed n d
        (idx.zip (idx.map fun i => (scatterIndexed n d (idx.zip vals)).getD i d))).size = n := by
      unfold scatterIndexed
      change (scatterList n d _).toArray.size = n
      rw [List.size_toArray, scatterList_length]
    have hsz2 : (scatterIndexed n d (idx.zip vals)).size = n := by
      unfold scatterIndexed
      change (scatterList n d _).toArray.size = n
      rw [List.size_toArray, scatterList_length]
    have hl1 : (scatterIndexed n d
        (idx.zip (idx.map fun i => (scatterIndexed n d (idx.zip vals)).getD i d))).toList.length = n := by
      simpa using hsz1
    have hl2 : (scatterIndexed n d (idx.zip vals)).toList.length = n := by
      simpa using hsz2
    have hle : n ≤ i := by omega
    rw [List.getElem?_eq_none (by omega : (scatterIndexed n d
        (idx.zip (idx.map fun i => (scatterIndexed n d (idx.zip vals)).getD i d))).toList.length ≤ i),
      List.getElem?_eq_none (by omega : (scatterIndexed n d (idx.zip vals)).toList.length ≤ i)]


private theorem scatter_zip_take_append {N : ℕ} (idx : List ℕ) (f : ℕ → Fr p)
    (named : List (Fr p)) :
    scatterIndexed N 0 (idx.zip ((List.map f idx ++ named).take idx.length)) =
      scatterIndexed N 0 (idx.zip (List.map f idx)) := by
  have hlen : idx.length ≤ (List.map f idx).length := by simp
  rw [List.take_append_of_le_length hlen]
  rw [show idx.length = (List.map f idx).length from (List.length_map f).symm]
  rw [List.take_length]

/-- **The prefix reconstruction recovers the abstract challenges.** -/
theorem abs_challenges_eq_chOfPrefix (H : Hash) (E : VerifierEnv p G₁ G₂ Gₜ)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) :
    chOfPrefix vk.cs (Midfall.Security.challengeList vk
        (Abs.challenges H E F vk inst ms)) =
      Abs.challenges H E F vk inst ms := by
  -- Unfold the record and split into field equalities.
  unfold chOfPrefix userArrOf Midfall.Security.challengeList Abs.challenges uLenOf userIdxOf
  dsimp only
  rw [Challenges.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- user
    rw [scatter_zip_take_append]
    exact scatterIndexed_rescatter _ _ _ _
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]

/-- The same with the circuit's constraint system: when `vk.cs = C.cs`, reconstructing from
    `challengeList vk (Abs.challenges …)` with `C.cs` recovers the abstract challenges. -/
theorem chOfPrefix_challengeList_of_abs {C : Circuit (Fr p)}
    (H : Hash) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hcs : vk.cs = C.cs) :
    chOfPrefix C.cs (Midfall.Security.challengeList vk
        (Abs.challenges H E F vk inst ms)) =
      Abs.challenges H E F vk inst ms := by
  rw [← hcs]
  exact abs_challenges_eq_chOfPrefix H E F vk inst ms

/-- **The raw challenge list round-trips through the abstract record.**  For any raw list
    `ch` (not only a chain's digest reductions), reconstructing the record with
    `challengesOfList` and reading its challenge list back gives the same record. -/
theorem chOfPrefix_challengeList_challengesOfList
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (ch : List (Fr p)) :
    chOfPrefix vk.cs (Midfall.Security.challengeList vk
        (challengesOfList E F vk ch)) =
      challengesOfList E F vk ch := by
  let N := vk.cs.numChallenges
  let idx : List ℕ := vk.cs.phases.flatMap fun ph =>
    (List.range N).filter fun i =>
      (vk.cs.challengePhase[i]?.map (·.val)) == some ph.val
  let nU : ℕ := (vk.cs.phases.map (phaseChallenges vk.cs)).sum
  let user0 : Array (Fr p) :=
    scatterIndexed N (0 : Fr p) (idx.zip (ch.take nU))
  let r : List (Fr p) := ch.drop nU
  let chA : Challenges (Fr p) :=
    { user := user0,
      θ := r.getD 0 0, β := r.getD 1 0, γ := r.getD 2 0, trash := r.getD 3 0,
      y := r.getD 4 0, x := r.getD 5 0, x1 := r.getD 6 0, x2 := r.getD 7 0,
      x3 := if F.truncatedChallenges then truncate E.field.numBits (r.getD 8 0)
        else r.getD 8 0,
      x4 := r.getD 9 0 }
  have hA : challengesOfList E F vk ch = chA := rfl
  let f : ℕ → Fr p := fun i => chA.user.getD i 0
  let named : List (Fr p) := [chA.θ, chA.β, chA.γ, chA.trash, chA.y, chA.x,
    chA.x1, chA.x2, chA.x3, chA.x4]
  have hlist : Midfall.Security.challengeList vk chA = idx.map f ++ named := rfl
  have hidx : uLenOf vk.cs = idx.length := rfl
  rw [hA]
  unfold chOfPrefix userArrOf
  rw [Challenges.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the user array
    rw [hlist, hidx]
    change scatterIndexed N (0 : Fr p)
        (idx.zip ((idx.map f ++ named).take idx.length)) = user0
    rw [scatter_zip_take_append]
    have hf : idx.map f = idx.map (fun i => (scatterIndexed N (0 : Fr p)
        (idx.zip (ch.take nU))).getD i 0) := rfl
    rw [hf]
    change scatterIndexed N (0 : Fr p)
        (idx.zip (idx.map (fun i => (scatterIndexed N (0 : Fr p)
          (idx.zip (ch.take nU))).getD i 0))) =
      scatterIndexed N (0 : Fr p) (idx.zip (ch.take nU))
    exact scatterIndexed_rescatter N (0 : Fr p) idx (ch.take nU)
  · -- θ
    rw [hlist, hidx]
    change ((idx.map f ++ named)[idx.length + 0]?).getD 0 = chA.θ
    rw [List.getElem?_append_right (by simp)]
    simp [named]
  · -- β
    rw [hlist, hidx]
    change ((idx.map f ++ named)[idx.length + 1]?).getD 0 = chA.β
    rw [List.getElem?_append_right (by simp)]
    simp [named]
  · -- γ
    rw [hlist, hidx]
    change ((idx.map f ++ named)[idx.length + 2]?).getD 0 = chA.γ
    rw [List.getElem?_append_right (by simp)]
    simp [named]
  · -- trash
    rw [hlist, hidx]
    change ((idx.map f ++ named)[idx.length + 3]?).getD 0 = chA.trash
    rw [List.getElem?_append_right (by simp)]
    simp [named]
  · -- y
    rw [hlist, hidx]
    change ((idx.map f ++ named)[idx.length + 4]?).getD 0 = chA.y
    rw [List.getElem?_append_right (by simp)]
    simp [named]
  · -- x
    rw [hlist, hidx]
    change ((idx.map f ++ named)[idx.length + 5]?).getD 0 = chA.x
    rw [List.getElem?_append_right (by simp)]
    simp [named]
  · -- x1
    rw [hlist, hidx]
    change ((idx.map f ++ named)[idx.length + 6]?).getD 0 = chA.x1
    rw [List.getElem?_append_right (by simp)]
    simp [named]
  · -- x2
    rw [hlist, hidx]
    change ((idx.map f ++ named)[idx.length + 7]?).getD 0 = chA.x2
    rw [List.getElem?_append_right (by simp)]
    simp [named]
  · -- x3
    rw [hlist, hidx]
    change ((idx.map f ++ named)[idx.length + 8]?).getD 0 = chA.x3
    rw [List.getElem?_append_right (by simp)]
    simp [named]
  · -- x4
    rw [hlist, hidx]
    change ((idx.map f ++ named)[idx.length + 9]?).getD 0 = chA.x4
    rw [List.getElem?_append_right (by simp)]
    simp [named]

end Midfall.Security.Assembly
