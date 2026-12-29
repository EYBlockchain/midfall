import MidfallSecurity.Core.Key
import MidfallSecurity.Abstract.Run
import MidfallSecurity.Abstract.Accepts
import MidfallSecurity.Abstract.Formulas
import MidfallSecurity.Opening.Guard
import MidfallSecurity.Opening.Code.Base
import MidfallSecurity.Opening.Pairing

/-!
# Assembly.Explained: polynomials for the opening claims (S3, W7.S3)

* What this file is: `explained_of_reps`. Given the algebraic model's coefficients `ρ` for the
  scheduled proof messages (`Reps`), the key's fixed and sigma commitments (`KeyOf.fixed`,
  `KeyOf.sigma`), the identity for the committed instance and the linearisation formula of
  `Abs.AcceptsZS`, every commitment of `Formulas.claimsOf` gets a polynomial of degree `< N`
  whose `commit τ` is that commitment; equal slots (the grouping comparison `kzgCommitBeq`) get
  equal polynomials. The statement is layer E's `ExplainedQueries`, on the query array
  `queriesOfClaims` reconstructed from the claims and the key's `queryShape`.
* What it is for: W7.S2 (`Opening/Abs.lean`) and the assembly (S3 of `docs/security/F-assembly.md`
  §3.3).
* Where it sits: imports `Core/Key`, `Abstract/Run`, `Abstract/Accepts`, `Abstract/Formulas`,
  `Opening/Guard`, `Opening/Code/Base`, `Opening/Pairing`.
* How to read it: proof polynomials are chosen from `Reps.poly` at the message of the point
  (`msgPoly`), fixed columns use `Circuit.fixedPoly` (`KeyOf.fixed`), sigma columns
  `Circuit.sigmaPoly` (`KeyOf.sigma`), the committed instance uses `0`, and the linearisation
  claim uses the linear combination `linPoly` whose commitment is `Abs.linComOf`.
* What it does not do: tie the polynomials to the addressing of each slot beyond their
  commitments and slotwise equality (that is layer E/B's `ExtractEnv` link); prove the claims'
  evaluations are the polynomials' values (that is `opening_sound`).
-/

set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security.Abstract Midfall.Security.Abstract.Formulas Midfall.Security.Opening Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ### Messages and their coefficient polynomials -/

/-- The point carried by a point message (`1` on a scalar message, where only point messages
    are read). -/
def msgPoint : Msg (Fr p) G₁ → G₁
  | .g1 Q => Q
  | .fr _ => 1

/-- `Msg.slot = g1` is exactly being a point message. -/
theorem exists_of_slot_g1 {m : Msg (Fr p) G₁} (h : Msg.slot m = WireSlot.g1) :
    ∃ Q, m = Msg.g1 Q := by
  cases m with
  | g1 Q => exact ⟨Q, rfl⟩
  | fr s => simp [Msg.slot] at h

/-- `points` of a list of point messages is the list of their points. -/
theorem points_eq_map_msgPoint {l : List (Msg (Fr p) G₁)}
    (h : ∀ m ∈ l, ∃ Q, m = Msg.g1 Q) :
    Abstract.points l = l.map msgPoint := by
  induction l with
  | nil => rfl
  | cons m l ih =>
      obtain ⟨Q, rfl⟩ := h m List.mem_cons_self
      have hl : ∀ x ∈ l, ∃ Q, x = Msg.g1 Q := fun x hx => h x (List.mem_cons_of_mem _ hx)
      show Q :: Abstract.points l = Q :: l.map msgPoint
      rw [ih hl]

/-- **A point's polynomial from the coefficients.** The polynomial of a message in `ms` that
    carries the point `Q` (chosen deterministically, `0` if `Q` is not a point message of `ms`). -/
noncomputable def msgPoly {τ : Fr p} {N : ℕ} (ms : List (Msg (Fr p) G₁))
    (ρ : Reps (P := P) τ N ms) (Q : G₁) : (Fr p)[X] :=
  open Classical in
  if h : ∃ j : Fin ms.length, ms.get j = Msg.g1 Q then
    ρ.poly (Classical.choose h).1
  else 0

/-- A dependent `RepOf` at a point message is a `Rep`. -/
theorem RepOf.poly_getD_spec {τ : Fr p} {N : ℕ} {m : Msg (Fr p) G₁}
    (r : RepOf (P := P) τ N m) {Q : G₁} (hm : m = Msg.g1 Q) :
    ((RepOf.poly? (P := P) m r).getD 0).natDegree < N ∧
      Q = commit (P := P) τ ((RepOf.poly? (P := P) m r).getD 0) := by
  cases m with
  | g1 P =>
      have hPQ : P = Q := by injection hm
      subst hPQ
      simp only [RepOf.poly?, Option.getD_some]
      exact ⟨r.deg, r.eq⟩
  | fr s => cases hm

/-- **The coefficient polynomial at a proof message.** -/
theorem Reps.poly_spec {τ : Fr p} {N : ℕ} {ms : List (Msg (Fr p) G₁)}
    (ρ : Reps (P := P) τ N ms) {i : ℕ} {Q : G₁} (hi : i < ms.length)
    (hm : ms.get ⟨i, hi⟩ = Msg.g1 Q) :
    (ρ.poly i).natDegree < N ∧ Q = commit (P := P) τ (ρ.poly i) := by
  unfold Reps.poly
  rw [dif_pos hi]
  exact RepOf.poly_getD_spec (P := P) (ρ ⟨i, hi⟩) hm

/-- **The polynomial of a point message has degree `< N` and commits to the point.** -/
theorem msgPoly_spec {τ : Fr p} {N : ℕ} {ms : List (Msg (Fr p) G₁)}
    (ρ : Reps (P := P) τ N ms) {Q : G₁}
    (h : ∃ j : Fin ms.length, ms.get j = Msg.g1 Q) :
    (msgPoly (P := P) ms ρ Q).natDegree < N ∧
      Q = commit (P := P) τ (msgPoly (P := P) ms ρ Q) := by
  unfold msgPoly
  rw [dif_pos h]
  have hj := Classical.choose_spec h
  exact Reps.poly_spec (P := P) ρ (i := (Classical.choose h).1) (Q := Q)
    (Classical.choose h).2 hj

/-- **Every other point gets degree 0** (`0`). -/
theorem msgPoly_deg {τ : Fr p} {N : ℕ} {ms : List (Msg (Fr p) G₁)}
    (ρ : Reps (P := P) τ N ms) (Q : G₁) (hN : 0 < N) :
    (msgPoly (P := P) ms ρ Q).natDegree < N := by
  by_cases h : ∃ j : Fin ms.length, ms.get j = Msg.g1 Q
  · exact (msgPoly_spec (P := P) ρ h).1
  · unfold msgPoly
    rw [dif_neg h]
    simpa using hN

/-! ### Commitments of list sums and MSMs -/

/-- `commit` of a list sum is the product of the commitments. -/
theorem commit_list_sum {τ : Fr p} (l : List (Fr p)[X]) :
    commit (P := P) τ l.sum = (l.map fun f => commit (P := P) τ f).prod := by
  induction l with
  | nil => simp [commit, gsmul_zero]
  | cons f l ih =>
      rw [List.sum_cons, commit_add, List.map_cons, List.prod_cons, ih]

/-- A sum of polynomials each of degree `< N` has degree `< N`. -/
theorem natDegree_list_sum_lt {N : ℕ} (hN : 0 < N) (l : List (Fr p)[X])
    (hl : ∀ f ∈ l, f.natDegree < N) : l.sum.natDegree < N := by
  induction l with
  | nil =>
      rw [List.sum_nil, natDegree_zero]
      exact hN
  | cons f l ih =>
      rw [List.sum_cons]
      have hf := hl f List.mem_cons_self
      have htail : l.sum.natDegree < N := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
      exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hf htail)

/-- `msm` of two appended lists splits. -/
theorem msm_append (w1 w2 : List (Fr p)) (q1 q2 : List G₁)
    (h : w1.length = q1.length) :
    msm (w1 ++ w2) (q1 ++ q2) = msm w1 q1 * msm w2 q2 := by
  unfold msm
  rw [List.zip_append h, List.map_append, List.prod_append]

/-- A range MSM is the product of scalar multiples indexed by the range. -/
theorem msm_range_list (w : ℕ → Fr p) (qs : List G₁) :
    msm ((List.range qs.length).map w) qs =
      ((List.range qs.length).map fun i => gsmul (w i) (qs.getD i 1)).prod := by
  unfold msm
  refine congrArg List.prod (List.ext_getElem ?_ fun j h1 h2 => ?_)
  · simp [List.length_zip]
  · simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.length_map,
      List.length_range]
    have hj : j < qs.length := by simpa using h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp

/-- The same for an array's `toList`. -/
theorem msm_range_array (w : ℕ → Fr p) (arr : Array G₁) :
    msm ((List.range arr.size).map w) arr.toList =
      ((List.range arr.size).map fun c => gsmul (w c) (arr.getD c 1)).prod := by
  have h := msm_range_list w arr.toList
  simpa [Array.length_toList] using h

/-! ### The linearisation polynomial -/

/-- The limb weight of `Abs.linComOf`: `(1 − x^n)·(x^(n−1))^i`. -/
def linWeightLimb (vk : VerifyingKey (Fr p) G₁) (x : Fr p) (i : ℕ) : Fr p :=
  (1 - x ^ vk.n) * (x ^ (vk.n - 1)) ^ i

/-- The fixed-column weight of `Abs.linComOf`: the `y`-batch of the identity values tagged with
    column `c`. -/
def linWeightFixed (y : Fr p) (ids : Array (Option Nat × Fr p)) (c : ℕ) : Fr p :=
  ((List.range ids.size).map fun j =>
    match ids[j]? with
    | some (some c', e) => if c' = c then y ^ (ids.size - 1 - j) * e else 0
    | _ => 0).sum

/-- `Abs.linComOf` written with the two weight functions. -/
theorem linComOf_eq (vk : VerifyingKey (Fr p) G₁) (x y : Fr p) (limbs : List G₁)
    (ids : Array (Option Nat × Fr p)) :
    Abs.linComOf vk x y limbs ids =
      msm ((List.range limbs.length).map (linWeightLimb vk x)) limbs *
        msm ((List.range vk.fixedCommitments.size).map (linWeightFixed y ids))
          vk.fixedCommitments.toList := by
  rfl

/-- **The linearisation polynomial**: the limb terms plus the fixed-column terms. -/
noncomputable def linPoly (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁) {τ : Fr p} {N : ℕ}
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms) (x y : Fr p) (limbs : List G₁)
    (ids : Array (Option Nat × Fr p)) : (Fr p)[X] :=
  ((List.range limbs.length).map fun i =>
      Polynomial.C (linWeightLimb vk x i) * msgPoly (P := P) ms ρ (limbs.getD i 1)).sum +
    ((List.range vk.fixedCommitments.size).map fun c =>
      Polynomial.C (linWeightFixed y ids c) * C.fixedPoly c).sum

/-! ### Degrees of the circuit's interpolations -/

/-- **Fixed and sigma polynomials have degree `< N`.** -/
theorem natDegree_fixedPoly_lt {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) (c : ℕ) :
    (C.fixedPoly c).natDegree < N := by
  have hω : IsPrimitiveRoot C.ω C.n := by
    simpa [Circuit.n] using hK.domain.primitive
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  unfold Circuit.fixedPoly
  by_cases h0 : Lagrange.interpolate (Finset.range C.n) (fun i => C.ω ^ i)
      (fun i => C.fixed c i) = 0
  · rw [h0, natDegree_zero]
    exact hN
  · have hinj : Set.InjOn (fun i => C.ω ^ i) (Finset.range C.n : Set ℕ) := fun a ha b hb hab =>
      hω.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
    have h := Lagrange.degree_interpolate_lt (fun i => C.fixed c i) hinj
    rw [Finset.card_range] at h
    have hlt : (Lagrange.interpolate (Finset.range C.n) (fun i => C.ω ^ i)
        (fun i => C.fixed c i)).natDegree < C.n := by
      rwa [degree_eq_natDegree h0, Nat.cast_lt] at h
    exact lt_of_lt_of_le hlt hK.fits

theorem natDegree_sigmaPoly_lt {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) (j : ℕ) :
    (C.sigmaPoly j).natDegree < N := by
  have hω : IsPrimitiveRoot C.ω C.n := by
    simpa [Circuit.n] using hK.domain.primitive
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  unfold Circuit.sigmaPoly
  by_cases h0 : Lagrange.interpolate (Finset.range C.n) (fun r => C.ω ^ r)
      (fun r => C.label (C.σ (j, r))) = 0
  · rw [h0, natDegree_zero]
    exact hN
  · have hinj : Set.InjOn (fun r => C.ω ^ r) (Finset.range C.n : Set ℕ) := fun a ha b hb hab =>
      hω.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
    have h := Lagrange.degree_interpolate_lt (fun r => C.label (C.σ (j, r))) hinj
    rw [Finset.card_range] at h
    have hlt : (Lagrange.interpolate (Finset.range C.n) (fun r => C.ω ^ r)
        (fun r => C.label (C.σ (j, r)))).natDegree < C.n := by
      rwa [degree_eq_natDegree h0, Nat.cast_lt] at h
    exact lt_of_lt_of_le hlt hK.fits

/-- **Degree of the linearisation polynomial.** -/
theorem natDegree_linPoly_lt {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms) (x y : Fr p)
    (limbs : List G₁) (ids : Array (Option Nat × Fr p)) :
    (linPoly (P := P) C vk ms ρ x y limbs ids).natDegree < N := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  unfold linPoly
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
  · refine natDegree_list_sum_lt hN _ fun f hf => ?_
    rw [List.mem_map] at hf
    obtain ⟨i, -, rfl⟩ := hf
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (msgPoly_deg (P := P) ρ _ hN)
  · refine natDegree_list_sum_lt hN _ fun f hf => ?_
    rw [List.mem_map] at hf
    obtain ⟨c, -, rfl⟩ := hf
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (natDegree_fixedPoly_lt (P := P) hK c)

/-! ### The commitments of the proof and their polynomials -/

/-- A `List` membership from a successful index. -/
theorem mem_of_getElem?_some {α : Type} {l : List α} {i : ℕ} {a : α}
    (h : l[i]? = some a) : a ∈ l := by
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp h
  rw [← hget]
  exact List.getElem_mem hi

/-- Every slot of `commitReads` is a point slot. -/
theorem commitReads_all_g1 (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    ∀ s ∈ commitReads vk F, s = WireSlot.g1 := by
  have hrep : ∀ n : ℕ, ∀ s ∈ Schedule.points n, s = WireSlot.g1 := by
    intro n s hs
    have hmem : s ∈ List.replicate n WireSlot.g1 := by simpa [Schedule.points] using hs
    exact (List.mem_replicate.mp hmem).2
  have hflat : ∀ {α : Type} {l : List α} {g : α → List WireSlot},
      (∀ a ∈ l, ∀ s ∈ g a, s = WireSlot.g1) →
      ∀ s ∈ l.flatMap g, s = WireSlot.g1 := by
    intro α l g h s hs
    rw [List.mem_flatMap] at hs
    obtain ⟨a, ha, hs⟩ := hs
    exact h a ha s hs
  intro s hs
  unfold commitReads at hs
  simp only [List.mem_append] at hs
  rcases hs with (((((hs | hs) | hs) | hs) | hs) | hs)
  · exact hflat (fun n _ s hs => hrep n s hs) s hs
  · exact hrep _ s hs
  · exact hrep _ s hs
  · apply hflat (g := fun n => Schedule.points n ++ [WireSlot.g1])
    · intro n _ s hs
      rw [List.mem_append] at hs
      rcases hs with hs | hs
      · exact hrep n s hs
      · simpa using hs
    · exact hs
  · exact hrep _ s hs
  · exact hrep _ s hs

/-- The prefix of the scheduled message slots is `commitReads`. -/
theorem map_take_commitReads {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {ms : List (Msg (Fr p) G₁)} (hms : ms.map Msg.slot = schedule vk F) :
    (ms.take (commitReads vk F).length).map Msg.slot = commitReads vk F := by
  rw [List.map_take, hms]
  have htake : ∀ (l₁ l₂ : List WireSlot),
      (l₁ ++ l₂).take l₁.length = l₁ := by
    intro l₁ l₂
    induction l₁ with
    | nil => rfl
    | cons a l ih => simp [List.take, ih]
  unfold schedule
  rw [List.append_assoc]
  exact htake _ _

/-- **The commitments of `Abs.parse` at their proof messages.** -/
theorem parse_coms_getElem {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {ms : List (Msg (Fr p) G₁)} {pr : Abs.Proof (Fr p) G₁} {i : ℕ} {Q : G₁}
    (hpr : pr = Abs.parse vk F ms) (hms : ms.map Msg.slot = schedule vk F)
    (h : pr.coms[i]? = some Q) :
    i < (commitReads vk F).length ∧ ∃ hi : i < ms.length, ms.get ⟨i, hi⟩ = Msg.g1 Q := by
  subst hpr
  set nC := (commitReads vk F).length
  have hcoms : (Abs.parse vk F ms).coms = Abstract.points (ms.take nC) := rfl
  rw [hcoms] at h
  have hslots : (ms.take nC).map Msg.slot = commitReads vk F :=
    map_take_commitReads hms
  have hall : ∀ m ∈ ms.take nC, ∃ R, m = Msg.g1 R := by
    intro m hm
    exact exists_of_slot_g1 (commitReads_all_g1 vk F _ (by
      have hmem := List.mem_map_of_mem (f := Msg.slot) hm
      rwa [hslots] at hmem))
  have hpts : Abstract.points (ms.take nC) = (ms.take nC).map msgPoint :=
    points_eq_map_msgPoint hall
  rw [hpts] at h
  obtain ⟨hiL, hiQ⟩ := List.getElem?_eq_some_iff.mp h
  have hiTake : i < (ms.take nC).length := by simpa using hiL
  have hgetMap : msgPoint ((ms.take nC)[i]'hiTake) = Q := by
    simpa [List.getElem_map, hiTake] using hiQ
  have hlen_le : nC ≤ ms.length := by
    have hlen : ms.length = (schedule vk F).length := by
      simpa using congrArg List.length hms
    rw [hlen]
    show (commitReads vk F).length ≤ (schedule vk F).length
    unfold schedule
    simp [List.length_append]
  have hiN : i < nC := by
    rw [List.length_take, min_eq_left hlen_le] at hiTake
    exact hiTake
  have hiMs : i < ms.length := lt_of_lt_of_le hiN hlen_le
  have htake : (ms.take nC)[i]'hiTake = ms.get ⟨i, hiMs⟩ := by
    simp [List.getElem_take]
  have hmG1 : ∃ R, ms.get ⟨i, hiMs⟩ = Msg.g1 R := by
    rw [← htake]
    exact hall _ (List.getElem_mem hiTake)
  obtain ⟨R, hR⟩ := hmG1
  have hRQ : R = Q := by
    have h2 : msgPoint (ms.get ⟨i, hiMs⟩) = Q := by
      rw [← htake]
      exact hgetMap
    rw [hR] at h2
    simpa [msgPoint] using h2
  subst hRQ
  exact ⟨hiN, hiMs, hR⟩

/-- A point of `pr.coms` is a point message of `ms`. -/
theorem exists_msg_of_mem_coms {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {ms : List (Msg (Fr p) G₁)} {pr : Abs.Proof (Fr p) G₁} {Q : G₁}
    (hpr : pr = Abs.parse vk F ms) (hms : ms.map Msg.slot = schedule vk F)
    (hQ : Q ∈ pr.coms) :
    ∃ j : Fin ms.length, ms.get j = Msg.g1 Q := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hQ
  have hopt : pr.coms[k]? = some Q := by
    rw [List.getElem?_eq_getElem hk, hget]
  obtain ⟨-, hiMs, hmsg⟩ := parse_coms_getElem hpr hms hopt
  exact ⟨⟨k, hiMs⟩, hmsg⟩

/-- The polynomial of a point of `pr.coms` commits to it. -/
theorem msgPoly_commit_of_mem_coms {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {τ : Fr p} {N : ℕ} {ms : List (Msg (Fr p) G₁)} {pr : Abs.Proof (Fr p) G₁} {Q : G₁}
    (ρ : Reps (P := P) τ N ms)
    (hpr : pr = Abs.parse vk F ms) (hms : ms.map Msg.slot = schedule vk F)
    (hQ : Q ∈ pr.coms) :
    commit (P := P) τ (msgPoly (P := P) ms ρ Q) = Q := by
  obtain ⟨j, hj⟩ := exists_msg_of_mem_coms hpr hms hQ
  exact (msgPoly_spec (P := P) ρ ⟨j, hj⟩).2.symm

/-- **The commitment of the linearisation polynomial** from the algebraic model. -/
theorem commit_linPoly {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms)
    (hms : ms.map Msg.slot = schedule vk F) {pr : Abs.Proof (Fr p) G₁}
    (hpr : pr = Abs.parse vk F ms) {limbs : List G₁}
    (hlimbs : ∀ Q ∈ limbs, Q ∈ pr.coms) (x y : Fr p)
    (ids : Array (Option Nat × Fr p)) :
    commit (P := P) τ (linPoly (P := P) C vk ms ρ x y limbs ids) =
      Abs.linComOf vk x y limbs ids := by
  set wL := fun i => linWeightLimb vk x i
  set wF := fun c => linWeightFixed y ids c
  have hsumL : commit (P := P) τ
      (((List.range limbs.length).map fun i =>
        Polynomial.C (wL i) * msgPoly (P := P) ms ρ (limbs.getD i 1)).sum) =
      ((List.range limbs.length).map fun i => gsmul (wL i) (limbs.getD i 1)).prod := by
    rw [commit_list_sum, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    rw [Function.comp_apply, commit_C_mul]
    have hi' : i < limbs.length := List.mem_range.mp hi
    have hget : limbs.getD i 1 = limbs[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      rfl
    have hQ : limbs.getD i 1 ∈ pr.coms := by
      rw [hget]
      exact hlimbs _ (List.getElem_mem hi')
    rw [msgPoly_commit_of_mem_coms (P := P) (ρ := ρ) hpr hms hQ]
  have hsumF : commit (P := P) τ
      (((List.range vk.fixedCommitments.size).map fun c =>
        Polynomial.C (wF c) * C.fixedPoly c).sum) =
      ((List.range vk.fixedCommitments.size).map fun c =>
        gsmul (wF c) (vk.fixedCommitments.getD c 1)).prod := by
    rw [commit_list_sum, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply, commit_C_mul]
    have hc' : c < vk.fixedCommitments.size := List.mem_range.mp hc
    have hcC : c < C.cs.numFixedColumns := lt_of_lt_of_le hc' hfixSize
    have hcf := hK.fixed c hcC
    have hget : vk.fixedCommitments.getD c 1 = commit (P := P) τ (C.fixedPoly c) := by
      rw [Array.getD_eq_getD_getElem?, hcf]
      rfl
    rw [hget]
  unfold linPoly
  rw [commit_add, hsumL, hsumF]
  rw [← msm_range_list wL limbs, ← msm_range_array wF vk.fixedCommitments]
  rw [linComOf_eq (vk := vk) (x := x) (y := y) (limbs := limbs) (ids := ids)]

/-! ### The polynomial of a slot -/

/-- The polynomial assigned to a commitment slot: advice by its message (`Reps.poly`, as
    `extractEnv` reads it), the identity for the committed instance, the key's fixed and sigma
    polynomials, and the point message's polynomial for every other point slot. -/
noncomputable def slotPolyOf (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁) {τ : Fr p}
    {N : ℕ} (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms) (Q : G₁) :
    CommitSlot → (Fr p)[X]
  | .advice _ col =>
      match adviceCommitPos vk.cs col with
      | some j => ρ.poly j
      | none => 0
  | .instance_ _ _ => 0
  | .fixed c => C.fixedPoly c
  | .sigma j => C.sigmaPoly j
  | .permProduct _ _ => msgPoly (P := P) ms ρ Q
  | .lookupM _ _ => msgPoly (P := P) ms ρ Q
  | .lookupHelper _ _ _ => msgPoly (P := P) ms ρ Q
  | .lookupAcc _ _ => msgPoly (P := P) ms ρ Q
  | .trash _ _ => msgPoly (P := P) ms ρ Q
  | .anon _ => 0

/-- **What a slot's polynomial has to satisfy.** -/
theorem slotPolyOf_spec {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms)
    (hms : ms.map Msg.slot = schedule vk F) {pr : Abs.Proof (Fr p) G₁}
    (hpr : pr = Abs.parse vk F ms) (Q : G₁) (slot : CommitSlot)
    (hslot : slotCommitment vk F pr slot = some Q) :
    (slotPolyOf (P := P) C vk ms ρ Q slot).natDegree < N ∧
      Q = commit (P := P) τ (slotPolyOf (P := P) C vk ms ρ Q slot) := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  cases slot with
  | advice proof col =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hslot' : ((adviceCommitPos vk.cs col).bind fun i => pr.coms[i]?) = some Q := by
          simpa [slotCommitment, hp] using hslot
        cases hpos : adviceCommitPos vk.cs col with
        | none => simp [hpos] at hslot'
        | some j =>
            simp only [hpos, Option.bind_some] at hslot'
            obtain ⟨-, hiMs, hmsg⟩ := parse_coms_getElem hpr hms hslot'
            have hspec := Reps.poly_spec (P := P) ρ hiMs hmsg
            simp only [slotPolyOf, hpos]
            exact hspec
  | instance_ proof col =>
      by_cases hc : proof = 0 ∧ col < committedColumns F
      · have hslot' : some (One.one : G₁) = some Q := by
          simpa [slotCommitment, hc] using hslot
        cases hslot'
        simp only [slotPolyOf]
        refine ⟨by simpa using hN, ?_⟩
        simp [commit, gsmul_zero]
        rfl
      · simp [slotCommitment, hc] at hslot
  | fixed c =>
      simp only [slotCommitment] at hslot
      simp only [slotPolyOf]
      refine ⟨natDegree_fixedPoly_lt (P := P) hK c, ?_⟩
      have hc : c < vk.fixedCommitments.size := (Array.getElem?_eq_some_iff.mp hslot).1
      have hcC : c < C.cs.numFixedColumns := lt_of_lt_of_le hc hfixSize
      have hcf := hK.fixed c hcC
      rw [hcf] at hslot
      exact (Option.some.inj hslot).symm
  | sigma j =>
      simp only [slotCommitment] at hslot
      simp only [slotPolyOf]
      refine ⟨natDegree_sigmaPoly_lt (P := P) hK j, ?_⟩
      have hj : j < vk.permutation.commitments.size :=
        (Array.getElem?_eq_some_iff.mp hslot).1
      have hcols : vk.permutation.commitments.size = C.cs.permutation.columns.size := by
        have := hK.shape.trace.counts.2.1
        rw [hK.cs] at this
        exact this
      have hjc : j < C.cs.permutation.columns.size := hcols ▸ hj
      have hsig := hK.sigma j hjc
      rw [hsig] at hslot
      exact (Option.some.inj hslot).symm
  | permProduct proof i =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hslot' : pr.coms[(adviceReadOrder vk.cs).length + vk.cs.lookups.size + i]? =
            some Q := by simpa [slotCommitment, hp] using hslot
        have hmem : Q ∈ pr.coms := mem_of_getElem?_some hslot'
        simp only [slotPolyOf]
        refine ⟨msgPoly_deg (P := P) ρ Q hN, ?_⟩
        exact (msgPoly_commit_of_mem_coms (P := P) ρ hpr hms hmem).symm
  | lookupM proof l =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hslot' : pr.coms[(adviceReadOrder vk.cs).length + l]? = some Q := by
          simpa [slotCommitment, hp] using hslot
        have hmem : Q ∈ pr.coms := mem_of_getElem?_some hslot'
        simp only [slotPolyOf]
        refine ⟨msgPoly_deg (P := P) ρ Q hN, ?_⟩
        exact (msgPoly_commit_of_mem_coms (P := P) ρ hpr hms hmem).symm
  | lookupHelper proof l j =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hslot' : pr.coms[(adviceReadOrder vk.cs).length + vk.cs.lookups.size +
            permSets vk + ((helperCounts vk).take l |>.map (· + 1)).sum + j]? = some Q := by
          simpa [slotCommitment, hp] using hslot
        have hmem : Q ∈ pr.coms := mem_of_getElem?_some hslot'
        simp only [slotPolyOf]
        refine ⟨msgPoly_deg (P := P) ρ Q hN, ?_⟩
        exact (msgPoly_commit_of_mem_coms (P := P) ρ hpr hms hmem).symm
  | lookupAcc proof l =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hslot' : pr.coms[(adviceReadOrder vk.cs).length + vk.cs.lookups.size +
            permSets vk + ((helperCounts vk).take l |>.map (· + 1)).sum +
            (helperCounts vk).getD l 0]? = some Q := by
          simpa [slotCommitment, hp] using hslot
        have hmem : Q ∈ pr.coms := mem_of_getElem?_some hslot'
        simp only [slotPolyOf]
        refine ⟨msgPoly_deg (P := P) ρ Q hN, ?_⟩
        exact (msgPoly_commit_of_mem_coms (P := P) ρ hpr hms hmem).symm
  | trash proof i =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hslot' : pr.coms[(adviceReadOrder vk.cs).length + vk.cs.lookups.size +
            permSets vk + ((helperCounts vk).map (· + 1)).sum + i]? = some Q := by
          simpa [slotCommitment, hp] using hslot
        have hmem : Q ∈ pr.coms := mem_of_getElem?_some hslot'
        simp only [slotPolyOf]
        refine ⟨msgPoly_deg (P := P) ρ Q hN, ?_⟩
        exact (msgPoly_commit_of_mem_coms (P := P) ρ hpr hms hmem).symm
  | anon a =>
      simp only [slotCommitment] at hslot
      cases hslot

/-! ### The linear commitment reference and the reconstructed queries -/

/-- A linear commitment reference whose value is `Abs.linComOf`: the limbs with the limb weights
    followed by the fixed commitments with the tagged-identity weights. -/
noncomputable def linearRef (vk : VerifyingKey (Fr p) G₁) (x y : Fr p) (limbs : List G₁)
    (ids : Array (Option Nat × Fr p)) : CommitmentReference (Fr p) G₁ :=
  .linear
    ((limbs ++ vk.fixedCommitments.toList).toArray)
    ((((List.range limbs.length).map (linWeightLimb vk x)) ++
      ((List.range vk.fixedCommitments.size).map (linWeightFixed y ids))).toArray)
    ((List.replicate (limbs.length + vk.fixedCommitments.size)
      CommitmentLabel.noLabel).toArray)

/-- The value of `linearRef` is `Abs.linComOf`. -/
theorem comValue_linearRef (vk : VerifyingKey (Fr p) G₁) (x y : Fr p) (limbs : List G₁)
    (ids : Array (Option Nat × Fr p)) :
    comValue (linearRef vk x y limbs ids) = Abs.linComOf vk x y limbs ids := by
  dsimp only [linearRef, comValue]
  rw [msmSpecific_eq_prod]
  have hp : ((limbs ++ vk.fixedCommitments.toList).toArray).toList =
      limbs ++ vk.fixedCommitments.toList := by simp
  have hs : ((((List.range limbs.length).map (linWeightLimb vk x)) ++
      ((List.range vk.fixedCommitments.size).map (linWeightFixed y ids))).toArray).toList =
      ((List.range limbs.length).map (linWeightLimb vk x)) ++
        ((List.range vk.fixedCommitments.size).map (linWeightFixed y ids)) := by simp
  rw [hp, hs]
  change msm (((List.range limbs.length).map (linWeightLimb vk x)) ++
      ((List.range vk.fixedCommitments.size).map (linWeightFixed y ids)))
      (limbs ++ vk.fixedCommitments.toList) = _
  rw [msm_append _ _ _ _ (by simp), linComOf_eq]

/-- The polynomial of a commitment reference: a slot's polynomial for a one-piece commitment and
    the linearisation polynomial for a linear commitment. -/
noncomputable def comPoly (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁) {τ : Fr p}
    {N : ℕ} (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms) (x y : Fr p)
    (limbs : List G₁) (ids : Array (Option Nat × Fr p)) :
    CommitmentReference (Fr p) G₁ → (Fr p)[X]
  | .onePiece slot Q => slotPolyOf (P := P) C vk ms ρ Q slot
  | .linear _ _ _ => linPoly (P := P) C vk ms ρ x y limbs ids

/-- One reconstructed query: the claim's point and value, with the commitment reference of its
    slot (a one-piece reference for a slot, the linear reference for the final claim). -/
noncomputable def queryOfClaim (vk : VerifyingKey (Fr p) G₁) (x y : Fr p) (limbs : List G₁)
    (ids : Array (Option Nat × Fr p)) : QueryShape → (Fr p × G₁ × Fr p) →
    VerifierQuery (Fr p) G₁
  | s, c =>
      match s.1 with
      | some slot =>
          { point := c.1, commitmentLabel := CommitmentLabel.noLabel,
            commitment := .onePiece slot c.2.1, eval := c.2.2 }
      | none =>
          { point := c.1, commitmentLabel := CommitmentLabel.custom "linearization_poly",
            commitment := linearRef vk x y limbs ids, eval := c.2.2 }

/-- **The query array reconstructed from the claims and the key's query shapes.** It has one
    query per claim, with the slot of the corresponding shape entry (and the linear reference for
    the last claim). -/
noncomputable def queriesOfClaims (vk : VerifyingKey (Fr p) G₁) (F : Features) (x y : Fr p)
    (limbs : List G₁) (ids : Array (Option Nat × Fr p))
    (claims : List (Fr p × G₁ × Fr p)) : Array (VerifierQuery (Fr p) G₁) :=
  (List.zipWith (queryOfClaim vk x y limbs ids) (queryShape vk F) claims).toArray

/-- The polynomial assignment for the reconstructed queries. -/
noncomputable def polysOf (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁) {τ : Fr p} {N : ℕ}
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms) (x y : Fr p) (limbs : List G₁)
    (ids : Array (Option Nat × Fr p))
    (queries : Array (VerifierQuery (Fr p) G₁)) : Fin queries.size → (Fr p)[X] :=
  fun k => comPoly (P := P) C vk ms ρ x y limbs ids (queries[k].commitment)

/-- **The `claimsOf` relation of the reconstructed queries**: when the linear claims carry
    `Abs.linComOf`, the claims read back from `queriesOfClaims` are the input claims. -/
theorem map_comValue_queriesOfClaims {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {x y : Fr p} {limbs : List G₁} {ids : Array (Option Nat × Fr p)}
    {claims : List (Fr p × G₁ × Fr p)}
    (hlen : (queryShape vk F).length = claims.length)
    (hnone : ∀ (i : ℕ) (s : QueryShape) (c : Fr p × G₁ × Fr p),
        (queryShape vk F)[i]? = some s → claims[i]? = some c →
        s.1 = none → c.2.1 = Abs.linComOf vk x y limbs ids) :
    (queriesOfClaims vk F x y limbs ids claims).toList.map
      (fun q => (q.point, comValue q.commitment, q.eval)) = claims := by
  unfold queriesOfClaims
  simp only [List.toList_toArray]
  apply List.ext_getElem
  · simp [List.length_map, List.length_zipWith, hlen]
  · intro i h1 h2
    have h1' : i < (List.zipWith (queryOfClaim vk x y limbs ids) (queryShape vk F)
        claims).length := by simpa using h1
    rw [List.length_zipWith] at h1'
    have hshape : i < (queryShape vk F).length := lt_of_lt_of_le h1' (min_le_left _ _)
    have hcl : i < claims.length := lt_of_lt_of_le h1' (min_le_right _ _)
    simp only [List.getElem_map, List.getElem_zipWith]
    let s : QueryShape := (queryShape vk F)[i]'hshape
    let c : Fr p × G₁ × Fr p := claims[i]'hcl
    change ((queryOfClaim vk x y limbs ids s c).point,
      comValue (queryOfClaim vk x y limbs ids s c).commitment,
      (queryOfClaim vk x y limbs ids s c).eval) = c
    have hsS : (queryShape vk F)[i]? = some s := by
      rw [List.getElem?_eq_getElem hshape]
    have hcC : claims[i]? = some c := by rw [List.getElem?_eq_getElem hcl]
    rcases c with ⟨p, com, ev⟩
    cases hss : s.1 with
    | none =>
        have hnonec : com = Abs.linComOf vk x y limbs ids :=
          hnone i s (p, com, ev) hsS hcC hss
        simp only [queryOfClaim, hss]
        rw [comValue_linearRef, hnonec]
    | some slot =>
        simp only [queryOfClaim, hss]
        rfl

/-- The index reading of `queriesOfClaims`: each query is the `queryOfClaim` of the matching
    shape entry and claim. -/
theorem queriesOfClaims_getElem? {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {x y : Fr p} {limbs : List G₁} {ids : Array (Option Nat × Fr p)}
    {claims : List (Fr p × G₁ × Fr p)}
    (hlen : (queryShape vk F).length = claims.length)
    (k : Fin (queriesOfClaims vk F x y limbs ids claims).size) :
    ∃ s c, (queryShape vk F)[k.1]? = some s ∧ claims[k.1]? = some c ∧
      (queriesOfClaims vk F x y limbs ids claims)[k] =
        queryOfClaim vk x y limbs ids s c := by
  have hsize : (queriesOfClaims vk F x y limbs ids claims).size =
      (queryShape vk F).length := by
    simp [queriesOfClaims, List.length_zipWith, hlen]
  have hks : k.1 < (queryShape vk F).length := by rw [← hsize]; exact k.2
  have hkc : k.1 < claims.length := hlen ▸ hks
  refine ⟨(queryShape vk F)[k.1]'hks, claims[k.1]'hkc, ?_, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hks]
  · rw [List.getElem?_eq_getElem hkc]
  · have hkzip : k.1 < (List.zipWith (queryOfClaim vk x y limbs ids)
        (queryShape vk F) claims).length := by
      rw [List.length_zipWith, min_eq_left (le_of_eq hlen)]
      exact hks
    have hk' : k.1 < (List.zipWith (queryOfClaim vk x y limbs ids)
        (queryShape vk F) claims).toArray.size := by simpa using hkzip
    have hval : (queriesOfClaims vk F x y limbs ids claims)[k] =
        (List.zipWith (queryOfClaim vk x y limbs ids) (queryShape vk F) claims)[k.1]'hkzip := by
      have h1 : (queriesOfClaims vk F x y limbs ids claims)[k] =
          (List.zipWith (queryOfClaim vk x y limbs ids) (queryShape vk F)
            claims).toArray[k.1]'hk' := rfl
      rw [h1]
      exact List.getElem_toArray hk'
    refine hval.trans ?_
    rw [List.getElem_zipWith]

/-! ### `Formulas.claimsOf` facts -/

/-- The pointwise content of a successful `List.mapM` in `Option`. -/
theorem mapM_option_get? {α β : Type} {f : α → Option β} :
    ∀ (l : List α) {bs : List β}, l.mapM f = some bs →
      l.length = bs.length ∧ ∀ i (hi : i < l.length), f l[i] = bs[i]? := by
  intro l
  induction l with
  | nil =>
      intro bs h
      simp only [List.mapM_nil, Option.some.injEq] at h
      cases h
      exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons a l ih =>
      intro bs h
      rw [List.mapM_cons] at h
      cases ha : f a with
      | none => rw [ha] at h; cases h
      | some b =>
          rw [ha] at h
          cases hl : l.mapM f with
          | none => rw [hl] at h; cases h
          | some bs' =>
              have hbs : bs = b :: bs' := by
                simpa [List.mapM_cons, ha, hl] using h.symm
              subst bs
              obtain ⟨hlen, hget⟩ := ih hl
              refine ⟨by simp [hlen], fun i hi => ?_⟩
              cases i with
              | zero => simpa using ha
              | succ i =>
                  have hi' : i < l.length := Nat.lt_of_succ_lt_succ hi
                  simp only [List.getElem_cons_succ]
                  simpa using hget i hi'

/-- **The claims' slots and commitments** from a successful `Formulas.claimsOf`: same length as
    the key's `queryShape`; a slot query's commitment is `slotCommitment`; a linear query is the
    linearisation claim. -/
theorem claimsOf_facts {vk : VerifyingKey (Fr p) G₁} {F : Features} {x : Fr p}
    {pr : Abs.Proof (Fr p) G₁} {linCom : G₁} {linEval : Fr p}
    {claims : List (Fr p × G₁ × Fr p)}
    (h : Formulas.claimsOf vk F x pr linCom linEval = some claims) :
    (queryShape vk F).length = claims.length ∧
      ∀ (i : ℕ) (s : QueryShape) (c : Fr p × G₁ × Fr p),
        (queryShape vk F)[i]? = some s → claims[i]? = some c →
        match s.1 with
        | none => c = (vk.domain.rotateOmega x s.2, linCom, linEval)
        | some slot => slotCommitment vk F pr slot = some c.2.1 := by
  unfold Formulas.claimsOf at h
  have hm := mapM_option_get? (queryShape vk F) h
  refine ⟨hm.1, fun i s c hs hc => ?_⟩
  obtain ⟨hi, hsi⟩ := List.getElem?_eq_some_iff.mp hs
  have hf := hm.2 i hi
  rw [hsi, hc] at hf
  cases hss : s.1 with
  | none =>
      by_cases hrot : s.2 == Rotation.cur
      · exact (by
          have h' : (some (vk.domain.rotateOmega x s.2, linCom, linEval) : Option (Fr p × G₁ × Fr p)) =
              some c := by simpa [hss, hrot] using hf
          exact (Option.some.inj h').symm)
      · have h' : (none : Option (Fr p × G₁ × Fr p)) = some c := by
          simpa [hss, hrot] using hf
        cases h'
  | some slot =>
      simp only [hss] at hf
      cases hcom : slotCommitment vk F pr slot with
      | none =>
          rw [hcom] at hf
          cases hf
      | some com =>
          rw [hcom] at hf
          -- the first bind reduces; inspect the second
          cases hev : slotEval vk F pr.evals slot s.2 with
          | none =>
              rw [hev] at hf
              cases hf
          | some ev =>
              rw [hev] at hf
              have hcEq : c = (vk.domain.rotateOmega x s.2, com, ev) :=
                (Option.some.inj hf).symm
              rw [hcEq]
              exact hcom

/-- `pr.limbs` is a suffix of `pr.coms`. -/
theorem mem_coms_of_mem_limbs {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {ms : List (Msg (Fr p) G₁)} {pr : Abs.Proof (Fr p) G₁}
    (hpr : pr = Abs.parse vk F ms) {Q : G₁} (h : Q ∈ pr.limbs) : Q ∈ pr.coms := by
  subst hpr
  change Q ∈ ((Abs.parse vk F ms).coms.drop _) at h
  exact (List.drop_sublist _ _).subset h

/-- **The opening claims of `Formulas.claimsOf` are explained by polynomials.** Given the
    coefficients `ρ` of the proof's points, the key's fixed and sigma commitments, the committed
    instance identity and `Abs.AcceptsZS`'s linearisation formula, the reconstructed query array
    `queriesOfClaims` has polynomials of degree `< N` with the claimed commitments, equal on
    equal slots (`ExplainedQueries`), and its claims are `V.queries`.

    The extra hypothesis `hfixSize` is the one fact about the key's fixed commitment array that
    `KeyOf` does not carry (`KeyOf.fixed` bounds the circuit's fixed columns, not the length of
    the key's array); see the report. -/
theorem explained_of_reps {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} {ch : Challenges (Fr p)}
    (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (hms : ms.map Msg.slot = schedule vk F)
    (pr : Abs.Proof (Fr p) G₁) (hpr : pr = Abs.parse vk F ms)
    (V : Abs.Values (Fr p) G₁)
    (hqueries : Formulas.claimsOf vk F ch.x pr V.linCom V.linEval = some V.queries)
    (hlin : V.linCom = Abs.linComOf vk ch.x ch.y pr.limbs V.ids) :
    ExplainedQueries (P := P) τ N
        (queriesOfClaims vk F ch.x ch.y pr.limbs V.ids V.queries)
        (polysOf (P := P) C vk ms ρ ch.x ch.y pr.limbs V.ids
          (queriesOfClaims vk F ch.x ch.y pr.limbs V.ids V.queries)) ∧
      (queriesOfClaims vk F ch.x ch.y pr.limbs V.ids V.queries).toList.map
        (fun q => (q.point, comValue q.commitment, q.eval)) = V.queries := by
  let Qs := queriesOfClaims vk F ch.x ch.y pr.limbs V.ids V.queries
  let polys := polysOf (P := P) C vk ms ρ ch.x ch.y pr.limbs V.ids Qs
  obtain ⟨hlen, hfacts⟩ := claimsOf_facts hqueries
  have hlimbs : ∀ Q ∈ pr.limbs, Q ∈ pr.coms := fun Q hQ =>
    mem_coms_of_mem_limbs hpr hQ
  have hlinPoly := commit_linPoly (P := P) hK hfixSize (ρ := ρ) hms hpr hlimbs ch.x ch.y V.ids
  have hclaimsOf : Qs.toList.map (fun q => (q.point, comValue q.commitment, q.eval)) =
      V.queries := by
    apply map_comValue_queriesOfClaims hlen
    intro i s c hs hc hsn
    have hfact := hfacts i s c hs hc
    rw [hsn] at hfact
    rw [hfact]
    simpa using hlin
  refine ⟨?_, hclaimsOf⟩
  refine { deg := ?_, eq := ?_, slotwise := ?_ }
  · intro k
    obtain ⟨s, c, hs, hc, hq⟩ := queriesOfClaims_getElem? (vk := vk) (F := F) (x := ch.x)
      (y := ch.y) (limbs := pr.limbs) (ids := V.ids) (claims := V.queries) hlen k
    change (comPoly (P := P) C vk ms ρ ch.x ch.y pr.limbs V.ids (Qs[k].commitment)).natDegree < N
    rw [hq]
    cases hss : s.1 with
    | none =>
        simp only [queryOfClaim, hss, comPoly]
        exact natDegree_linPoly_lt (P := P) hK ms ρ ch.x ch.y pr.limbs V.ids
    | some slot =>
        have hfact := hfacts k.1 s c hs hc
        rw [hss] at hfact
        simp only [queryOfClaim, hss, comPoly]
        exact (slotPolyOf_spec (P := P) hK hfixSize ρ hms hpr c.2.1 slot hfact).1
  · intro k
    obtain ⟨s, c, hs, hc, hq⟩ := queriesOfClaims_getElem? (vk := vk) (F := F) (x := ch.x)
      (y := ch.y) (limbs := pr.limbs) (ids := V.ids) (claims := V.queries) hlen k
    change comValue (Qs[k].commitment) =
      commit (P := P) τ (comPoly (P := P) C vk ms ρ ch.x ch.y pr.limbs V.ids
        (Qs[k].commitment))
    rw [hq]
    cases hss : s.1 with
    | none =>
        simp only [queryOfClaim, hss, comPoly]
        rw [comValue_linearRef]
        exact hlinPoly.symm
    | some slot =>
        have hfact := hfacts k.1 s c hs hc
        rw [hss] at hfact
        simp only [queryOfClaim, hss, comPoly]
        exact (slotPolyOf_spec (P := P) hK hfixSize ρ hms hpr c.2.1 slot hfact).2
  · intro k k' hbeq
    obtain ⟨s, c, hs, hc, hq⟩ := queriesOfClaims_getElem? (vk := vk) (F := F) (x := ch.x)
      (y := ch.y) (limbs := pr.limbs) (ids := V.ids) (claims := V.queries) hlen k
    obtain ⟨s', c', hs', hc', hq'⟩ := queriesOfClaims_getElem? (vk := vk) (F := F) (x := ch.x)
      (y := ch.y) (limbs := pr.limbs) (ids := V.ids) (claims := V.queries) hlen k'
    change comPoly (P := P) C vk ms ρ ch.x ch.y pr.limbs V.ids (Qs[k].commitment) =
      comPoly (P := P) C vk ms ρ ch.x ch.y pr.limbs V.ids (Qs[k'].commitment)
    rw [hq] at hbeq ⊢
    rw [hq'] at hbeq ⊢
    cases hss : s.1 with
    | none =>
        cases hss' : s'.1 with
        | none => simp [queryOfClaim, hss, hss', comPoly]
        | some slot' =>
            simp only [queryOfClaim, hss, hss', comPoly, linearRef, kzgCommitBeq,
              Bool.false_eq_true] at hbeq
    | some slot =>
        cases hss' : s'.1 with
        | none =>
            simp only [queryOfClaim, hss, hss', comPoly, linearRef, kzgCommitBeq,
              Bool.false_eq_true] at hbeq
        | some slot' =>
            simp only [queryOfClaim, hss, hss', comPoly] at hbeq ⊢
            simp only [kzgCommitBeq] at hbeq
            have hslots : slot = slot' := by
              simpa using hbeq
            subst hslots
            have hfact := hfacts k.1 s c hs hc
            have hfact' := hfacts k'.1 s' c' hs' hc'
            rw [hss] at hfact
            rw [hss'] at hfact'
            have hQeq : c.2.1 = c'.2.1 := by
              exact Option.some.inj (hfact.symm.trans hfact')
            rw [hQeq]

end Midfall.Security.Assembly
