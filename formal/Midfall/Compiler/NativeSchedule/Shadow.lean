import Midfall.LoweringV3.KzgQueryMap
import Midfall.Halo2.Exec.Kzg.MultiOpen

/-!
A decidable projection of the native KZG grouping pass. Entries retain the
allocation identity of one-piece commitments and the actual field point.
The sole linear query occurs last. Thus comparisons never inspect its value.
The projection keeps the duplicate check, including when x = 0.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.NativeSchedule

open Midfall Midfall.Halo2 Midfall.LoweringV3

abbrev Key := Option CommitSlot
abbrev Entry (F : Type) := Key × F
abbrev Grouping := Key × Array Nat

variable {F C : Type}

def key : CommitmentReference F C → Key
  | .onePiece slot _ => some slot
  | .linear _ _ _ => none

def entry (q : VerifierQuery F C) : Entry F :=
  (key q.commitment, q.point)

def group (cd : CD F C) : Grouping :=
  (key cd.commitment, cd.pointIndices)

/-- Each query other than the last has a one-piece commitment. -/
def Ordered (l : List (Entry F)) : Prop :=
  l.Pairwise (fun a _ => a.1.isSome = true)

def locate [BEq F] (pts : List F) (p : F) : Nat × List F :=
  match pts.findIdx? (fun x => x == p) with
  | some i => (i, pts)
  | none => (pts.length, pts ++ [p])

/-- Only successful passes matter for the width of an accepted proof. -/
def scan [BEq F] : List (Entry F) → List F → List Grouping → Option (List Grouping)
  | [], _, gs => some gs
  | q :: qs, pts, gs =>
    let pos := locate pts q.2
    match gs.findIdx? (fun g => g.1 == q.1) with
    | none => scan qs pos.2 (gs ++ [(q.1, #[pos.1])])
    | some i =>
      match listAt gs i with
      | none => none
      | some g =>
        if g.2.toList.contains pos.1 then none
        else scan qs pos.2 (listReplaceAt gs i (g.1, g.2.push pos.1))

def count [BEq F] (qs : List (Entry F)) : Option Nat :=
  (scan qs [] []).map fun gs =>
    (gs.foldl (fun acc g => addKeyFind acc (natSort g.2.toList)) []).length

section Simulation

variable [BEq F]

/-- Only the one-piece arm of equality can be consulted since the single
linear query occurs at the end. -/
def SlotComparison (eqC : CommitmentReference F C → CommitmentReference F C → Bool) : Prop :=
  ∀ a b, (key a).isSome = true → eqC a b = (key a == key b)

theorem scan_of_pass1
    {eqC : CommitmentReference F C → CommitmentReference F C → Bool}
    (hc : SlotComparison eqC)
    {qs : List (VerifierQuery F C)} {pts points : List F} {cms final : List (CD F C)}
    (hq : Ordered (qs.map entry))
    (hstored : ∀ cd ∈ cms, ∀ _ : qs ≠ [], (key cd.commitment).isSome = true)
    (h : constructIntermediateSets.pass1 eqC qs pts cms = .ok (points, final)) :
    scan (qs.map entry) pts (cms.map group) = some (final.map group) := by
  induction qs generalizing pts cms with
  | nil =>
    rw [constructIntermediateSets.pass1.eq_1] at h
    cases h
    rfl
  | cons q qs ih =>
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp hq
    have hhere : ∀ cd ∈ cms, (key cd.commitment).isSome = true :=
      fun cd hm => hstored cd hm (by simp)
    have hcmp :
        (cms.map group).findIdx? (fun g => g.1 == (entry q).1) =
          cms.findIdx? (fun cd => eqC cd.commitment q.commitment) := by
      rw [List.findIdx?_map]
      exact findIdx?_congr _ _ _ (fun cd hm => (hc _ _ (hhere cd hm)).symm)
    rw [List.map_cons, scan.eq_2, hcmp]
    rw [constructIntermediateSets.pass1.eq_2] at h
    have hstep :
        (match cms.findIdx? (fun cd => eqC cd.commitment q.commitment) with
        | some pos =>
          match listAt cms pos with
          | none => Except.error (Fault.panic "proofs/src/poly/kzg/utils.rs:55")
          | some cd =>
            if cd.pointIndices.toList.contains (locate pts (entry q).2).1 then
              Except.error (Fault.error Error.opening)
            else
              constructIntermediateSets.pass1 eqC qs (locate pts (entry q).2).2
                (listReplaceAt cms pos
                  { cd with pointIndices := cd.pointIndices.push (locate pts (entry q).2).1 })
        | none =>
          let tmp := CommitmentData.new q.commitment q.commitmentLabel
          constructIntermediateSets.pass1 eqC qs (locate pts (entry q).2).2
            (cms ++ [{ tmp with pointIndices := #[(locate pts (entry q).2).1] }])) =
          .ok (points, final) := by
      cases hp : pts.findIdx? (fun p => p == q.point) <;>
        simp only [hp, locate, entry] at h ⊢ <;> exact h
    clear h
    cases hcm : cms.findIdx? (fun cd => eqC cd.commitment q.commitment) with
    | none =>
      rw [hcm] at hstep
      dsimp only at hstep ⊢
      have hnew : qs ≠ [] → (key q.commitment).isSome = true := by
        intro hne
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil qs hne
        exact hfirst (entry x) (List.mem_map_of_mem hx)
      have hh := ih hrest (by
        intro cd hd hn
        obtain hd | hd := List.mem_append.mp hd
        · exact hhere cd hd
        · rw [List.mem_singleton] at hd
          subst cd
          exact hnew hn) hstep
      rw [List.map_append, List.map_singleton] at hh
      exact hh
    | some k =>
      rw [hcm] at hstep
      dsimp only at hstep ⊢
      have hk := (List.findIdx?_eq_some_iff_getElem.mp hcm).1
      rw [listAt_eq_getElem cms k hk] at hstep
      rw [listAt_eq_getElem (cms.map group) k (by simpa using hk), List.getElem_map]
      dsimp only [group] at hstep ⊢
      split at hstep
      · contradiction
      rename_i hdup
      rw [ite_eq_right hdup]
      have hh := ih hrest (by
        intro cd hd _
        exact forall_mem_listReplaceAt (fun c : CD F C => (key c.commitment).isSome = true)
          cms k { cms[k] with pointIndices := cms[k].pointIndices.push (locate pts (entry q).2).1 }
          hhere (hhere cms[k] (List.getElem_mem hk)) cd hd) hstep
      rw [listReplaceAt_map] at hh
      exact hh

theorem count_of_construct [Field F]
    {eqC : CommitmentReference F C → CommitmentReference F C → Bool}
    (hc : SlotComparison eqC)
    {qs : Array (VerifierQuery F C)} {cm : Array (CD F C)} {ps : Array (Array F)}
    (hq : Ordered (qs.toList.map entry))
    (h : constructIntermediateSets eqC qs = .ok (cm, ps)) :
    count (qs.toList.map entry) = some ps.size := by
  obtain ⟨points, c, sets, h1, h2, hs⟩ := constructIntermediateSets_parts _ _ _ _ h
  unfold count
  have hscan := scan_of_pass1 hc hq (by simp) h1
  rw [List.map_nil] at hscan
  rw [hscan, Option.map_some, hs, ← h2, pass2_snd_fold,
      List.foldl_map]
  rfl

end Simulation

section Scaling

def mapPoint (f : F → F) (q : Entry F) : Entry F := (q.1, f q.2)

theorem locate_map [BEq F] [LawfulBEq F] {f : F → F} (hf : Function.Injective f)
    (pts : List F) (p : F) :
    locate (pts.map f) (f p) = ((locate pts p).1, (locate pts p).2.map f) := by
  have hfind : (pts.map f).findIdx? (fun x => x == f p) =
      pts.findIdx? (fun x => x == p) := by
    rw [List.findIdx?_map]
    apply findIdx?_congr
    intro q _
    exact Bool.eq_iff_iff.mpr (by simp [hf.eq_iff])
  unfold locate
  rw [hfind]
  cases pts.findIdx? (fun x => x == p) <;> simp

theorem scan_map [BEq F] [LawfulBEq F] {f : F → F} (hf : Function.Injective f)
    (qs : List (Entry F)) (pts : List F) (gs : List Grouping) :
    scan (qs.map (mapPoint f)) (pts.map f) gs = scan qs pts gs := by
  induction qs generalizing pts gs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, scan.eq_2, scan.eq_2]
    simp only [mapPoint, locate_map hf] at ih ⊢
    split <;> simp only [ih]

theorem count_map [BEq F] [LawfulBEq F] {f : F → F} (hf : Function.Injective f)
    (qs : List (Entry F)) : count (qs.map (mapPoint f)) = count qs := by
  have hs := scan_map hf qs [] []
  rw [List.map_nil] at hs
  unfold count
  rw [hs]

def scale [Mul F] (x : F) := mapPoint (fun y => x * y)

theorem count_scale [Field F] [BEq F] [LawfulBEq F] {x : F} (hx : x ≠ 0)
    (qs : List (Entry F)) : count (qs.map (scale x)) = count qs :=
  count_map (fun _ _ h => mul_left_cancel₀ hx h) qs

/-- Both checks are independent of the proof and can run at compile time.
The zero test is a *computation* on the concrete allocation schedule. -/
def width? [Field F] [BEq F] (qs : List (Entry F)) : Option Nat :=
  match count (qs.map (scale 0)) with
  | some _ => none
  | none => count qs

theorem width?_sound [Field F] [BEq F] [LawfulBEq F] {qs : List (Entry F)}
    {x : F} {n m : Nat} (hw : width? qs = some n)
    (hs : count (qs.map (scale x)) = some m) : x ≠ 0 ∧ m = n := by
  unfold width? at hw
  split at hw
  · contradiction
  rename_i hz
  have hx : x ≠ 0 := by
    intro hx
    subst x
    rw [hz] at hs
    contradiction
  rw [count_scale hx, hw] at hs
  exact ⟨hx, (Option.some.inj hs).symm⟩

end Scaling

section Kzg

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

theorem slots_kzg : SlotComparison (kzgCommitBeq (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)) := by
  intro a b ha
  cases a <;> cases b <;> first | rfl | contradiction

end Kzg

end Midfall.CheckedGenerator.NativeSchedule
