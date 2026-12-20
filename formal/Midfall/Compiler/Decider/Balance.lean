import Midfall.Compiler.Batch.Combination
import Midfall.Compiler.Opening.Buckets
import Midfall.Compiler.NativeSchedule.Run

/-! Each successful native KZG combination preserves equal numbers of bases and scalars, even when labels or zipped power streams are short. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}

namespace Balance
open Opening (Msm Data Tables nativePush appendAt assemble)
variable {m n : Msm G₁}

def Good (m : Msm G₁) := m.scalars.size = m.bases.size

theorem Good.add (hm : Good m) (hn : Good n) : Good (m.addMsm n) := by
  simp only [Good,Halo2.MSMKZG.addMsm,Array.size_append] at *
  rw [hm,hn]

theorem Good.scale (hm : Good m) (s : Fr r) : Good (m.scale s) := by
  simpa only [Good,Halo2.MSMKZG.scale,Array.size_map] using hm

theorem Good.term (hm : Good m) (s : Fr r) (p : G₁) (l : CommitmentLabel) :
    Good (m.appendTerm s p l) := by
  simp only [Good,Halo2.MSMKZG.appendTerm,Array.size_push] at *
  rw [hm]

theorem Good.assemble (hm : Good m) (ts : List (Fr r × G₁))
    (ls : List CommitmentLabel) : Good (Opening.assemble m ts ls) := by
  unfold Opening.assemble
  induction ts.zip ls generalizing m with
  | nil => exact hm
  | cons t ts ih => exact ih (hm.term _ _ _)

def All (xs : Array (Msm G₁)) : Prop := ∀ x ∈ xs, Good x

theorem inner {xs : Array (Msm G₁)} (h : All xs) (ss : Array (Fr r)) :
    Good (msmInnerProduct xs ss) := by
  have fold (ls : List (Msm G₁ × Fr r)) (hl : ∀ t ∈ ls, Good t.1)
      (m : Msm G₁) (hm : Good m) :
      Good (ls.foldl (fun acc e => acc.addMsm (e.1.scale e.2)) m) := by
    induction ls generalizing m with
    | nil => exact hm
    | cons a ls ih =>
      exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) _
        (hm.add ((hl a List.mem_cons_self).scale _))
  refine fold _ ?_ Halo2.MSMKZG.init rfl
  rintro ⟨n,s⟩ hn
  exact h n (by simpa using (List.of_mem_zip hn).1)

def Safe (st : Tables G₁) : Prop := ∀ xs ∈ st.1, All xs

omit [Group G₁] [PrimeOrderWith G₁ r] [Module (ZMod r) (Additive G₁)] in
theorem Safe.append {st : Tables G₁} (h : Safe st) (i : Nat) (hm : Good m)
    (es : Array (Array (Array (Fr r)))) : Safe (appendAt st.1 i m, es) := by
  have hd : All (st.1.getD i #[]) := by
    rw [Array.getD_eq_getD_getElem?]
    cases he : st.1[i]? with
    | none => intro x hx; simp at hx
    | some xs => exact h _ (Array.mem_of_getElem? he)
  have hp : All ((st.1.getD i #[]).push m) := by
    intro x hx
    rcases Array.mem_push.mp hx with hx|rfl
    · exact hd _ hx
    · exact hm
  suffices ∀ x, All x → ∀ xs ∈ arraySetD st.1 i x, All xs from this _ hp
  intro x hx' xs hx
  unfold arraySetD at hx
  split at hx
  · obtain ⟨j,hj⟩ := Array.mem_iff_getElem?.mp hx
    rw [Array.getElem?_set] at hj
    split at hj
    · cases hj; exact hx'
    · exact h _ (Array.mem_of_getElem? hj)
  · exact h _ hx

theorem pushes {st t : Tables G₁} (h : Safe st) (ds : List (Data G₁))
    (hf : ds.foldlM nativePush st = .ok t) : Safe t := by
  induction ds generalizing st with
  | nil => cases hf; exact h
  | cons d ds ih =>
    rw [List.foldlM_cons] at hf
    obtain ⟨s,hs,he⟩ := AlgebraWidths.except_bind_ok hf
    unfold nativePush at hs
    obtain ⟨ts,_,ht⟩ := AlgebraWidths.except_bind_ok hs
    cases ht
    refine ih ?_ he
    exact Safe.append (G₁ := G₁) h d.setIndex
      (Good.assemble (m := (Halo2.MSMKZG.init : Msm G₁)) rfl ts.toList
         (Opening.termLabels d ts.size).toList) _

theorem combine {st : Tables G₁} (h : Safe st) (ss : Array (Fr r)) (order : List Nat) :
    All (order.filterMap (fun i =>
      (st.1.map (fun xs => msmInnerProduct xs ss))[i]?)).toArray := by
  intro m hm
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp (List.mem_toArray.mp hm)
  obtain ⟨xs,hxs,rfl⟩ := Array.mem_map.mp (Array.mem_of_getElem? hi)
  exact inner (h _ hxs) _

theorem built {feat : Features} {fc : FieldConsts (Fr r)} {x : Fr r}
    {cm : Array (Data G₁)} {ps : Array (Array (Fr r))}
    {a : Array (Msm G₁) × Array (Array (Fr r)) × Array (Array (Fr r))}
    (h : MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) feat fc x cm ps = .ok a) : All a.1 := by
  unfold MultiPrepare.buildQ at h
  dsimp only at h
  obtain ⟨st,hfold,h₁⟩ := AlgebraWidths.except_bind_ok h
  have hb : Safe (G₁ := G₁) (arrayReplicate ps.size #[],arrayReplicate ps.size #[]) := by
    intro xs hx
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_toArray.mp hx)
    intro m hm
    simp at hm
  have atStep {step : Tables G₁ → Data G₁ → Except Fault (Tables G₁)}
      (hf : cm.toList.foldlM step (arrayReplicate ps.size #[],arrayReplicate ps.size #[]) =
        .ok st) (e : ∀ s x, step s x = nativePush s x) : Safe st := by
    rw [show step = nativePush from funext (fun s => funext (e s))] at hf
    exact pushes hb _ hf
  have hs : Safe st := by
    apply atStep hfold
    rintro s ⟨l,c,i,ids,es⟩
    cases c <;> rfl
  split at h₁
  · obtain ⟨q,_,hq⟩ := AlgebraWidths.except_bind_ok h₁
    cases hq
    exact combine hs _ _
  · contradiction

theorem collapsed {xs : List (Msm G₁)} (h : ∀ m ∈ xs, Good m) :
    ∀ m ∈ MultiPrepare.collapseSkip1 xs, Good m := by
  cases xs with
  | nil => simp [MultiPrepare.collapseSkip1]
  | cons a xs =>
    intro m hm
    rw [MultiPrepare.collapseSkip1,List.mem_cons] at hm
    rcases hm with rfl|hm
    · exact h _ List.mem_cons_self
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hm
    rfl

theorem final_com {feat : Features} {fc : FieldConsts (Fr r)} {qs : Array (Msm G₁)}
    {f : G₁} {x : Fr r} (h : All qs)
    (hc : MultiPrepare.finalCom feat fc qs f x = .ok m) : Good m := by
  unfold MultiPrepare.finalCom at hc
  cases hc
  apply inner
  have hq : ∀ m ∈ qs.toList, Good m := by simpa [All] using h
  intro v hv
  rcases List.mem_append.mp (List.mem_toArray.mp hv) with hv|hv
  · split at hv
    · exact collapsed hq _ hv
    · exact hq _ hv
  · obtain rfl := List.mem_singleton.mp hv
    rfl

end Balance

#assert_axioms Balance.built [propext, Classical.choice, Quot.sound] native []
#assert_axioms Balance.final_com [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
