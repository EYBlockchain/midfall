import Midfall.LoweringV3.QuotientFresh
import Midfall.Compiler.Coverage.Flow.PcsReadDomain

/-! Classify the scalar read in each of the ten emitted PCS query cases. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace PcsProof

open PlanNew (pn)
open Vm.Execution (selectorSlot resultSlot)
open Direct.Structured (Bindings load)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {δ : Fr r} {o : CertOut}
  {z : Site} {e : Weights.Openings (Fr r)} {i p : Nat}


attribute [local instance] Pcs.ecTest Pcs.ecLaw Allocation.columns_lawful
open Pcs (ref go consume)
open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn)
variable {src : PcsQuerySource} {d : Data} {q : Column × Rotation} {j : Nat}


open Pcs (firsts pos keys rows row rot onKey)
open Midfall.LoweringV3 (findIdx?_congr listAt_eq_getElem listReplaceAt_eq_take_append_drop)
open constructIntermediateSets (pass1 pass2 pass3)
open Opening (slotEq)
variable {qs pre : List Generator.Query} {u : Generator.Query} {c c' : EcPoint}
    {rs : List Pcs.Row} {b : Pcs.Row}
noncomputable section



open PcsText (Readable)
open Allocation (ZResult LookupResult)
variable {bs bs' : List (List CommitmentEntry)} {es : List CommitmentEntry}
  {srcSets out : Generator.IntermediateSets} {e₀ : CommitmentEntry}
  {f : Nat → Allocation.Cell} {w : Allocation.Cell} {R : Allocation.Cell → Prop}

open Midfall.LoweringV3 (listGetMut_mem hashMapGet_mem except_bind_ok dataMatchOk)

theorem hash_from {α : Type} [BEq α] {xs : List (α × Allocation.Cell)} {k : α}
    (h : ∀ x ∈ xs, R x.2) (he : hashMapGet xs k = some w) : R w := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (hashMapGet_mem he)
  exact h x hx

theorem CellDomain.query {m : ConstraintSystemMeta} (hd : CellDomain R d)
    (h : queryFromPlan src m d = .ok u) : R u.eval := by
  cases src <;> simp only [queryFromPlan,Bind.bind,Except.bind] at h
  case advice =>
    obtain ⟨_,_,h⟩ := except_bind_ok h
    split at h
    · cases h
      exact hash_from hd.advice ‹_›
    · cases h
  case committedInstance =>
    obtain ⟨_,_,h⟩ := except_bind_ok h
    split at h
    · cases h
      exact hash_from hd.committed ‹_›
    · cases h
  case permutationZ set kind =>
    obtain ⟨z,hz,h⟩ := (dataMatchOk _ _).mp h
    obtain ⟨hc,hn,hl⟩ := hd.sets z (listGetMut_mem hz)
    cases kind with
    | cur =>
      obtain ⟨_,_,h⟩ := (dataMatchOk _ _).mp h
      cases h
      exact hc
    | next =>
      obtain ⟨_,_,h⟩ := (dataMatchOk _ _).mp h
      cases h
      exact hn
    | last =>
      cases he : z.2.2 with
      | none => rw [he] at h; cases h
      | some e =>
        rw [he] at h
        obtain ⟨_,_,h⟩ := (dataMatchOk _ _).mp h
        cases h
        exact hl _ he
  case lookupMultiplicity =>
    obtain ⟨z,hz,h⟩ := except_bind_ok h
    obtain ⟨_,_,h⟩ := except_bind_ok h
    cases h
    exact (hd.lookups z (listGetMut_mem hz)).1
  case lookupHelper =>
    obtain ⟨z,hz,h⟩ := except_bind_ok h
    obtain ⟨_,_,h⟩ := except_bind_ok h
    obtain ⟨_,_,h⟩ := except_bind_ok h
    obtain ⟨w,hw,h⟩ := except_bind_ok h
    cases h
    exact (hd.lookups z (listGetMut_mem hz)).2.1 _ (listGetMut_mem hw)
  case lookupAccumulator =>
    obtain ⟨z,hz,h⟩ := except_bind_ok h
    obtain ⟨hc,hn⟩ := (hd.lookups z (listGetMut_mem hz)).2.2
    split at h
    · obtain ⟨_,_,h⟩ := except_bind_ok h
      cases h
      exact hc
    · obtain ⟨_,_,h⟩ := except_bind_ok h
      cases h
      exact hn
    · cases h
  case trash =>
    obtain ⟨_,_,h⟩ := except_bind_ok h
    obtain ⟨w,hw,h⟩ := except_bind_ok h
    cases h
    exact hd.trash _ (listGetMut_mem hw)
  case fixed =>
    obtain ⟨_,_,h⟩ := except_bind_ok h
    split at h
    · cases h
      exact hash_from hd.fixed ‹_›
    · cases h
  case permutationCommon =>
    split at h
    · split at h
      · cases h; exact hash_from hd.common ‹_›
      · cases h
    · cases h
  case linearization =>
    cases h
    exact hd.result

theorem Frame.reads (h : Frame v n a cs k cfg l) (hd : CellDomain R l.data)
    (hu : u ∈ runRows (schedule v a cs) l) : R u.eval := by
  obtain ⟨src,hs,rfl⟩ := List.mem_map.mp hu
  exact hd.query (h.available.links _ ((Pcs.ZData.perm _).mem_iff.mp hs)).ok

#assert_axioms Frame.reads [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
