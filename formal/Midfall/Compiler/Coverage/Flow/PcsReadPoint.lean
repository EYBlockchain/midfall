import Midfall.Compiler.Coverage.Flow.PcsReadWords

/-! Commitment bases are either named reserved addresses or bounded concrete points in two disjoint ranges. -/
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

def pointRanges (s : Streams) (l : Vm.Plan) (a : Nat) :=
  ecRange (Opening.fixedBase l) (s.fixed+s.columns.length) ++ ecRange a (freePoints s)

theorem Frame.pointSites (h : Frame v n a cs k cfg l) :
    (g1Identity :: symbolic "QUOTIENT_MPTR" ::
      pointRanges (schedule v a cs) l (atPlan v n a cs k l).a).Perm (commitments l.data) := by
  rw [h.allocated,pointRanges,fixed_base h.origin]
  exact ec_sorted h.addrs _ h.fixed

theorem Frame.fixedSites (h : Frame v n a cs k cfg l) :
    l.data.fixedComms = ecRange (Opening.fixedBase l) (schedule v a cs).fixed := by
  rw [h.allocated,Flow.fixed_points h.addrs,fixed_base h.origin]
  rfl

theorem Frame.keyEnd (h : Frame v n a cs k cfg l) :
    let z := atPlan v n a cs k l
    4096 ≤ Opening.fixedBase l ∧ Opening.fixedBase l +
      128*(z.s.fixed + z.s.columns.length) ≤ z.t := by
  intro z
  have h1 := header_start z
  have h2 : z.v + l.vk.len ≤ z.t := z.v_le
  have he : Opening.fixedBase l = z.v + l.vk.constants.length*32 := fixed_base h.origin
  have hf : l.vk.fixedComms.length = z.s.fixed := h.fixed
  have hp : l.vk.permutationComms.length = z.s.columns.length := h.permutation
  rw [Halo2VerifyingKey.len,hf,hp] at h2
  omega

theorem free_edge (z : Site) : z.a + 128*freePoints z.s ≤ z.edge := by
  unfold Site.edge freePoints
  rw [z.s.length_commitments]
  omega

theorem pointNumber {a n : Nat} (h : c ∈ ecRange a n) :
    ∃ j < n, c = concrete (a+128*j) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact ⟨j,List.mem_range.mp hj,rfl⟩

theorem Frame.range_limit (h : Frame v n a cs k cfg l)
    (hc : c ∈ pointRanges (schedule v a cs) l (atPlan v n a cs k l).a) :
    ∃ p, 4096 ≤ p ∧ p+128 ≤ (atPlan v n a cs k l).edge ∧ c = concrete p := by
  let z := atPlan v n a cs k l
  obtain ⟨hk,he⟩ := h.keyEnd
  have hw := z.evals_le
  have hf := free_edge z
  change c ∈ pointRanges z.s l z.a at hc
  subst z
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨j,hj,hc⟩ := pointNumber hc
    exact ⟨_,by omega,by omega,hc⟩
  · obtain ⟨j,hj,hc⟩ := pointNumber hc
    exact ⟨_,by omega,by omega,hc⟩

theorem Frame.commitmentReadable (h : Frame v n a cs k cfg l)
    (hc : c ∈ commitments l.data) : Readable c.base.value := by
  have hu := h.pointSites.mem_iff.mpr hc
  rcases List.mem_cons.mp hu with rfl|hu
  · exact .named (x := "G1_IDENTITY_MPTR") (by decide +kernel) (by decide +kernel)
  rcases List.mem_cons.mp hu with rfl|hu
  · exact .named (x := "QUOTIENT_MPTR") (by decide +kernel) (by decide +kernel)
  obtain ⟨p,_,hp,rfl⟩ := h.range_limit hu
  have he := h.edgeBound
  exact .number (n := p) (by omega)

theorem Specs.entry_mem (h : Specs v n a cs k cfg l) (hp : Pcs.Planned l.meta_ l.data out bs)
    (he : e₀ ∈ out.commitments) : e₀.comm ∈ commitments l.data := by
  have hu := h.stream.addresses _ (h.originates hp _ he).1
  rw [← Pcs.all_tags]
  exact List.mem_map_of_mem (Pcs.recorded hu)

theorem grouped_mem {n : Nat} (hg : Pcs.Groups out bs) (hi : Pcs.Indexed n out)
    (he : es ∈ bs) (hc : e₀ ∈ es) : e₀ ∈ out.commitments := by
  obtain ⟨i,hi',rfl⟩ := List.mem_iff_getElem.mp he
  have hu : i < out.pointSets.length := hg.size ▸ hi'
  exact (hg.width hi (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hu) hc).2.2

theorem Specs.readablePoints (h : Specs v n a cs k cfg l) (hp : Pcs.Planned l.meta_ l.data out bs) :
    ∀ es ∈ bs, PcsText.Bases es :=
  fun _ he _ hc => h.commitmentReadable (h.entry_mem hp (grouped_mem hp.groups hp.indexed he hc))

#assert_axioms Specs.readablePoints [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
