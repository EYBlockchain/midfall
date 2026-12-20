import Midfall.Compiler.Solidity
import Midfall.LoweringV2.ProgramLemmas

/-! Cut the program obtained from a complete source file into separate
closed slices. All constant-table side conditions come from validation.
The VK address is arbitrary. The same equation serves both modes. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)

def numerator : Artifact → Body
  | .qvm o => vmNumerator (partialCtxOfVerifier o.out.model)
  | .direct o fs => [.block (Direct.terms o.build fs)]

def remainder (pv : PlanView) : Body :=
  emitPcsFromPlan pv ++ emitFinalPairing pv ++ emitTraceReturn pv

def DisjointNames (cs : Table) (b : Body) : Prop :=
  ∀ x ∈ topBinders b, x ∉ cs.map Prod.fst

theorem disjoint_append {cs : Table} {a b : Body} :
    DisjointNames cs (a ++ b) ↔ DisjointNames cs a ∧ DisjointNames cs b := by
  simp only [DisjointNames, topBinders, List.flatMap_append, List.mem_append]
  constructor
  · intro h
    exact ⟨fun x ha => h x (Or.inl ha), fun x hb => h x (Or.inr hb)⟩
  · rintro ⟨ha,hb⟩ x (h|h)
    · exact ha x h
    · exact hb x h

theorem cut {cs : Table} {a b : Body} (h : DisjointNames cs a) :
    Inline.inlineContractConstants cs (a ++ b) =
    Inline.inlineContractConstants cs a ++ Inline.inlineContractConstants cs b :=
  inline_append cs a b h

theorem safe {v : Verifier} {o : CertOut} {t : Body} (h : Source.Linked o t v)
    (addr : U256) :
    DisjointNames (constTableOf o.out.model) (v.first ++ bindVk addr ++ v.second) := by
  have sw := h.pinned.2.2.2.2.2.2.2.1
  simp only [Source.wellScoped, Bool.and_eq_true] at sw
  have hs := sw.1.1.1.1
  simp only [Source.cutSafe, List.all_eq_true, Bool.not_eq_true'] at hs
  rw [← h.table]
  have binders : topBinders (bindVk addr) = topBinders (bindVk 0) := rfl
  unfold DisjointNames
  rw [show topBinders (v.first ++ bindVk addr ++ v.second) =
      topBinders (v.first ++ bindVk 0 ++ v.second) by
    simp only [topBinders, List.flatMap_append]
    exact congrArg (fun names =>
      v.first.flatMap Inline.boundOf ++ names ++ v.second.flatMap Inline.boundOf) binders]
  exact fun x hx hm => Bool.false_ne_true ((hs x hx).symm.trans (List.contains_iff_mem.mpr hm))

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier}

def viewOf (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) := (renderOf gi a.output).pv

theorem target_eq (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) :
    target gi a =
      Direct.before (viewOf gi a) ++ numerator a ++
        emitQuotientLin (viewOf gi a) ++ remainder (viewOf gi a) := by
  cases a with
  | direct o fs =>
    simp only [target, Direct.main, Direct.after, viewOf, Artifact.output, numerator,
      remainder, List.append_assoc]
  | qvm o =>
    simp only [target, Direct.after, viewOf, Artifact.output,
      numerator, remainder, List.append_assoc]

def pre (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) (addr : U256) :=
  abiGuardBlock a.output.out.model ++ bindVk addr ++ Direct.before (viewOf gi a)

def closed (a : Artifact) (b : Body) :=
  Inline.inlineContractConstants (constTableOf a.output.out.model) b

theorem slices (h : Source.Linked art.output (target gi art) v) (addr : U256) :
    v.body addr = closed art (pre gi art addr) ++ closed art (numerator art) ++
      closed art (emitQuotientLin (viewOf gi art)) ++ closed art (remainder (viewOf gi art)) := by
  have eq : v.first ++ bindVk addr ++ v.second =
      pre gi art addr ++ numerator art ++ emitQuotientLin (viewOf gi art) ++
      remainder (viewOf gi art) := by
    simp only [h.guard, h.main, target_eq, pre, List.append_assoc]
  have hn := safe h addr
  rw [eq] at hn
  have hp := (disjoint_append.mp hn).1
  have hq := (disjoint_append.mp hp).1
  have hr := (disjoint_append.mp hq).1
  unfold Source.Verifier.body closed
  rw [eq, h.table, cut hp, cut hq, cut hr]

#assert_axioms target_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms slices [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
