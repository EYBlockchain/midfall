import Midfall.Compiler.Coverage.Flow.AccessFinish
import Midfall.Compiler.Coverage.SyntaxStageChoices

/-! Compose quotient and opening analysis through both final pairing cases. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

noncomputable section

open YulSemantics (hoist)
open Syntax.Access Permissions
open Syntax.Envelope

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars} {heap : Heap}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}
    {v : Decider.Variant} {fuel : Nat} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open Vm.Execution (vkBase)
open Decider (routineCheck functions preload carryCode parsing afterRows afterKey)


theorem scalarKey (ha : Keys.Active xs) : "r" ∈ keys xs := by
  have hh := ha.1
  clear ha
  induction xs with
  | nil => cases hh
  | cons p xs ih =>
    rcases p with ⟨x,v⟩
    rw [get_cons] at hh
    change "r" ∈ x :: keys xs
    split at hh
    · exact List.mem_cons.mpr (.inl (Eq.symm ‹x = "r"›))
    · exact List.mem_cons_of_mem _ (ih hh)

theorem Assembly.variantAccess (h : Assembly q t gi b cs cfg B)
    (hn : AllowedNumerator B v whole) (hh : ongoing B xs heap) (hp : wantsPin v xs) :
    Runs (image B) boundary (funs whole) xs heap (v.code gi B) (Same xs) 1600002 := by
  rw [variantParts]
  apply Runs.append h.guardsAccess (m := 1600000) _ (by decide)
    (by change 1 + 1600000 ≤ 1600002; decide)
  rintro ys k ⟨hy,hk⟩
  subst ys k
  apply Runs.append (hn hh hp) (m := 132) _ le_rfl (by have := selectedLength B v; omega)
  intro ys k hy
  have hkeys : keys ys = keys xs := hy
  have hr : "r" ∈ keys ys := hkeys.symm ▸ scalarKey hh.1
  apply Runs.weaken (h.linearAccessSmall hr k) _ le_rfl
  exact fun zs _ hz => Eq.trans hz hkeys

def pcsDepth (gi : DeciderRequest.Model) (B : Bundle) :=
  4096 + Syntax.Budget.count 64 ((renderOf gi B.base.output).slice .pcs)

theorem Assembly.endAccess (h : Assembly q t gi b cs cfg B)
    (hr : Ready key B whole) (hp : PcsReceipt gi B out bs)
    (hs : "success" ∈ keys xs) (hm : "r" ∈ keys xs) :
    Runs key boundary (funs whole) xs heap (Decider.suffix (renderOf gi B.base.output))
      Stops (pcsDepth gi B) := by
  refine Runs.append (hp.permitted hr.external hs hm heap) (m := 84) ?_ le_rfl ?_
  · intro ys k hy
    have hh : keys ys = keys xs := hy
    exact h.finishStops hr.fails hr.finish (by rw [hh]; exact hs) (by rw [hh]; exact hm) k
  · have := Syntax.Budget.length 64 ((renderOf gi B.base.output).slice .pcs)
    unfold pcsDepth
    omega

theorem Assembly.postAccess (h : Assembly q t gi b cs cfg B)
    (hr : Ready (image B) B whole) (hp : PcsReceipt gi B out bs)
    (hn : AllowedNumerator B v whole) (hh : ongoing B xs heap) (hq : wantsPin v xs) :
    Runs (image B) boundary (funs whole) xs heap
      (v.code gi B ++ Decider.suffix (renderOf gi B.base.output))
      Stops (1600002+pcsDepth gi B) := by
  apply Runs.append (h.variantAccess hn hh hq) (m := pcsDepth gi B)
    _ (by omega) (by have := variantLength gi B v; omega)
  intro ys k hy
  have hs : keys ys = keys xs := hy
  exact h.endAccess hr hp (by rw [hs]; exact hh.1.2) (by rw [hs]; exact scalarKey hh.1)

#assert_axioms scalarKey [propext] native []
#assert_axioms Assembly.variantAccess [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.endAccess [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.postAccess [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
