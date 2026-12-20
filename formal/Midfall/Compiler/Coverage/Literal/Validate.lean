import Midfall.Compiler.Coverage.Record.Complete
import Midfall.Compiler.Coverage.Vm.Invariant
import Midfall.Compiler.Coverage.VkImage

/-! Every Direct table word is the key payload word at the checked offset. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace Literal

open Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientEvaluator
open Direct (Build Families Gates)
open Qvm.Emit.Check

variable {b j u k : Nat} {cs : Array Nat} {δ : FrR}
  {l : Direct.Layout} {w : Vm.Plan} {gs : Gates} {families : Families}
  {a : ConstraintSystemMeta} {parts : QuotientIdentityParts}
  {v : Vk.Inputs} {recd : FoldRecord} {d : Build}
  {proof : ProofCalldataLayout} {pcs : PcsMemoryRequirements} {m : VerifierMemoryLayout}
  {cfg : VerifierMemoryLayoutConfig} {out : CertOut}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192



theorem reserved (v : Vk.Inputs) (ts : List VkTableWord) :
    ((List.range (ts.map (·.value)).length).zip (ts.map (·.value))).find? (fun (j,word) =>
      (listNth (Vk.direct v ts).constants (31+j)).map (fun (_, w) => w) != some word) = none := by
  apply List.find?_eq_none.mpr
  rintro ⟨j,word⟩ hmem
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨hr,hw⟩ := List.getElem?_zip_eq_some.mp hk
  obtain ⟨hi,hj⟩ := List.getElem?_eq_some_iff.mp hr
  rw [List.getElem_range] at hj
  change k = j at hj
  subst j
  change ((listNth (Vk.direct v ts).constants (31+k)).map Prod.snd != some word) ≠ true
  have hoff : (Vk.header v).length ≤ 31 + k := by rw [Vk.header_length]; omega
  simp only [Qvm.Trace.nth,Vk.direct,List.getElem?_append_right hoff,Vk.header_length,
    Nat.add_sub_cancel_left,List.getElem?_map,Option.map_map,Function.comp_def]
  rw [List.getElem?_map] at hw
  rw [hw]
  simp

theorem validate (hs : Qvm.Emit.Check.Shared w) (hd : w.direct = some d.erase)
    (hq : w.quotient = none) (hl : w.lowering = .direct)
    (hv : w.vk = Vk.direct v (Direct.table d.gs)) :
    w.validateGeneratorInvariants = .ok (.ok ()) := by
  have hp : w.vk.quotientProgramWords = 0 := by rw [hv]; rfl
  have hc : w.vk.quotientConstWords = d.erase.table.length := by
    rw [hv]; simp [Vk.direct,Direct.Build.erase]
  have hfind : ((List.range d.erase.table.length).zip d.erase.table).find?
      (fun (j,word) => (listNth w.vk.constants
        (w.vk.quotientConstOffsetWords.getD usizeMax + j)).map (fun (_, w) => w) != some word)
      = none := by
    rw [hv]
    exact reserved v (Direct.table d.gs)
  simp only [LoweringPlan.validateGeneratorInvariants,hs.metadata,hs.memory,hs.coverage,
    hs.pcs,pcs_test,hd,invThen,Except.mapError,ite_true,hq,hl,hp,hc,bne_self_eq_false,
    Option.isSome_none,Bool.or_self,Bool.false_eq_true,ite_false,hfind]
  rfl

end Literal

#assert_axioms Literal.reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Literal.validate [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
