import Midfall.Compiler.Coverage.External.Bytes
import Midfall.Compiler.Coverage.External.Region
import Midfall.Compiler.Coverage.Abstraction.Program

/-! The generated evaluator runs for all non-program inputs after checking the instruction window. -/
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

namespace External

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Midfall.Generator.QuotientFold
open Decider (Variant)
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient} {v : Variant}

open Vm.Execution (vkBase windows window inputFields allowance resultSlot)
open Evaluator (stream spanWords offset Window)
variable {D : Direct.Structured.Bindings}

theorem inputs (bo : Bounds z o.out.plan ext) (ho : Origin z o.out.plan cfg)
    (hu : z.edge < 2^210)
    (hd : D.addresses.Perm (Flow.Bind.pointers z.t z.s.evals.length))
    (hw : offset o.out.plan + 32*spanWords a ≤ o.out.plan.vk.len) :
    Abstraction.Inputs o.out.plan.memory.quotientReturnMptr (stream o.out.plan a)
      (shadow o D a) := by
  obtain ⟨hlo,hkey,hup⟩ := region bo ho hu
  constructor
  · rintro ⟨p,x⟩ hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨h1,h2⟩ := fields bo ho hd h
      simp only [Window.Inside,Window.stop,Window.length,stream]
      omega
    · obtain ⟨⟨i,w⟩,hf,he⟩ := List.mem_map.mp h
      obtain ⟨hm,hn⟩ := List.mem_filter.mp hf
      have hp : i = p := congrArg Prod.fst he
      subst p
      obtain ⟨j,hj,_,he'⟩ := view hm
      exact ⟨by dsimp only; omega,by dsimp only; omega,of_decide_eq_true hn⟩
  · rintro ⟨p,w⟩ hx
    obtain ⟨hm,hn⟩ := List.mem_filter.mp hx
    obtain ⟨h1,h2,h3⟩ := fixed_read hm (of_decide_eq_true hn)
    exact ⟨hlo.trans h1,h2.trans (hkey.trans hup),h3⟩

theorem writes {ws : Vm.Execution.Cells} (bo : Bounds z l ext) (ho : Origin z l cfg)
    (hu : z.edge < 2^210) (hs : Vm.Execution.Safe l D ws)
    (hw : offset l + 32*spanWords a ≤ l.vk.len) :
    Abstraction.Writes l.memory.quotientReturnMptr (stream l a) ws := by
  obtain ⟨hlo,_,_⟩ := region bo ho hu
  obtain ⟨h1,h2,h3,h4,h5,h6,_,_,h7⟩ := hs
  intro e he
  have := h7 e he
  simp only [Window.Store,Window.stop,Window.length,stream]
  omega

theorem progress (bo : Bounds z o.out.plan ext) (ho : Origin z o.out.plan cfg)
    (hu : z.edge < 2^210)
    (hd : D.addresses.Perm (Flow.Bind.pointers z.t z.s.evals.length))
    (hw : offset o.out.plan + 32*spanWords a ≤ o.out.plan.vk.len)
    (hr : Replayable o D a) :
    let p := Evaluator.ports o.out.plan ext
    let u := stream o.out.plan a
    let b := Evaluator.core o a
    Evaluator.Replay.check p.output (8 * allowance 1024 (Evaluator.compactModel o a) a + 32)
      u (Evaluator.fallback p u b) b = true := by
  obtain ⟨ws,he,hs⟩ := hr
  exact Abstraction.replay (ports := Evaluator.ports o.out.plan ext) (inputs bo ho hu hd hw)
    rfl (writes bo ho hu hs hw) he le_rfl

theorem body (bo : Bounds z o.out.plan ext) (ho : Origin z o.out.plan cfg)
    (hu : z.edge < 2^210)
    (hs : o.out.plan.sortedSimple.length ≤ z.s.simple) (hl : z.s.simple ≤ 128)
    (hd : D.addresses.Perm (Flow.Bind.pointers z.t z.s.evals.length))
    (hw : offset o.out.plan + 32*spanWords a ≤ o.out.plan.vk.len)
    (hr : Replayable o D a) :
    Evaluator.checkBody (8 * allowance 1024 (Evaluator.compactModel o a) a + 32)
      (Evaluator.ports o.out.plan ext) (stream o.out.plan a) (Evaluator.core o a) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨ports bo ho hs hl hu,(includes bo ho hd hw).region⟩,
    progress bo ho hu hd hw hr⟩

end External


#assert_axioms External.inputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.progress [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.body [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
