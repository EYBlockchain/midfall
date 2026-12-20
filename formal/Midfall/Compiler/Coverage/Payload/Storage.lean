import Midfall.Compiler.Coverage.Payload.Core
import Midfall.Compiler.Coverage.SyntaxFits

/-! The quotient write frame is disjoint from the protected input, result, main value and all selectors. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Payload

open Vk

variable {n i j k : Nat} {a b : Bytes} {u v : G₁z} {s : G2fold} {xs : List Word256}

variable {key : Vk.Inputs} {pv : PlanView} {m : ConstraintSystemMeta}
  {gi : DeciderRequest.Model} {o : CertOut}

variable {x : Release.Pinned.Request} {q : DeciderRequest.Input} {t : Decider.Target}
  {c : Codegen.Target} {b₀ : Nat} {cs : Array Nat}

variable {cfg : VerifierMemoryLayoutConfig} {s₀ : Streams} {l : Vm.Plan}

open Solidity (Slots Preserved beforeWrites outsideLinear)
open Vm.Execution (selectorSlot mainSlot resultSlot)
open Source (xSlot quotientSlot)

theorem slots {z : Flow.Site} (hs : Flow.Origin z o.out.plan cfg) :
    Slots o := by
  have ha := hs.addresses
  have hb := hs.scratch
  have h₀ := z.evals_le
  have h₁ := Flow.selector_bound z.s z.a
  have h₂ := Flow.temp_bound z.s z.a
  have h₃ := Flow.stack_bound z.s z.a cfg.quotientStateWords
  have hx : xSlot o = z.t + 160 := by
    change PlanNew.pn _ = _
    rw [ha.x,Flow.pn_offset]
  have hq : quotientSlot o = z.t + 1056 := by
    change PlanNew.pn _ = _
    rw [ha.quotient,Flow.pn_offset]
  simp only [Slots,Preserved,beforeWrites,outsideLinear,hx,hq,mainSlot,resultSlot,selectorSlot,
    ha.quotientEval,Flow.pn_offset,hb.selector,hb.temp,hb.stack]
  refine ⟨⟨⟨.inl (by omega),by omega,by omega,by omega⟩,.inl (by omega)⟩,
    .inl (by omega),.inr (by omega),?_⟩
  intro j _
  exact .inr (by omega)

structure Reserve (cfg : VerifierMemoryLayoutConfig) : Prop where
  state : cfg.quotientStateWords < 2^96
  stack : cfg.quotientStackWords < 2^96
  carried : cfg.accMsmTerms < 2^96
  limited : Pcs.Limited cfg.pcs

theorem Reserve.syntax_ok (h : Reserve cfg) : Syntax.Reserve cfg :=
  ⟨h.state,h.stack,h.limited.source.trans_lt (by decide),h.limited.trace.trans_lt (by decide),
    h.limited.final.trans_lt (by decide),h.carried,h.limited.rot.trans_lt (by decide),
    h.limited.powers.trans_lt (by decide),h.limited.sets.trans_lt (by decide)⟩

end Payload


#assert_axioms Payload.slots [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.Reserve.syntax_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
