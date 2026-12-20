import Midfall.Compiler.Coverage.Vm.WideFrame

/-! The generated render’s pinned model, key, account placement, codec and trust model satisfy WorldW. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.Wide

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] wideG1 wideG2
open Midfall.LoweringW
open Midfall.Yul.Bridge (hashOfBytes)
open WidenedWitness (Sample Replay context placement keyAddress)
open Decider (Target Build)
variable {gi : Backend.Input} {t : Target} {job : Build} {fuel : Nat} {good bad : Sample}
  {cd : Bytes} {Q : EvalObject} {v : Source.Verifier}

theorem enabled (h : Decider.Built fuel gi t job v)
    (hx : isExternal (job.render gi)) : ∃ p, t.pin = some p := by
  have he : (job.render gi).model.quotientExternal.isSome = job.variant.pin.isSome :=
    h.engine.linked.2.2.1
  rw [h.engine.selected.pin] at he
  exact Option.isSome_iff_exists.mp (he.symm.trans hx)

theorem pinned (h : Replay fuel gi t job good bad) (hx : isExternal (job.render gi)) :
    QPinnedEnv (job.render gi) (context t job).world (addr (context t job)) ∧
      Evaluator.Separate (addr (context t job)) := by
  obtain ⟨v,hb⟩ := Decider.built h.generated
  obtain ⟨p,hp⟩ := enabled hb hx
  have he : (job.render gi).flags.expectedQuotient = some p :=
    h.source.input.selected.2.trans hp
  have hw := h.installed.pinned
  rw [hp] at hw
  cases hq : (context t job).evaluator with
  | none => rw [hq] at hw; exact hw.elim
  | some q =>
    rw [hq] at hw
    have ha : addr (context t job) = q := by rw [addr,hq]; rfl
    rw [ha]
    exact ⟨⟨p.1,p.2,he,hw.1,hw.2⟩,h.installed.separate q hq⟩

theorem world (h : Replay fuel gi t job good bad) (hm : Runtime.Method cd) (Q : EvalObject) :
    let C := context t job
    let L := shell C.world
    WorldW (job.render gi) Q Backend.product C.world L keccak256 C.authorized (addr C) cd
      (Solidity.fresh C.world cd) (evalModel Q C.world L (addr C)) := by
  obtain ⟨v,hb⟩ := Decider.built h.generated
  refine ⟨deployed h,entry hb hm,h.backend.precompiles,h.backend.codec.headline,?_,?_⟩
  · intro hx
    obtain ⟨hp,hs⟩ := pinned h hx
    exact ⟨hp,hs,evaluatorTrust_model ..⟩
  · exact fun _ => h.backend.codec.ofEip_toEip _

#assert_axioms enabled [propext, Classical.choice, Quot.sound] native []
#assert_axioms pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms world [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide
