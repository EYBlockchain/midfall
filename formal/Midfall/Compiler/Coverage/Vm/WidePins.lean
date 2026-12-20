import Midfall.Compiler.Coverage.Vm.WideCallee

/-! Read the expected length and digest directly from the generated constant table. -/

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

open WidenedWitness (testPin)

theorem expected {pv : PlanView} {m : Model} {extra : Source.Table} {ext : QuotientExternal}
    {p : Evaluator.Pin}
    (h : Solidity.Parameters pv m extra) (he : m.quotientExternal = some ext)
    (hl : m.expectedQuotientLen = some p.1) (hh : m.expectedQuotientCodehash = some p.2) :
    (constTableOf m).lookup "EXPECTED_QUOTIENT_LENGTH" = some p.1 ∧
    (constTableOf m).lookup "EXPECTED_QUOTIENT_CODEHASH_WORD" = some p.2.toNat := by
  constructor <;> apply h.lookup <;> unfold LoweringV3.expectedConsts <;>
    rw [he,hl,hh] <;> cases m.expectedVkCodehash <;> rfl

theorem pins (h : Replay fuel gi t job good bad) (hx : isExternal (job.render gi)) :
    let R := job.render gi
    R.flags.expectedQuotient = some testPin ∧
    R.consts.lookup "EXPECTED_QUOTIENT_LENGTH" = some testPin.1 ∧
    R.consts.lookup "EXPECTED_QUOTIENT_CODEHASH_WORD" = some testPin.2.toNat ∧
    0 < testPin.1 ∧ testPin.1 < 2 ^ 256 := by
  obtain ⟨v,hb⟩ := Decider.built h.generated
  obtain ⟨p,hp⟩ := enabled hb hx
  cases assigned h hp
  obtain ⟨ext,he⟩ := Option.isSome_iff_exists.mp hx
  have hp' := hb.engine.selected.pin.trans hp
  have hl := hb.engine.linked.1
  have hh := hb.engine.linked.2.1
  rw [hp'] at hl hh
  have ht := expected (p := testPin) hb.engine.constants he hl hh
  exact ⟨h.source.input.selected.2.trans hp,ht.1,ht.2,by decide,by decide⟩

#assert_axioms expected [propext, Classical.choice, Quot.sound] native []
#assert_axioms pins [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide
