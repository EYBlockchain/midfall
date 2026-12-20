import Midfall.Compiler.Middle.Cut

/-! Resolve the scalar inversion helper against the stamped Solidity
function environment, deriving all four literal sites from the checked
constant table. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compare

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Solidity (Bundle Stamped Protected viewOf Mode At Exact Rejects scope)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
    {b : Bundle} {x : SnapXcript r G₁} {cd : Bytes} {ms : List (Msg FrR G₁)} {inst : Array FrR}
    {t₁ t₂ t₃ : Transcript}


variable {iw : Array Word256} {d : DualMSM FrR G₁ G₂ Gₜ} {qs : Array (VerifierQuery FrR G₁)}
    {e : Fault} {es : Direct.Terms r}


open Midfall.Lowering.GenAst (yif yop yvar yexpr ycall ylet ylit yset modexpFrameStores emitScalarInvAt)
open Midfall.LoweringV2.Blocks.VkLoading (vkSite)
open Midfall.LoweringV3.BatchInvert (helperBody)
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail preBlock_of_facts)
open Midfall.Yul.Bridge (Dialect)
open YulSemantics (lookupFun FDecl)
open Opening (inverseDecl HasInverse scratch)

variable {c : ExternalCalls} {gas : ExternalGas}

def raw (p : Nat) (cs : Source.Table) : Source.Body :=
  let fr := vkSite "FR_MODULUS" cs
  let bad := [yexpr (ycall "fail" [vkSite "ERR_NON_CANONICAL_SCALAR" cs])]
  let failed := [yexpr (ycall "fail" [vkSite "ERR_PRECOMPILE_FAILED" cs])]
  [yif (yop .iszero [yop .lt [yvar "x",fr]]) bad,
   yif (yop .iszero [yvar "x"]) bad,
   ylet "p" (ylit p)] ++ modexpFrameStores "p" (yvar "x") fr templateConstantsDefault ++
  [yif (yop .iszero [yop .staticcall [vkSite "MODEXP_GAS" cs,ylit 5,yvar "p",ylit 192,
    yvar "p",ylit 32]]) failed,
   yif (yop .iszero [yop .eq [yop .returndatasize [],ylit 32]]) failed,
   yset "inv" (yop .mload [yvar "p"])]

theorem emitted (pv : PlanView) (cs : Source.Table) :
    helperBody cs (emitScalarInvAt pv) = raw pv.memory.scalarInvScratchMptr cs := by
  kernel_rfl

set_option maxHeartbeats 1000000 in
theorem sites (pv : PlanView) (m : Model) :
    (LoweringV3.expectedConsts pv m).lookup "MODEXP_GAS" = some m.templateConstants.gas.modexp ∧
    (LoweringV3.expectedConsts pv m).lookup "ERR_NON_CANONICAL_SCALAR" = some 0x77530042 ∧
    (LoweringV3.expectedConsts pv m).lookup "ERR_PRECOMPILE_FAILED" = some 0x84e81692 := by
  cases h1 : m.expectedVkCodehash <;> cases h2 : m.quotientExternal <;>
    cases h3 : m.expectedQuotientCodehash <;> cases h4 : m.expectedHasAccumulator <;>
      simp [LoweringV3.expectedConsts,h1,h2,h3,h4,List.lookup]

def declaration (R : Render r G₁ G₂ Gₜ) : FDecl (Dialect c gas) :=
  ⟨["x"],["inv"],helperBody R.consts (emitScalarInvAt R.pv)⟩

theorem declaration_eq {extra : Source.Table} (hp : Solidity.Parameters R.pv R.model extra)
    (hr : R.consts.lookup "FR_MODULUS" = some r) :
    declaration (c := c) (gas := gas) R = inverseDecl (scratch R.plan)
      R.model.templateConstants.gas.modexp 0x77530042 0x84e81692 := by
  obtain ⟨hg,hn,hf⟩ := sites R.pv R.model
  have hg' : R.consts.lookup "MODEXP_GAS" = _ := hp.lookup hg
  have hn' : R.consts.lookup "ERR_NON_CANONICAL_SCALAR" = _ := hp.lookup hn
  have hf' : R.consts.lookup "ERR_PRECOMPILE_FAILED" = _ := hp.lookup hf
  rw [declaration,emitted]
  simp only [raw,vkSite,hg',hn',hf',hr]
  rfl

set_option maxRecDepth 16384 in
theorem inverse_lookup (hp : PfxFacts R) (addr : U256) (rest : Source.Body) :
    let f := Solidity.top c gas (R.preBlock addr ++ rest)
    lookupFun f "scalar_inv" = some (declaration R,f) := by
  rw [preBlock_of_facts hp]
  dsimp only
  kernel_rfl

theorem has_inverse [DecidableEq G₂] (cert : Stamped gi m b) (addr : U256)
    (hb : scratch b.base.output.out.plan + 192 < 2^256) :
    HasInverse (scope c gas gi b.base addr) (scratch b.base.output.out.plan) := by
  let R := renderOf gi b.base.output
  have hr : R.consts.lookup "FR_MODULUS" = some r := by
    rw [cert.source.entry.cFR]
    rfl
  have he := inverse_lookup (c := c) (gas := gas) cert.source.entry addr (Solidity.tail gi b.base)
  dsimp only at he
  rw [declaration_eq (R := R) cert.source.constants hr] at he
  exact ⟨hb,_,_,_,_,he,Solidity.has_fail cert.source.entry _ _⟩

#assert_axioms emitted [propext] native []
#assert_axioms sites [propext, Classical.choice, Quot.sound] native []
#assert_axioms declaration_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms inverse_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms has_inverse [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compare

