import Midfall.Compiler.Constructor.Vectors
import Midfall.Compiler.Constructor.Wide
import Midfall.Compiler.Constructor.Subgroup
import Midfall.Compiler.PointCheck.External
import Midfall.Compiler.Opening.ScalarFrame

/-!
Relate each literal call frame to the honest byte relation. Inversion,
arbitrary-length all-identity MSM and the off-subgroup failure are
proved without a pairing or group model.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)
open Midfall.CheckedGenerator.Opening (Frame Outside bytesAt_add bytesAt_take bytesAt_size)


namespace Probe

variable {l : Layout} {a : Probe} {s : EvmState} {product : PairingProduct}
  {rel : Yul.ExternalCallRelation}

def Accepted (l : Layout) (a : Probe) (rel : Yul.ExternalCallRelation) : Prop :=
  rel.validInput (bytesOfWords (a.inputs l)) = true ∧
    rel.output (bytesOfWords (a.inputs l)) = some (bytesOfWords a.outputs)

def Answered (l : Layout) (a : Probe) (product : PairingProduct) : Prop :=
  ∀ s, Span s (a.base l) (a.inputs l) →
    (callsOf product).Call (a.request l s) s (a.expected s)

theorem Accepted.answered {k : Test} (ha : a.Accepted l rel) (ht : a.test = some k)
    (hp : Opening.Picks product rel) (had : word a.target = rel.address) :
    a.Answered l product := by
  intro s h
  simp only [expected,ht]
  apply Opening.honest_call hp (show (a.request l s).target = rel.address from had)
  · rw [request_input h]
    exact ha.1
  · rw [request_input h]
    exact ha.2

theorem inverse_accepted (l : Layout) : inverse.Accepted l Yul.modexpRelation := by
  have hout := modexpInv_correct 2 (by decide) (by decide)
  have hin : bytesOfWords (inverse.inputs l) = Yul.modexpInvFrame 2 := by rfl
  have hbody : bytesOfWords inverse.outputs = bytesNatBE ((↑(2:Nat) : ZMod Yul.blsR)⁻¹).val
      Yul.wordBytes := by
    rw [outputs,words_single]
    simp only [invTwo,Nat.cast_ofNat]
    rfl
  unfold Accepted
  rw [hin,hbody]
  exact Opening.accepted_modexp hout

theorem inverse_answered (l : Layout) (product : PairingProduct) :
    inverse.Answered l product :=
  (inverse_accepted l).answered rfl (Opening.picks_modexp product) rfl

theorem wide_answered (hl : l.Fits) (product : PairingProduct) : wide.Answered l product :=
  Accepted.answered (show wide.Accepted l Yul.g1MsmRelation from wide_msm hl.1)
    rfl (Opening.picks_msm product) rfl

theorem subgroup_rejected (l : Layout) :
    Yul.g1MsmValidInput (bytesOfWords (subgroup.inputs l)) = false := by
  rw [inputs,words_snoc,←bytesAppend_eq_append]
  have hp : (bytesOfWords katOffSubgroupWords).size = 128 := by rw [words_size]; rfl
  have he := PointCheck.singleton_valid (bytesOfWords katOffSubgroupWords)
    (bytesNatBE 1 32) hp (bytesNatBE_size _ _)
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨q,hq,hv⟩ := he.mp h
  rw [badPoint_decodes] at hq
  cases hq
  rw [badPoint_invalid] at hv
  exact Bool.false_ne_true hv

theorem subgroup_answered (l : Layout) (product : PairingProduct) :
    subgroup.Answered l product := by
  intro s h
  apply PointCheck.honest_failure rfl
  rw [show Yul.g1MsmRelation.validInput = Yul.g1MsmValidInput by rfl,
      request_input h,subgroup_rejected l]

#assert_axioms inverse_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms wide_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms subgroup_answered [propext, Classical.choice, Quot.sound] native []

end Probe

end Midfall.CheckedGenerator.Constructor
