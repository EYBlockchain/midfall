import Midfall.Compiler.Transcript.Preamble
import Midfall.Compiler.Middle.Projections
import Midfall.Compiler.Middle.Key

/-! The verified script retains all outputs in the concrete memory passed to
Lagrange and PCS, including the full key and all native challenge values. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
open Direct (num word number_eval)
open Vm.Execution (Opcode Expr Stmt Block Code)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
  {b : Bundle} {cd : Bytes} {ms : List (Msg FrR G₁)} {iw : Array Word256} {inst : Array FrR}
open Midfall.Generator.PlanNew (pn)
open Midfall.Yul (PairingProduct)
variable {x : SnapXcript r G₁} {s t : EvmState} {mem : Ram} {fuel : Nat}
  {product : PairingProduct}


theorem Witness.boot (w : Witness R cd ms iw inst x) (ht : Checked fuel R)
    (hc : G1CodecLaws R.E.g1) (hn : R.pv.numInstances = R.cfg.numInstances)
    (hd : loadWord mem (pn R.plan.memory.vkMptr) = frWord R.vk.transcriptRepr) :
    let tm := R.pv.memory.transcriptMptr
    let n := R.pv.numInstances
    let ps := publicPositions R.pv
    Buffer tm (192+32*n) (applyAll cd mem (preamble tm (pn R.plan.memory.vkMptr) n ps))
      (Parser.boot R.E.g1 R.vk inst (transcriptOf R.E keccak256 ms)) := by
  have hi : R.pv.numInstances = inst.size := hn.trans w.count.symm
  have hw : (publicPositions R.pv).map (cdWord cd) = inst.toList.map frWord := by
    rw [publicPositions,hn]
    exact inst_words w.decoded
  have hc' := ht.fits.2.1
  rw [hi] at hc'
  dsimp only
  rw [hi]
  exact ⟨rfl,preamble_bytes (t := transcriptOf R.E keccak256 ms) rfl hd hc.toEip_one hw hc' _⟩

theorem Witness.saved (w : Witness R cd ms iw inst x) (ht : Checked fuel R)
    (hc : G1CodecLaws R.E.g1) (hn : R.pv.numInstances = R.cfg.numInstances)
    (hd : loadWord mem (pn R.plan.memory.vkMptr) = frWord R.vk.transcriptRepr) :
    Saved R.E.g1 cd (applyAll cd mem (expected R.vk R.plan R.pv)) (Middle.rows R.vk R.plan x) := by
  have hboot := w.boot ht hc hn hd
  obtain ⟨u,hflow⟩ := w.flow
  have hl := w.laid hc.eipRoundtrip
  have hs := ht.fits.2.2.2
  have rows := Middle.rows_slots (l := R.plan) w.dimensions
  rw [← Middle.rows_events R.vk R.plan x] at hflow hl
  rw [← rows] at hs
  rw [expected,apply_append,apply_append,← rows]
  exact simulation hboot hflow hl hs

def Key (l : Vm.Plan) (s : EvmState) :=
  bytesAt s (pn l.memory.vkMptr) l.vk.len = l.vk.bytes

theorem Checked.key (ht : Checked fuel R) (hk : Key R.plan s)
    (h : Same s t (applyAll cd s.memory (expected R.vk R.plan R.pv))) :
    Key R.plan t := by
  change bytes t.memory _ _ = _
  rw [h.memory,ht.fits.2.2.1.bytes]
  exact hk

theorem Checked.saved (ht : Checked fuel R) (hp : LoweringV3.PayloadAgrees R)
    (hn : R.pv.numInstances = R.cfg.numInstances) (hk : Key R.plan s)
    (hlen : 31 ≤ R.plan.vk.constants.length) (hc : G1CodecLaws R.E.g1)
    (w : Witness R cd ms iw inst x)
    (h : Same s t (applyAll cd s.memory (expected R.vk R.plan R.pv))) :
    Saved R.E.g1 cd t.memory (Middle.rows R.vk R.plan x) := by
  rw [h.memory]
  have hlen' : 0 < R.pv.vk.constants.length := lt_of_lt_of_le (by decide) hlen
  exact w.saved ht hc hn ((Middle.key_cell R hk 0 hlen').trans hp.digest)

#assert_axioms Witness.boot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Witness.saved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.saved [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
