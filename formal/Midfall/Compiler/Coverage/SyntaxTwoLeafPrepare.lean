import Midfall.Compiler.Coverage.SyntaxTwoLeafNative
import Midfall.Compiler.Coverage.SyntaxTwoLeafGoodDigests
import Midfall.Compiler.Coverage.SyntaxTwoLeafBadDigests
import Midfall.Compiler.Backend.Poseidon.Collapse

/-! Accelerated transcript execution with unconditional equality to native preparation. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1

def fromWire (b : Bool) (x : Bytes) : Option G₁z := Fast.readPoint x (points b)

theorem fromWire_eq (b : Bool) : fromWire b = g1CodecC.ofCompressed? := by
  funext x
  exact (Fast.readPoint_eq x _).symm.trans (cached_eq x _)

def quick (b : Bool) : VerifierEnv r G₁z G2fold G₁z :=
  { Backend.F1.input.E with
    g1 := {g1CodecC with toEip := Fast.eip, ofCompressed? := fromWire b} }

theorem quick_eq (b : Bool) : Backend.F1.input.E = quick b := by
  unfold quick
  rw [← Fast.eip_eq,fromWire_eq]
  rfl

def hash (b : Bool) := if b then Good.Transcript.hash else Bad.Transcript.hash

theorem hash_eq (b : Bool) : keccak256 = hash b := by
  cases b
  · exact Bad.Transcript.hash_eq.symm
  · exact Good.Transcript.hash_eq.symm

def start (b : Bool) := Transcript.initWithHash (hash b) (proof b)

theorem start_eq (b : Bool) : Transcript.initFromBytes (proof b) = start b := by
  rw [start,← hash_eq]
  rfl

def prepared (b : Bool) (xs : List Fast.Evidence) : {v // native b = v} :=
  ⟨_,by
    delta native prepare prepareWith Verifier.prepare Verifier.verifyAlgebraicConstraints Pcs.kzg
      multiPrepare MultiPrepare.addDummies phaseA phaseB phaseC tmRead MultiPrepare.finalCom
    rewrite [Fast.parseDef.property,Fast.algebraDef.property,Fast.read_eq,Fast.scalar.property,
      quick_eq b,start_eq b]
    conv_lhs =>
      dsimp only
      rw (config := {transparency := .default}) [Fast.skip_eq xs]⟩

def pointRows (b : Bool) : Except Fault (List (List Fast.Row)) := do
  let (v,t) ← (Fast.parseDef.val (quick b).g1 Features.solidity key #[#[1]]
    #[#[instances b]]).run (start b)
  let (w,t') ← (Fast.algebraDef.val (quick b).g1 Features.solidity key v.permutations
    v.lookups v.trashcans 1 1 #[#[instances b]]).run t
  let qs ← Verifier.linearize (quick b).delta key v.adviceCommitments #[#[1]]
    v.y v.beta v.gamma v.theta v.trashChallenge v.challenges w
  let (a,_) ← (phaseA (G₂ := G2fold) (Gₜ := G₁z) (quick b).g1 (quick b).field Features.solidity
    false qs).run t'
  return a.qComs.toList.map Fast.rows

#assert_axioms fromWire_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms quick_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms hash_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms start_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms prepared [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
