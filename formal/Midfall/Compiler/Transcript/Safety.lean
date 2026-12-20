import Midfall.Compiler.Transcript.Script

/-! The parsed, closed Yul must have exactly the native schedule. Reject
overlapping writes, a wrong Q pointer or an unexpected X3 width. -/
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

open Midfall.Generator.PlanNew (pn)
open NativeSchedule (permCount evalCount)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {l : Vm.Plan}
  {x : SnapXcript r G} {s : EvmState} {cd : Bytes} {t u v : Transcript}
  {p q tm n dst : Nat} {mem : Ram}

def Away (a k b m : Nat) : Prop := a+k ≤ b ∨ b+m ≤ a
instance (a k b m : Nat) : Decidable (Away a k b m) := by unfold Away; infer_instance

def Effect.spares (q n : Nat) : Effect → Prop
  | .store dst _ => Away q n dst 32
  | .copy dst _ | .point dst _ => Away q n dst 128
  | .squeeze tm _ dst => Away q n tm 32 ∧ Away q n dst 32
  | .check _ => True

instance (q n : Nat) (e : Effect) : Decidable (e.spares q n) := by
  cases e <;> unfold Effect.spares <;> infer_instance

def Spared (q n : Nat) (xs : List Effect) : Prop := ∀ e ∈ xs, e.spares q n
instance (q n : Nat) (xs : List Effect) : Decidable (Spared q n xs) := by
  unfold Spared; infer_instance

/-- For each event, check the live buffer at that step and every later
write that could overwrite its persistent result. Q evaluations are read
from calldata again by the opening stage, using the pointer saved at x3. -/
def Slot.Safe (tm p n : Nat) (tail : List Effect) : Slot → Prop
  | .point d => tm+(n+128) ≤ d ∧ Spared d 128 tail
  | .eval d => tm+(n+32) ≤ d ∧ Spared d 32 tail
  | .qeval a => p = a
  | .challenge d => tm+32 ≤ d ∧ Spared d 32 tail
  | .cut d slot pos => p = pos ∧ tm+32 ≤ d ∧ tm+32 ≤ slot ∧ Away d 32 slot 32 ∧
      Spared d 32 tail ∧ Spared slot 32 tail

instance (tm p n : Nat) (tail : List Effect) (a : Slot) : Decidable (a.Safe tm p n tail) := by
  cases a <;> unfold Slot.Safe <;> infer_instance

def safe (tm : Nat) : Nat → Nat → List Slot → Bool
  | _,_,[] => true
  | p,n,a::as =>
    let p' := a.advance p
    let n' := a.nextSize n
    decide (a.Safe tm p n (script tm p' n' as)) && safe tm p' n' as

def Fits (vk : VerifyingKey FrR G) (l : Vm.Plan) (pv : PlanView) : Prop :=
  l.meta_.adviceIndices = List.range vk.cs.numAdviceColumns ∧
  pv.numInstances < r ∧
  Spared (pn l.memory.vkMptr) l.vk.len (expected vk l pv) ∧
  safe pv.memory.transcriptMptr l.proofLayout.proofCptr
    (192 + 32*pv.numInstances) (slots vk l) = true

instance (vk : VerifyingKey FrR G) (l : Vm.Plan) (pv : PlanView) : Decidable (Fits vk l pv) := by
  unfold Fits; infer_instance

theorem safe_cons {a : Slot} {as : List Slot} (h : safe tm p n (a::as) = true) :
    a.Safe tm p n (script tm (a.advance p) (a.nextSize n) as) ∧
      safe tm (a.advance p) (a.nextSize n) as = true := by
  simpa only [safe,Bool.and_eq_true,decide_eq_true_eq] using h

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
  {b : Bundle} {cd : Bytes} {ms : List (Msg FrR G₁)} {iw : Array Word256} {inst : Array FrR}
variable {fuel : Nat}

def check (fuel : Nat) (R : Render r G₁ G₂ Gₜ) : Bool :=
  decide (R.E.field.numBits = 255) && decide (Fits R.vk R.plan R.pv) &&
    decide (translate fuel R.pv R.helpers (R.slice .transcriptParser) =
      some (expected R.vk R.plan R.pv))

structure Checked (fuel : Nat) (R : Render r G₁ G₂ Gₜ) : Prop where
  bits : R.E.field.numBits = 255
  fits : Fits R.vk R.plan R.pv
  script : translate fuel R.pv R.helpers (R.slice .transcriptParser) =
      some (expected R.vk R.plan R.pv)

theorem check_ok (h : check fuel R = true) : Checked fuel R := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

#assert_axioms safe_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
