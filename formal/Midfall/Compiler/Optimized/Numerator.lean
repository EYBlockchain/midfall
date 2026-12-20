import Midfall.Compiler.Optimized.Certificate

/-! Connect the new numerator to the original validated key image and
the parser's evaluation memory. This discharges the same signed result,
selector labels, absence and byte-preservation conditions as the
canonical Direct proof, without executing the literal program. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Midfall.Yul.Bridge (Obs WorldEq)
open Solidity (Bundle Released scope viewOf At Exact Rejects fresh)
open Release (Artifact BackendLaws)
open Direct (Build heap word)
open Direct.Structured (guardText guardBody)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {fuel : Nat} {b : Bundle} {a : Artifact}
  {o : Direct.Product} {fs : Block} {d : Build} {gen : Emit.Generated} {opts : Options}
  {product : PairingProduct} {gas : ExternalGas} {cd : Bytes}


open Vm.Execution (Live ySlot native_result)
open Solidity (Result WeightsOK direct_setup direct_result)
open Direct.Structured (Setup inverseFault)
variable {M : Memory} {s : EvmState} {c : ExternalCalls}

theorem Verified.directCertificate (v : Verified fuel gi opts a o fs gen) :
    Direct.Certificate gi o := by
  have he := v.checked.source.evidence
  rw [v.direct] at he
  cases he with
  | direct h _ => exact h

theorem Verified.bound (v : Verified fuel gi opts a o fs gen) :
    Direct.Bound a.out.out.plan o.build := by
  unfold Release.Artifact.out
  rw [v.direct]
  exact v.directCertificate.generated.plan

theorem Verified.setup (v : Verified fuel gi opts a o fs gen)
    (live : Live a.out.out.plan a.bundle.reads M s) :
    Setup o.build a.bundle.reads M (M 0 (ySlot a.out.out.plan)) s := by
  have ok := v.checked.evaluated
  unfold Release.Artifact.out at live ⊢
  rw [v.direct] at live ok ⊢
  exact direct_setup s v.directCertificate (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1) live

def Computes (a : Artifact) (d : Build) (body : Block) (M : Memory) (s : EvmState)
    (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) : Except Fault (Direct.Terms r) → Prop
  | .ok es => ∃ t, ExecStmts (Dialect c gas) f V s (guardedCode d a.bundle.pieces body)
      V t .normal ∧ Result a.out.out.plan M s t es
  | .error e => e = inverseFault ∧
      ∃ t, ExecStmts (Dialect c gas) f V s (guardedCode d a.bundle.pieces body)
        V t .halt ∧ t.halted = some (.revert,[])

theorem Verified.numerator (v : Verified fuel gi opts a o fs gen)
    (live : Live a.out.out.plan a.bundle.reads M s) (hw : WeightsOK gi a.bundle M)
    (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) :
    Computes a o.build gen.body M s f V (a.bundle.native gi M) := by
  have cert := v.directCertificate
  have hg := cert.generated.gates
  obtain ⟨t,out,ht,hmatch⟩ :=
    guarded f V v.arithmetic v.checked.covered v.checked.structured hg (v.setup live) hw
  have hn := native_result hg v.checked.structured M hw
  unfold Bundle.native
  rw [hn] at hmatch ⊢
  by_cases good : a.bundle.pieces.good M
  · rw [ite_eq_left good] at hmatch ⊢
    cases hmatch with
    | success hd =>
      exact ⟨t,ht,direct_result (B := a.bundle.reads) (O := a.bundle.pieces) s v.bound
        cert.mode.1 hd (by simp)⟩
  · rw [ite_eq_right good] at hmatch ⊢
    cases hmatch with
    | inverse hx => exact ⟨rfl,t,ht,by rw [hx]⟩

#assert_axioms Verified.setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Verified.numerator [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

