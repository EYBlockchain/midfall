import Midfall.Compiler.Permissions.Check

/-! Even above the spill boundary the first guard touches only scratch and the free pointer. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM

open Midfall.LoweringV2
open Solidity (reject report top front mainBlock)
open Source (Verifier Body)
open YulSemantics (hoist)

variable {c : ExternalCalls} {g : ExternalGas} {s : EvmState} {floor : Nat}
  {V W : RealVars} {n : Nat} {v : Verifier} {rest : Body} {runtime : Bytes}


def free (s : EvmState) := (loadWord s.memory 64).toNat

def spillGuard : Stmt Op :=
  .cond (pfxMemCondNum boundary) (pfxRevertBody 0xc9888d23)

theorem literal (fs : FunEnv (guarded c g floor)) (V : RealVars) (s : EvmState) (n : Nat) :
    EvalExpr (guarded c g floor) fs V s (lit n) (.vals [Direct.word n] s) := Step.lit

theorem fail_guarded (fs : FunEnv (guarded c g floor)) (V : RealVars)
    (s : EvmState) (err : Nat) :
    ExecStmt (guarded c g floor) fs V s (.block (pfxRevertBody err)) V
      (reject s err) .halt := by
  have hd : YulSemantics.restore (D := guarded c g floor) V V = V := by
    simp [YulSemantics.restore]
  have step : ExecStmts (guarded c g floor)
      (hoist (guarded c g floor) (pfxRevertBody err) :: fs) V s
      (pfxRevertBody err) V (reject s err) .halt := by
    refine Step.seqCons (V1 := V) (st1 := report s err) ?_ (Step.seqStop ?_ (by decide))
    · refine Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil
        (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil
          (literal _ _ _ err)) (literal _ _ _ 224)) ⟨True.intro,pfxOkShl (c := c) (g := g) _ _⟩))
        (literal _ _ _ 0)) ⟨Or.inr (.inl (by decide)),?_⟩)
      rfl
    · exact Step.exprStmtHalt (Step.builtinHalt (Step.argsCons (Step.argsCons Step.argsNil
        (literal _ _ _ 4)) (literal _ _ _ 0)) ⟨Or.inr (.inl (by decide)),pfxOkRevert ..⟩)
  have run := Step.block step
  rwa [hd] at run

theorem spill_eval (fs : FunEnv (guarded c g floor)) (V : RealVars) (s : EvmState) :
    EvalExpr (guarded c g floor) fs V s (pfxMemCondNum boundary)
      (.vals [pfxMemWord s.memory boundary] (touchMemory s 64 32)) := by
  have load : EvalExpr (guarded c g floor) fs V s (.builtin .mload [lit 64])
      (.vals [loadWord s.memory 64] (touchMemory s 64 32)) :=
    Step.builtinOk (Step.argsCons Step.argsNil (literal _ _ _ 64)) ⟨Or.inl rfl,rfl⟩
  exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (literal _ _ _ boundary))
    load) ⟨True.intro,rfl⟩

theorem high (hc : c.Functional) (hg : g.Functional) (h : boundary < free s) :
    Safe c g floor V s (spillGuard :: rest) := by
  intro W t o ev
  have ne : pfxMemWord s.memory boundary ≠ 0 :=
    mt (pfxMemWord_eq_zero s.memory boundary (by decide)).mp (Nat.not_le_of_gt h)
  have err : ExecStmts (Dialect c g) (top c g (spillGuard::rest)) V s (spillGuard::rest) V
      (reject (touchMemory s 64 32) 0xc9888d23) .halt :=
    Step.seqStop (Step.ifTrue (pfxMemEv boundary).ev ne (Solidity.error_body _ _ _ _)) (by decide)
  obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det (Bridge.dialect_deterministic hc hg) ev err
  exact Step.seqStop (Step.ifTrue (spill_eval _ _ _) ne (fail_guarded _ _ _ _)) (by decide)


#assert_axioms fail_guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms spill_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms high [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
