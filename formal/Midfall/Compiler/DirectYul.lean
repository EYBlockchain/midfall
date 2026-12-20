import Midfall.Compiler.DirectTree

/-! Exact evaluation of the emitted expression AST by the open EVM
dialect of the vendored Yul big-step semantics. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv VEnv ExecStmt ExecStmts)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

abbrev YExpr := YulSemantics.Expr YulSemantics.EVM.Op
def num (n : Nat) : YExpr := .lit (.number n)
def heap (s : EvmState) : Heap := loadWord s.memory

def Tree.emit : Tree → YExpr
  | .lit w => num w.toNat
  | .load p => .builtin .mload [num p]
  | .plus x y => .builtin .addmod [x.emit, y.emit, num r]
  | .times x y => .builtin .mulmod [x.emit, y.emit, num r]
  | .neg x => .builtin .addmod [num 0, .builtin .sub [num r, x.emit], num r]

/-- Argument expressions are visited from right to left. A read changes
    only the active-memory watermark. -/
def Tree.after : Tree → EvmState → EvmState
  | .lit _, s => s
  | .load p, s => touchMemory s (word p).toNat 32
  | .plus x y, s | .times x y, s => x.after (y.after s)
  | .neg x, s => x.after s

@[simp] theorem Tree.after_memory (t : Tree) (s : EvmState) : (t.after s).memory = s.memory := by
  induction t generalizing s <;> simp [Tree.after, touchMemory, *]

@[simp] theorem Tree.after_heap (t : Tree) (s : EvmState) : heap (t.after s) = heap s := by
  simp [heap]

variable {c : ExternalCalls} {gas : ExternalGas}
  (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))

theorem number_eval (s : EvmState) (n : Nat) :
    EvalExpr (Dialect c gas) funs V s (num n) (.vals [word n] s) := Step.lit

theorem Tree.run (t : Tree) (s : EvmState) :
    EvalExpr (Dialect c gas) funs V s t.emit (.vals [t.eval (heap s)] (t.after s)) := by
  induction t generalizing s with
  | lit w =>
    have h := number_eval funs V s w.toNat
    rw [word, BitVec.ofNat_toNat] at h
    exact h
  | load p =>
    exact Step.builtinOk (Step.argsCons Step.argsNil (number_eval funs V s p)) rfl
  | plus a b ha hb =>
    have left := ha (b.after s)
    rw [Tree.after_heap] at left
    exact Step.builtinOk
      (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil (number_eval funs V s r))
        (hb s)) left) rfl
  | times a b ha hb =>
    have left := ha (b.after s)
    rw [Tree.after_heap] at left
    exact Step.builtinOk
      (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil (number_eval funs V s r))
        (hb s)) left) rfl
  | neg a ha =>
    have sub : EvalExpr (Dialect c gas) funs V s (.builtin .sub [num r, a.emit])
        (.vals [word r - a.eval (heap s)] (a.after s)) :=
      Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (ha s))
        (number_eval funs V _ r)) rfl
    exact Step.builtinOk
      (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil (number_eval funs V s r))
        sub) (number_eval funs V _ 0)) rfl

theorem gate_run {l : Layout} {gs : Gates} {s : EvmState} {read : Slot → FrR}
    (ok : l.check gs = true) (mem : Ready l gs (heap s) read)
    {g : Identity FrR} (hg : g ∈ gs) :
    let t := tree l gs g.2
    EvalExpr (Dialect c gas) funs V s t.emit (.vals [frWord (g.2.eval read)] (t.after s)) := by
  rw [← gate_eval ok mem hg]
  exact Tree.run funs V _ s

theorem gate_iff {l : Layout} {gs : Gates} {s : EvmState} {read : Slot → FrR}
    (ok : l.check gs = true) (mem : Ready l gs (heap s) read)
    {g : Identity FrR} (hg : g ∈ gs) (hc : c.Functional) (hgas : gas.Functional)
    (out : EResult (Dialect c gas)) :
    let t := tree l gs g.2
    EvalExpr (Dialect c gas) funs V s t.emit out ↔
      out = .vals [frWord (g.2.eval read)] (t.after s) := by
  have h := gate_run funs V ok mem hg
  constructor
  · intro h'
    exact EvalExpr.det (dialect_deterministic hc hgas) h' h
  · rintro rfl
    exact h

#assert_axioms Tree.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
