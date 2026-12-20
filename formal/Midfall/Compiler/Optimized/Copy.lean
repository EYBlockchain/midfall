import Midfall.Compiler.Optimized.Call

/-! The optimized Direct renderer copies non-contiguous limb views in
whole-word runs. Every source read uses the original write log, so even
overlapping MCOPY has snapshot semantics. The proof relates all bytes,
including those untouched by the copy. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)


open Midfall.Yul.Word (loadWord_top qFoldBytes_succ)
open Vm.Execution (read read_sound overlay)

def copyWords (ctx : Context) (ws : Cells) (dst src : Nat) : Nat → Option Cells
  | 0 => some ws
  | n + 1 => do
    let ws' ← copyWords ctx ws dst src n
    let v ← read ctx.fields ctx.fixed ws (src + 32*n)
    let u ← v.canonical
    let p := dst + 32*n
    if p % 32 = 0 ∧ p+32 ≤ 2^256 then some ((p,u) :: ws') else none

def moved (t : EvmState) (dst src n : Nat) : EvmState :=
  { touchMemory2 t dst n src n with memory := copyWithin t.memory dst src n }

theorem byte_at (mem : Nat → UInt8) (p i : Nat) (hi : i < 32) :
    byteAt (loadWord mem p) (31-i) = mem (p+i) := by
  have cut : ((loadWord mem p >>> (8 * (32 - (i+1)))).setWidth 8).toNat =
      (mem (p+i)).toNat := by
    rw [loadWord_top _ _ _ (by omega) (by omega),qFoldBytes_succ,
      BitVec.setWidth_or,BitVec.setWidth_shiftLeft_of_le (by decide),
      BitVec.shiftLeft_eq_zero (by decide),BitVec.zero_or,BitVec.setWidth_ofNat_of_le (by decide),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
  apply UInt8.toNat_inj.mp
  rw [byteAt,← cut,show 32-(i+1) = 31-i by omega]
  rfl

theorem copy_succ (mem : Nat → UInt8) (p q n : Nat) :
    copyWithin mem p q (32*(n+1)) =
      storeWord (copyWithin mem p q (32*n)) (p+32*n) (loadWord mem (q+32*n)) := by
  funext i
  simp only [storeWord, copyWithin]
  by_cases hi : p+32*n ≤ i ∧ i < p+32*n+32
  · rw [ite_eq_left hi, ite_eq_left (show p ≤ i ∧ i < p+32*(n+1) by omega),
      byte_at _ _ _ (by omega)]
    congr 1
    omega
  · rw [ite_eq_right hi]
    have : (p ≤ i ∧ i < p+32*(n+1)) = (p ≤ i ∧ i < p+32*n) := by
      apply propext; omega
    simp only [this]

variable {c : ExternalCalls} {gas : ExternalGas} {m : Memory} {s t : EvmState}
  {outer : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)}
  {σ τ : Machine} {scopes : Stack} {go : Runner}
  {ctx : Context} {fuel : Nat}


theorem copyWords_sound (ready : Ready m s ctx.fields ctx.fixed) {ws out : Cells}
    {dst src n : Nat} (h : Effects m s t ws)
    (hc : copyWords ctx ws dst src n = some out) :
    Effects m s (moved t dst src (32*n)) out := by
  induction n generalizing out with
  | zero =>
    cases hc
    refine ⟨?_,h.aligned⟩
    have he : copyWithin t.memory dst src (32*0) = t.memory := by
      funext i
      exact ite_eq_right (by omega)
    unfold moved
    rw [he]
    exact congrArg (fun a : EvmState =>
      {a with activeWords := (touchMemory2 t dst (32*0) src (32*0)).activeWords}) h.state
  | succ n ih =>
    rw [copyWords] at hc
    obtain ⟨ws',hws,hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨v,hv,hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨u,hu,hc⟩ := Option.bind_eq_some_iff.mp hc
    dsimp only at hc
    split at hc
    · rename_i ha
      cases hc
      have hword := read_sound ready h hv
      rw [← Value.canonical_eval hu] at hword
      have hw := (ih hws).store (dst+32*n) u ha
      refine ⟨?_,hw.aligned⟩
      unfold moved
      rw [copy_succ,hword]
      exact congrArg (fun a : EvmState =>
        {a with activeWords :=
          (touchMemory2 t dst (32*(n+1)) src (32*(n+1))).activeWords}) hw.state
    · contradiction

#assert_axioms byte_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms copy_succ [propext, Classical.choice, Quot.sound] native []
#assert_axioms copyWords_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

