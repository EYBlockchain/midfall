import Midfall.Compiler.Evaluator.Window

/-! A replay step uses only the caller's copied data and temporary memory.
The relation tracks every byte at or above the output pointer. Memory below
it, the allocation watermark and the ambient execution environment may vary.
Every checked step replays on a related state with exactly the same values. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

namespace Replay

variable {floor p : Nat} {s t u s' t' : EvmState}
  {args ws : List U256} {op : Op} {w : U256}


def Above (floor : Nat) (s t : EvmState) : Prop :=
  ∀ i, floor ≤ i → s.memory i = t.memory i

theorem Above.refl (floor : Nat) (s : EvmState) : Above floor s s := fun _ _ => rfl

theorem Above.symm (h : Above floor s t) : Above floor t s := fun i hi => (h i hi).symm

theorem Above.trans (h : Above floor s t) (k : Above floor t u) : Above floor s u :=
  fun i hi => (h i hi).trans (k i hi)

theorem Above.word (h : Above floor s t) (hp : floor ≤ p) :
    loadWord s.memory p = loadWord t.memory p :=
  Midfall.Yul.Word.loadWord_congr _ _ _ (fun _ _ => h _ (by omega))

theorem Above.write (h : Above floor s t) (p : Nat) (w : U256) :
    Above floor (Permissions.written s p w) (Permissions.written t p w) := by
  intro i hi
  change storeWord s.memory p w i = storeWord t.memory p w i
  rw [storeWord,storeWord,h i hi]

def coreOps (floor : Nat) : Oracle :=
  fun op args s z => localOps floor op args s z ∧
    match z with
    | .ok ws t => ∀ {s'}, Above floor s s' →
        ∃ t', Above floor t t' ∧ localOps floor op args s' (.ok ws t')
    | .halt _ => False

@[reducible] def coreEvm (floor : Nat) := machine (coreOps floor)

theorem included (floor : Nat) : Lift.Le (coreOps floor) (localOps floor) := fun h => h.1

theorem repeat_ok (h : coreOps floor op args s (.ok ws t)) (he : Above floor s s') :
    ∃ t', Above floor t t' ∧ coreOps floor op args s' (.ok ws t') := by
  obtain ⟨t',ht',run⟩ := h.2 he
  refine ⟨t',ht',run,?_⟩
  intro u hu
  obtain ⟨u',hu',run'⟩ := h.2 (he.trans hu)
  exact ⟨u',ht'.symm.trans hu',run'⟩

theorem pure_ok (ok : ∀ x, localOps floor op args x (.ok ws x)) :
    coreOps floor op args s (.ok ws s) :=
  ⟨ok s,fun {_} h => ⟨_,h,ok _⟩⟩

theorem mload_ok (lo : floor ≤ w.toNat) (hi : w.toNat+32 ≤ 2^256) :
    coreOps floor .mload [w] s
      (.ok [loadWord s.memory w.toNat] (touchMemory s w.toNat 32)) := by
  refine ⟨⟨Or.inr (Or.inr (Or.inr ⟨lo,hi⟩)),rfl⟩,?_⟩
  intro u hu
  rw [hu.word lo]
  exact ⟨touchMemory u w.toNat 32,hu,Or.inr (Or.inr (Or.inr ⟨lo,hi⟩)),rfl⟩

theorem mstore_ok (lo : floor ≤ w.toNat) (hi : w.toNat+32 ≤ 2^256) (v : U256) :
    coreOps floor .mstore [w,v] s (.ok [] (Permissions.written s w.toNat v)) :=
  ⟨⟨Or.inr (Or.inr ⟨lo,hi⟩),rfl⟩,fun {_} hu =>
    ⟨_,hu.write _ _,Or.inr (Or.inr ⟨lo,hi⟩),rfl⟩⟩

#assert_axioms Above.word [propext, Quot.sound] native []
#assert_axioms Above.write [propext] native []
#assert_axioms repeat_ok [propext, Quot.sound] native []
#assert_axioms pure_ok [propext, Quot.sound] native []
#assert_axioms mload_ok [propext, Quot.sound] native []
#assert_axioms mstore_ok [propext, Quot.sound] native []
end Replay

end Midfall.CheckedGenerator.Evaluator

