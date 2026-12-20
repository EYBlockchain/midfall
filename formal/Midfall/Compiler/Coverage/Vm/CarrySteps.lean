import Midfall.Compiler.Coverage.Vm.CarryBook

/-! Compose exact permission runs while retaining a memory invariant across unknown branches. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace Midfall.CheckedGenerator.Coverage.Permission.Carry

open Midfall Midfall.Yul
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num)
open Accumulator (shiftDecl sentinelDecl packingDecl coordDecl pointDecl validateDecl)
open Midfall.Lowering.GenAst (yvar yop ylit ycall ylet yset yexpr yif yblock)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {i d p q n m : Nat} {xs ys : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {src : U256} {cell : Cell} {s : S} {e : E}
  {x : String} {post : Vars → Heap → Prop}
  {ns : List String} {es : List E} {ws : Values} {zs : Vars}
  {P : Heap → Prop} {α : Type}

def One (P : Heap → Prop) (key : Option (List UInt8)) (fs : Funs)
    (xs : Vars) (s : S) (ys : Vars) (cost : Nat) : Prop :=
  ∀ n, cost ≤ n → ∀ {h}, P h → ∃ k, (engine key boundary n).stmt fs xs h s = done ys k ∧ P k

def Many (P : Heap → Prop) (key : Option (List UInt8)) (fs : Funs)
    (xs : Vars) (b : Body) (ys : Vars) (cost : Nat) : Prop :=
  ∀ n, cost ≤ n → ∀ {h}, P h → ∃ k, (engine key boundary n).stmts fs xs h b = done ys k ∧ P k

def Call (P : Heap → Prop) (key : Option (List UInt8)) (fs : Funs)
    (x : String) (vs ws : Values) (cost : Nat) : Prop :=
  ∀ n, cost ≤ n → ∀ {h}, P h →
    ∃ k, applyFun (engine key boundary n) fs x vs h = done ws k ∧ P k

theorem One.cost (ho : One P key fs xs s ys d) (hd : d ≤ n) : One P key fs xs s ys n :=
  fun _ hn => ho _ (hd.trans hn)

theorem Many.cost (ho : Many P key fs xs b ys d) (hd : d ≤ n) : Many P key fs xs b ys n :=
  fun _ hn => ho _ (hd.trans hn)

theorem Many.nil (hn : 1 ≤ n) : Many P key fs xs [] xs n := by
  intro m hm h hh
  cases m with
  | zero => omega
  | succ => exact ⟨_,rfl,hh⟩

theorem One.pure (hr : ∀ m h, (engine key boundary (m+n)).stmt fs xs h s = done ys h) :
    One P key fs xs s ys n := by
  intro m hm h hh
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact ⟨h,hr k h,hh⟩

theorem One.cons (ho : One P key fs xs s ys d) (ht : Many P key fs ys b zs d) :
    Many P key fs xs (s::b) zs (d+1) := by
  intro n hn h hh
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨k,hk,hsk⟩ := ho n (by omega) hh
    obtain ⟨m,hm,hsm⟩ := ht n (by omega) hsk
    exact ⟨m,by rw [stmts_cons,hk,next_done,hm],hsm⟩

theorem Many.block (hb : Many P key (hoist evm b :: fs) xs b ys d)
    (hr : restore xs ys = zs) : One P key fs xs (.block b) zs (d+1) := by
  intro n hn h hh
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨k,hk,hsk⟩ := hb n (by omega) hh
    refine ⟨k,?_,hsk⟩
    rw [stage_succ]
    simp only [stage,evalStmt,trim,hk,next_done,hr]

theorem Call.pure (hr : ∀ n, d ≤ n → ∀ h,
    applyFun (engine key boundary n) fs x vs h = done ws h) :
    Call P key fs x vs ws d :=
  fun n hn {_} hs => ⟨_,hr n hn _,hs⟩

#assert_axioms One.cost [propext, Classical.choice, Quot.sound] native []
#assert_axioms Many.cost [propext, Classical.choice, Quot.sound] native []
#assert_axioms Many.nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms One.pure [propext, Classical.choice, Quot.sound] native []
#assert_axioms One.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Many.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Call.pure [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
