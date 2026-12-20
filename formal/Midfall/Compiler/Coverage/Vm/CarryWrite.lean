import Midfall.Compiler.Coverage.Vm.CarrySteps

/-! Check concrete word stores and both memory ranges of a point copy, preserving the saved key. -/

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

theorem One.store (hf : Frame P p 32)
    (ha : ∀ m h, (engine key boundary (m+d)).args fs xs h es =
      done [.number (word p),v] h) :
    One P key fs xs (.exprStmt (.builtin .mstore es)) xs (d+2) := by
  intro n hn h hh
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hh' := hf.store (i := p) le_rfl le_rfl hh v
  have hr := word_address hf.low hf.high
  have hp := word_nat (show p < 2 ^ 256 from Nat.lt_of_lt_of_le (by omega) hf.high)
  refine ⟨_,?_,hh'⟩
  change (engine key boundary (m+d+1+1)).stmt _ _ _ _ = _
  rw [stage_succ,stage_succ]
  simp only [stage,evalStmt,evalExpr,ha,next_done,operate,opStore,ite_eq_left hr]
  rw [hp]

theorem One.offset {j z : Nat} (hf : Frame P p z) (hj : j+32 ≤ z)
    (ha : ∀ m h, (engine key boundary (m+d)).args fs xs h es =
      done [.number (word p + word j),v] h) :
    One P key fs xs (.exprStmt (.builtin .mstore es)) xs (d+2) := by
  apply One.store (v := v) (hf.sub (i := p+j) (j := 32) (by omega) (by omega))
  intro m h
  rw [ha,show word p + word j = word (p+j) from (BitVec.ofNat_add p j).symm]

theorem One.copy (hf : Frame P p 160) (hg : Frame P q 128)
    (ha : ∀ m h, (engine key boundary (m+d)).args fs xs h es =
      done [.number (word p),.number (word q),.number 128] h) :
    One P key fs xs (.exprStmt (.builtin .mcopy es)) xs (d+2) := by
  intro n hn h hh
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hp := hf.high
  have hq := hg.high
  have hr : Range boundary (word p).toNat (128 : U256).toNat ∧
      Range boundary (word q).toNat (128 : U256).toNat :=
    ⟨word_range (q := 128) (.inr (.inr ⟨hf.low,by omega⟩)) (by omega) (by decide),
      word_range (q := 128) (.inr (.inr ⟨hg.low,hq⟩)) (by omega) (by decide)⟩
  have hh' := hf.forget (i := p) (j := 128) le_rfl (by omega) hh
  refine ⟨_,?_,hh'⟩
  change (engine key boundary (m+d+1+1)).stmt _ _ _ _ = _
  rw [stage_succ,stage_succ]
  simp only [stage,evalStmt,evalExpr,ha,next_done,operate,opMove,ite_eq_left hr]
  rw [word_nat (show p < 2^256 by omega)]
  rfl

#assert_axioms One.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms One.offset [propext, Classical.choice, Quot.sound] native []
#assert_axioms One.copy [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
