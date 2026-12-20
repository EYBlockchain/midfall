import Midfall.Compiler.Coverage.Vm.CarryPoint

/-! The layout reserves two output points and a disjoint 160-byte multiplication buffer above the copied key. -/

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
open Accumulator (first lhs rhs scratch sites leftBlock rightBlock validation msm)
open Vm.Execution (vkBase modulus)

structure Arena (l : Vm.Plan) (cell : Cell) : Prop where
  left : Frame (Saved cell) (lhs l) 128
  right : Frame (Saved cell) (rhs l) 128
  temp : Frame (Saved cell) (scratch l) 160

theorem arena (hl : Accumulator.Layout l i) (hv : boundary ≤ vkBase l) :
    Arena l (payload (vkBase l) l.vk.len) := by
  obtain ⟨_,ha,hb,hc,hd⟩ := hl
  change vkBase l + l.vk.len ≤ lhs l at ha
  have far {p n : Nat} (h : lhs l ≤ p) : Away (payload (vkBase l) l.vk.len) p n :=
    .inl (ha.trans h)
  exact ⟨Frame.saved (by omega) (by omega) (far le_rfl),
    Frame.saved (by omega) (by omega) (far (by omega)),
    Frame.saved (by omega) hd (far (by omega))⟩

theorem One.msm (hf : Frame P p 160) (hg : Frame P q 128)
    (ha : ∀ m h, (engine key boundary (m+d)).args fs xs h es =
      done [.number 12000,.number 12,.number (word p),.number 160,.number (word q),.number 128] h)
    (hy : Permissions.set xs "out" .unknown = ys) :
    One P key fs xs (.assign ["out"] (.builtin .staticcall es)) ys (d+2) := by
  intro n hn h hh
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hp := hf.high
  have hq := hg.high
  have hr : Range boundary (word p).toNat (160 : U256).toNat ∧
      Range boundary (word q).toNat (128 : U256).toNat :=
    ⟨word_range (q := 160) (.inr (.inr ⟨hf.low,hp⟩)) (by omega) (by decide),
      word_range (q := 128) (.inr (.inr ⟨hg.low,hq⟩)) (by omega) (by decide)⟩
  have hh' := hg.forget (i := q) (j := 128) le_rfl le_rfl hh
  refine ⟨_,?_,hh'⟩
  change (engine key boundary (m+d+1+1)).stmt _ _ _ _ = _
  rw [stage_succ,stage_succ]
  simp only [stage,evalStmt,evalExpr,ha,next_done,operate,opCall,ite_eq_left hr]
  rw [word_nat (show q < 2^256 by omega),←hy]
  rfl

#assert_axioms arena [propext, Classical.choice, Quot.sound] native []
#assert_axioms One.msm [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
