import Midfall.Compiler.Coverage.Vm.CarryArena

/-! Track the exact public-accumulator validation locals and two scalar positions between the emitted blocks. -/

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

def sourceL (l : Vm.Plan) (i : Nat) := word (first l) + word (i * 32)
def sourceR (l : Vm.Plan) (i : Nat) := sourceL l i + 160 + 32

def initial (v out fail : Value) : Vars :=
  [("success",v),("r",.number modulus),("out",out),("precompile_failed",fail)]

def start (l : Vm.Plan) (i : Nat) (v out fail : Value) : Vars :=
  [("lhs_scalar_ptr",.number (sourceL l i + 160)),("acc_instance_ptr",.number (sourceL l i)),
   ("point_words",.number 5),("coord_words",.number 2),("limbs_per_word",.number 4),
   ("limb_base",.number (word (2 ^ 56))),("n",.number 7),("bits",.number 56)] ++
    initial v out fail

def loadedL (l : Vm.Plan) (i : Nat) (v out fail : Value) : Vars :=
  ("lhs_ok",.unknown) :: ("lhs_is_id",.unknown) :: start l i v out fail

def lhsReady (l : Vm.Plan) (i : Nat) (v fail : Value) : Vars :=
  ("acc_scratch",.number (word (scratch l))) :: loadedL l i v .unknown fail

def lhsScalar (l : Vm.Plan) (i : Nat) (v fail : Value) : Vars :=
  ("lhs_scalar",.unknown) :: lhsReady l i v fail

def pointers (l : Vm.Plan) (i : Nat) (v : Value) : Vars :=
  ("rhs_scalar_ptr",.number (sourceR l i + 160)) ::
  ("rhs_instance_ptr",.number (sourceR l i)) :: lhsReady l i v .unknown

def loadedR (l : Vm.Plan) (i : Nat) (v : Value) : Vars :=
  ("rhs_ok",.unknown) :: ("rhs_is_id",.unknown) :: pointers l i v

def rhsReady (l : Vm.Plan) (i : Nat) (v : Value) (p : U256) : Vars :=
  ("acc_pair_ptr",.number p) :: loadedR l i v

def rhsScalar (l : Vm.Plan) (i : Nat) (v : Value) (p : U256) : Vars :=
  ("rhs_scalar",.unknown) :: rhsReady l i v p

def rhsFinal (l : Vm.Plan) (i : Nat) (v : Value) : Vars :=
  ("acc_msm_len",.number 160) :: rhsReady l i v (word (scratch l) + 160)

theorem lead :
    Many P key fs (initial v (.number 0) (.number 0))
      (Accumulator.lead i (sites l)) (start l i v v (.number 0)) 64 := by
  intro n hn h hh
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨h,rfl,hh⟩

theorem lhs_merge :
    joinVars (lhsScalar l i v (.number 0)) (lhsScalar l i v .unknown) =
      some (lhsScalar l i v .unknown) := by
  unfold lhsScalar lhsReady loadedL start initial
  simp only [List.cons_append,List.nil_append]
  repeat apply joinCons
  rfl

#assert_axioms lead [propext, Classical.choice, Quot.sound] native []
#assert_axioms lhs_merge [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
