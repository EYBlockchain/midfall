import Midfall.Compiler.Coverage.Flow.PcsSimInterpLookup

/-! Arithmetic reads under constant substitution. Track the two different nesting depths in field subtraction. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open Vm.Execution (times plus)
open Opening (minus)
variable {a₀ b₀ : Vm.Term}
theorem Read.modulus (hd : d < 32) (hu : 0 < D) (ha : Supply Typing.common cs)
    (hr : get "r" s.vars = some R) : Read ctx d s (slot cs D (yvar "r")) R :=
  Read.localAt hd hu ha (by decide +kernel) hr

theorem Read.product (hd : d + 1 < 32) (hu : 0 < D) (ha : Supply Typing.common cs)
    (hr : get "r" s.vars = some R)
    (he : Scalar ctx (d+1) s (slot cs D e) a₀) (hf : Scalar ctx (d+1) s (slot cs D f) b₀) :
    Read ctx d s (slot cs (D+1) (yop .mulmod [e,f,yvar "r"])) (.field (times a₀ b₀)) :=
  Read.mul (by omega) he hf (Read.modulus hd hu ha hr)

theorem Read.addition (hd : d + 1 < 32) (hu : 0 < D) (ha : Supply Typing.common cs)
    (hr : get "r" s.vars = some R)
    (he : Scalar ctx (d+1) s (slot cs D e) a₀) (hf : Scalar ctx (d+1) s (slot cs D f) b₀) :
    Read ctx d s (slot cs (D+1) (yop .addmod [e,f,yvar "r"])) (.field (plus a₀ b₀)) :=
  Read.sum (by omega) he hf (Read.modulus hd hu ha hr)

theorem Read.diff (hd : d + 2 < 32) (hu : 0 < D) (ha : Supply Typing.common cs)
    (hr : get "r" s.vars = some R)
    (he : Scalar ctx (d+1) s (slot cs (D+1) e) a₀) (hf : Read ctx (d+2) s (slot cs D f) (.field b₀)) :
    Read ctx d s (slot cs (D+2) (subFrom e f)) (.field (minus a₀ b₀)) := by
  change Read ctx d s (yop .addmod [slot cs (D+1) e,
    yop .sub [slot cs D (yvar "r"),slot cs D f],slot cs (D+1) (yvar "r")]) _
  have hx : cs.lookup "r" = none := ha.none (by decide +kernel)
  rw [at_name hu hx,at_name (Nat.succ_pos D) hx]
  exact Read.sub hd he hf hr

theorem get_head : get x ((x,v)::ks) = some v := by rw [get,ite_eq_left rfl]

theorem set_head : set x v ((x,w)::ks) = some ((x,v)::ks) := by
  rw [set,ite_eq_left rfl]

theorem get_next (hne : x ≠ y) : get x ((y,v)::ks) = get x ks := by
  rw [get,ite_eq_right (Ne.symm hne)]

theorem Read.latest (hd : d < 32) (hu : 0 < D) (ha : Supply Typing.common cs)
    (hx : atom x = true) :
    Read ctx d (s.push x v) (slot cs D (yvar x)) v :=
  Read.localAt hd hu ha hx get_head

#assert_axioms Read.product [propext, Classical.choice, Quot.sound] native []
#assert_axioms Read.diff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Read.latest [propext, Classical.choice, Quot.sound] native []
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
