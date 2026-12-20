import Midfall.Compiler.Coverage.Flow.PcsSimRaw

/-! Raw declarations, assignments, inversions, stores and point copies. -/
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

variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

theorem Raw.init (hk : 257 ≤ k) (he : Read ctx 0 s (slot cs 64 e) v) :
    Raw cs ctx (d+1) k s [ylet x e] (s.push x v) := by
  intro D hd
  cases D with
  | zero => omega
  | succ => exact Steps.init hk he

theorem Raw.assign (hk : 257 ≤ k) (he : Read ctx 0 s (slot cs 64 e) v)
    (hx : set x v s.vars = some ls) :
    Raw cs ctx (d+1) k s [yset x e] {s with vars := ls} := by
  intro D hd
  cases D with
  | zero => omega
  | succ => exact Steps.assign hk he hx

theorem Raw.inverse {a₀ b₀ : Vm.Term} (hk : 259 ≤ k) (he : Scalar ctx 0 s (slot cs 63 e) a₀)
    (hc : ctx.inverses.lookup a₀ = some b₀) :
    Raw cs ctx (d+1) k s [ylet x (ycall "scalar_inv" [e])] (s.inverse ctx.scratch x a₀ b₀) := by
  intro D hd
  cases D with
  | zero => omega
  | succ => exact Steps.inverse hk he hc

theorem Raw.store (hk : 260 ≤ k) (he : Read ctx 0 s (slot cs 63 e) (.known p))
    (hf : Read ctx 0 s (slot cs 63 f) v) (hp : Safe p 32) :
    Raw cs ctx (d+1) k s [yexpr (yop .mstore [e,f])] (s.write p v) := by
  intro D hd
  cases D with
  | zero => omega
  | succ => exact Steps.store hk he hf hp

theorem Raw.stage (hk : 260 ≤ k) (he : Read ctx 0 s (slot cs 63 e) (.known p))
    (hf : Read ctx 0 s (slot cs 63 f) (.known q)) (hp : Safe p 32) (ht : Fresh s.table p) :
    Raw cs ctx (d+1) k s [yexpr (yop .mstore [e,f])] (s.write p (.known q) ((p,q)::s.table)) := by
  intro D hd
  cases D with
  | zero => omega
  | succ => exact Steps.stage hk he hf hp ht

theorem Raw.copy {point : Opening.Point} (hk : 261 ≤ k) (he : Read ctx 0 s (slot cs 63 e) (.known p))
    (hf : Read ctx 0 s (slot cs 63 f) (.known q)) (hp : Safe p 128) (hq : Safe q 128)
    (hr : Opening.pointAt s.heap q = some point) :
    Raw cs ctx (d+1) k s [yexpr (yop .mcopy [e,f,ylit g1Bytes])] (s.copy p point) := by
  intro D hd
  cases D with
  | zero => omega
  | succ => exact Steps.copy hk he hf hp hq hr

#assert_axioms Raw.copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Raw.assign [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
