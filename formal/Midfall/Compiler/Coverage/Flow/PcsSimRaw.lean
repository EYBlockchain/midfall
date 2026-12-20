import Midfall.Compiler.Coverage.Flow.PcsSimLoop
import Midfall.Compiler.Coverage.Flow.PcsTyping
import Midfall.Compiler.Coverage.SyntaxMapUse

/-! Raw-block simulation is stable under the emitter's available inlining depth. -/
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

def slot (cs : Source.Table) (D : Nat) (e : E) := Inline.inExpr D e cs []

theorem at_name (hu : 0 < D) (hx : cs.lookup x = none) :
    slot cs D (yvar x) = yvar x := by
  cases D with
  | zero => omega
  | succ => simp [slot,yvar,Inline.inExpr,Inline.shadowed,hx]

theorem at_number (hu : 0 < D) (hx : cs.lookup x = some p) :
    slot cs D (yvar x) = ylit p := by
  cases D with
  | zero => omega
  | succ => simp [slot,yvar,ylit,Inline.inExpr,Inline.shadowed,hx]

theorem Read.localAt (hd : d < 32) (hu : 0 < D) (ha : Supply Typing.common cs)
    (hat : atom x = true) (hx : get x s.vars = some v) :
    Read ctx d s (slot cs D (yvar x)) v := by
  rw [at_name hu (ha.none hat)]
  exact Read.local' hd hx

theorem Read.named (hd : d < 32) (hu : 0 < D) (ha : Supply Typing.common cs)
    (hat : x ∈ PcsText.stems) (hx : get (numbered x i) s.vars = some v) :
    Read ctx d s (slot cs D (yvar (numbered x i))) v :=
  Read.localAt hd hu ha (PcsText.suffix_atom hat i) hx

theorem Read.const (hd : d < 32) (hu : 0 < D) (hx : cs.lookup x = some p) :
    Read ctx d s (slot cs D (yvar x)) (.known p) := by
  rw [at_number hu hx]
  exact Read.number hd _

def Raw (cs : Source.Table) (ctx : Context) (d k : Nat) (s : State) (b : Body) (t : State) : Prop :=
  ∀ D, d ≤ D → Steps ctx d k s (mapRaw D cs b) t

theorem Raw.nil (hk : 1 ≤ k) : Raw cs ctx d k s [] s := by
  intro D _
  rw [Typing.raw_nil]
  exact Steps.nil hk

theorem Raw.cost (ha : Raw cs ctx d k s a t) (hk : k ≤ n) : Raw cs ctx d n s a t :=
  fun D h => (ha D h).cost hk

theorem Raw.append (ha : Raw cs ctx d k s a t) (hb : Raw cs ctx d k t b u) :
    Raw cs ctx d k s (a ++ b) u := by
  intro D h
  rw [Typing.raw_append]
  exact (ha D h).append (hb D h)

theorem Raw.cons (ha : Raw cs ctx d k s [st] t) (hb : Raw cs ctx d k t b u) :
    Raw cs ctx d k s (st::b) u := ha.append hb

theorem Raw.block (ha : Raw cs ctx d k s a t) (hk : 1 ≤ k) (hn : k+1 ≤ n) :
    Raw cs ctx (d+1) n s [yblock a] (s.pop t) := by
  intro D h
  cases D with
  | zero => omega
  | succ D => exact (ha D (by omega)).block hk hn

theorem Raw.pcs (ha : Raw cs ctx 62 k s a t) (hs : s.vars = []) (ht : s.table = [])
    (hk : k < 34000) (hc : Supply Typing.common cs) (hb : Typing.region 62 Typing.common Typing.main a = true) :
    Access.Pcs (Inline.inlineContractConstants cs a) := by
  rw [Typing.mapRaw_eq hc (by decide +kernel) hb]
  exact (ha 64 (by decide)).pcs hs ht hk

#assert_axioms Raw.pcs [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
