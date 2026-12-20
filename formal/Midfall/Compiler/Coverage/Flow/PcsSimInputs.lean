import Midfall.Compiler.Coverage.Flow.PcsSimLiterals

/-! Reading named input cells and indexed memory words through the actual inliner. -/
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

def InputWord (h : Opening.Heap) (p : Nat) :=
  Safe p 32 ∧ Opening.load h p = some (.field (wordAt p))

def InputPoint (h : Opening.Heap) (p : Nat) :=
  Safe p 128 ∧ Opening.pointAt h p = some (Opening.unitPoint p)

theorem Read.input (hd : d+1 < 32) (hu : 0 < D) (hx : cs.lookup x = some p)
    (hp : InputWord s.heap p) :
    Read ctx d s (slot cs (D+1) (yop .mload [yvar x])) (.field (wordAt p)) :=
  Read.load (by omega) (Read.const (by omega) hu hx) hp.1 hp.2

theorem Read.index (hd : d+1 < 32) (hu : 0 < D) (hx : cs.lookup x = some p) (i : Nat) :
    Read ctx d s (slot cs (D+1) (yop .add [yvar x,ylit (i*wordBytes)])) (.known (cellAt p i)) := by
  cases D with
  | zero => omega
  | succ =>
    exact Read.add (by omega) (Read.const (by omega) hu hx) (Read.number (by omega) (i*wordBytes))

theorem Read.wordAt {a₀ : Vm.Term} (hd : d+2 < 32) (hu : 0 < D)
    (hx : cs.lookup x = some p) (hi : Safe (cellAt p i) 32)
    (hv : Opening.load s.heap (cellAt p i) = some (.field a₀)) :
    Read ctx d s (slot cs (D+2) (yop .mload [yop .add [yvar x,ylit (i*wordBytes)]])) (.field a₀) :=
  Read.load (by omega) (Read.index (by omega) hu hx i) hi hv

theorem Raw.writeAt (hk : 260 ≤ k) (hx : cs.lookup x = some p)
    (hf : Read ctx 0 s (slot cs 63 f) v) (hp : Safe (cellAt p i) 32) :
    Raw cs ctx (d+1) k s [mstoreAdd x (i*wordBytes) f] (s.write (cellAt p i) v) :=
  Raw.store hk (Read.index (by decide) (D := 62) (by decide) hx i) hf hp

#assert_axioms Raw.writeAt [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
