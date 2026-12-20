import Midfall.Compiler.Coverage.Flow.PcsSimInputs
import Midfall.Compiler.Coverage.Flow.PcsWalkBounds

/-! Seed the signed rotation walk with x, ω and ω inverse from the symbolic input heap. -/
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


namespace Walkers

open PcsProof (forward backward)
open Opening (byPower rotate)
open Vm.Execution (times)
variable {rs : List Int} {r r' : Int} {a₀ b₀ : Vm.Term} {root : State}
    {P Q : Int → Prop}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def X (l : Vm.Plan) := wordAt (pn l.memory.xMptr)
def omega (l : Vm.Plan) := wordAt (header l .omega)
def omegaInv (l : Vm.Plan) := wordAt (header l .omegaInv)
def baseAddr (l : Vm.Plan) := pn l.memory.rotPointsMptr

def locals (l : Vm.Plan) (v : Vm.Term) : Locals :=
  [("x_pow_of_omega",.field v),("omega_inv",.field (omegaInv l)),
   ("omega",.field (omega l)),("x",.field (X l))]

def setup : Body :=
  [ ylet "x" (yop .mload [yvar "X_MPTR"])
  , ylet "omega" (yop .mload [yvar "OMEGA_MPTR"])
  , ylet "omega_inv" (yop .mload [yvar "OMEGA_INV_MPTR"])
  , ylet "x_pow_of_omega" (yvar "x") ]

def saved (rs : List Int) (r : Int) :=
  ((rs.findIdx? (fun y => y == r)).map fun i =>
    mstoreAdd "ROT_POINTS_MPTR" (i*wordBytes) (yvar "x_pow_of_omega")).toList

def Placed (l : Vm.Plan) (rs : List Int) (s : State) (r : Int) :=
  Opening.load s.heap (cellAt (baseAddr l) (rs.idxOf r)) = some (.field (rotate l (.value r)))

structure Invariant (l : Vm.Plan) (rs : List Int) (root : State) (P : Int → Prop)
    (v : Vm.Term) (s : State) : Prop where
  vars : s.vars = locals l v
  guards : s.guards = root.guards
  writes : Writes root.heap s.heap (baseAddr l) (rs.length*32)
  cells : ∀ r ∈ rs, P r → Placed l rs s r

structure Input (cs : Source.Table) (l : Vm.Plan) (rs : List Int) (s : State) : Prop where
  refs : Literals cs l
  vars : s.vars = []
  table : s.table = []
  x : InputWord s.heap (pn l.memory.xMptr)
  positive : InputWord s.heap (header l .omega)
  negative : InputWord s.heap (header l .omegaInv)
  safe : Safe (baseAddr l) (rs.length*32)

theorem start (h : Input cs l rs s) :
    Raw cs ctx 62 2600 s setup {s with vars := locals l (X l)} := by
  have hl := h.refs
  refine Raw.cons (Raw.init (by decide) (Read.input (by decide) (by decide) hl.x h.x))
    (Raw.cons (Raw.init (by decide) (Read.input (by decide) (by decide) hl.omega h.positive))
    (Raw.cons (Raw.init (by decide) (Read.input (by decide) (by decide) hl.omegaInv h.negative)) ?_))
  let s' := ((s.push "x" (.field (X l))).push "omega" (.field (omega l))).push
    "omega_inv" (.field (omegaInv l))
  have hx : get "x" s'.vars = some (.field (X l)) := rfl
  have he : s'.push "x_pow_of_omega" (.field (X l)) = {s with vars := locals l (X l)} := by
    simp only [s',State.push,h.vars,locals]
  rw [← he]
  exact Raw.init (by decide) (Read.localAt (by decide) (by decide) hl.supply (by decide +kernel) hx)

#assert_axioms start [propext, Classical.choice, Quot.sound] native []

end Walkers

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
