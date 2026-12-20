import Midfall.Compiler.Scope.Simulation
import Midfall.Compiler.Scope.Derivation
import Midfall.Compiler.Scope.Check
import Midfall.Compiler.Assembly

/-!
Use the actual source tree with named constant lookup. Both sides
have identical variable environments and EVM state, even on abrupt
exit. There are no conditions on which instructions are reached.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

open YulSemantics (Dialect FDecl FScope FunEnv VEnv EResult Code Res Step
  EvalExpr EvalArgs ExecStmt ExecStmts ExecLoop Outcome hoist lookupFun selectSwitch bindZeros restore)
open Midfall.Yul

namespace Lookup

def statements (c : ExternalCalls) (gas : ExternalGas) (cs : Table)
    (V : List (String × U256)) (st : EvmState) (raw : Body) (W : List (String × U256))
    (post : EvmState) (out : Outcome) : Prop :=
  let D := machine (named cs) c gas
  let b := tagBody cs raw
  ExecStmts D [hoist D b] V st b W post out

def block (c : ExternalCalls) (gas : ExternalGas) (cs : Table)
    (V : List (String × U256)) (st : EvmState) (raw : Body) (W : List (String × U256))
    (post : EvmState) (out : Outcome) : Prop :=
  ExecStmt (machine (named cs) c gas) [] V st (.block (tagBody cs raw)) W post out

def committed (c : ExternalCalls) (gas : ExternalGas) (cs : Table)
    (pre : EvmState) (V : List (String × U256)) (st : EvmState)
    (raw : Body) (o : Bridge.Obs) : Prop :=
  ∃ W t, statements c gas cs V st raw W t o.outcome ∧ o.state = committedState pre t

end Lookup

variable {L R : Interpretation} {c : ExternalCalls} {gas : ExternalGas}
  {cs : Table} {γ : Ctx} {k : Nat} {e t : E} {s u : S} {a b : Body}

variable {V W : List (String × U256)} {pre st post : EvmState} {out : Outcome}
  {o : Bridge.Obs} {addr : U256} {v : Verifier} {files : Files}
  {C : Solidity.Context} {cd : Bytes}

variable {vars : Names}

theorem Resolved.statements (h : Resolved cs vars a b) :
    Lookup.statements c gas cs V st a W post out ↔
    ExecStmts (Bridge.Dialect c gas) (Solidity.top c gas b) V st b W post out := by
  have hs := h.derivation.similar
  exact hs.iff (LinkedEnv.cons (hs.linked c gas) .nil) (V := V) (st := st)
    (z := .sres W post out)

theorem Resolved.block (h : Resolved cs vars a b) :
    Lookup.block c gas cs V st a W post out ↔
      ExecStmt (Bridge.Dialect c gas) [] V st (.block b) W post out :=
  (Similar.block h.derivation.similar).iff (LinkedEnv.nil (c := c) (gas := gas))
    (V := V) (st := st) (z := .sres W post out)

theorem Resolved.committed (h : Resolved cs vars a b) :
    Lookup.committed c gas cs pre V st a o ↔
    Solidity.At (Solidity.top c gas b) pre V st b o := by
  simp only [Lookup.committed,Solidity.At,h.statements]

theorem Valid.probe_exec (h : Valid v) :
    Lookup.statements c gas v.head.constants V st v.probe W post out ↔
      ExecStmts (Bridge.Dialect c gas) (Solidity.top c gas v.smoke) V st v.smoke W post out :=
  h.probe.statements

theorem Valid.first_exec (h : Valid v) :
    Lookup.statements c gas v.head.constants V st v.first W post out ↔
      ExecStmts (Bridge.Dialect c gas) (Solidity.top c gas (Solidity.front v))
        V st (Solidity.front v) W post out :=
  h.first.statements

theorem Valid.second_exec (h : Valid v) :
    Lookup.statements c gas v.head.constants V st v.second W post out ↔
      ExecStmts (Bridge.Dialect c gas) (Solidity.top c gas (Solidity.mainBlock v))
        V st (Solidity.mainBlock v) W post out :=
  h.second.statements

theorem Checked.key_exec (h : Checked files) (hk : Source.key files.2 = some a) :
    Lookup.block c gas [] V st a W post out ↔
      ExecStmt (Bridge.Dialect c gas) [] V st (.block a) W post out :=
  (h.bound hk).block

#assert_axioms Resolved.statements [propext, Classical.choice, Quot.sound] native []
#assert_axioms Resolved.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Resolved.committed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.probe_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.first_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.second_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.key_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

