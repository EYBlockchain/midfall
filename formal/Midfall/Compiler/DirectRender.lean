import Midfall.Compiler.DirectPrefix
import Midfall.Compiler.VmCompile

/-! Rendering the literal Direct path, with the weighted generator for
structured families. Emit actual numeric addresses for typed gate stores.
The shared structured code references the symbolic YP_k constants. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientEvaluator Midfall.Generator.PlanNew
open Midfall.LoweringV2 Midfall.Generator.Certified

def Tree.text : Tree → String
  | .lit w => toString w.toNat
  | .load p => s!"mload({p})"
  | .plus x y => s!"addmod({x.text}, {y.text}, {r})"
  | .times x y => s!"mulmod({x.text}, {y.text}, {r})"
  | .neg x => s!"addmod(0, sub({r}, {x.text}), {r})"

def Write.text (w : Write) : String := s!"mstore({w.dst}, {w.rhs.text})"

def Layout.constants (l : Layout) : List String :=
  let decl (name : String) (n : Nat) := s!"uint256 internal constant {name} = {n};"
  [decl "Q_MAIN_ACC" l.state, decl "Q_R_MPTR" l.prime, decl "Y_POW_MPTR" (l.power 0)] ++
    ((List.range l.count).map fun i => decl s!"YP_{i}" (l.power i)) ++
    ((List.range l.columns.length).map fun i => decl s!"Q_BUCKET_{i}" (l.selector + 32*i))

structure Families where
  lines : List String
  sites : List FoldSite

def family (ev : Evaluator FrR) (n : Nat) (block : FM FrR (Option (List String))) :
    Except Fault Families := do
  if n = 0 then return ⟨[], []⟩
  let (body, sites, _) ← runFamilyBlock ev block
  let some lines := body | throw (.panic "Direct family missing")
  return ⟨lines, sites⟩

def structured (l : Layout) (field : FieldCtx FrR) (cs : ConstraintSystem FrR) :
    Except Fault Families := do
  let ev := Evaluator.new field cs l.frame.meta_ l.frame.data
  let n := l.frame.meta_.protocol.quotient
  let weighted := StructuredFold.weighted l.count false
  let p ← family ev n.permutation (structuredPermutationLoopBlock l.stack weighted n.gates)
  let q ← family ev n.lookup (structuredLookupLoopBlock l.stack weighted (n.gates + n.permutation))
  let t ← family ev n.trash (structuredTrashLoopBlock weighted (n.gates + n.permutation + n.lookup))
  return ⟨p.lines ++ q.lines ++ t.lines, p.sites ++ q.sites ++ t.sites⟩

def renderBlocks (l : Layout) (gs : Gates) (yp dest : Nat) (fs : Families) :
    DirectQuotientRendering :=
  { constants := l.constants
    functions := []
    block := ["{"] ++ (gatePrefix l gs yp).map Write.text ++ fs.lines ++
      [(finalWrite l dest).text, "}"] }

def scratchWords (field : FieldCtx FrR) (cs : ConstraintSystem FrR) (f : Vm.Frame) :
    Except Fault Nat := do
  let perm := if f.meta_.numPermutationZs > 0 then structuredPermutationScratchWords f.meta_ else 0
  let lookup ← if f.meta_.numLookups > 0 then do
    let (n, _) ← (structuredLookupMaxParallel (F := FrR) f.meta_).run
      (Evaluator.new field cs f.meta_ f.data)
    pure (structuredLookupScratchWords n)
    else pure 0
  return max perm lookup

def layoutOf (f : Vm.Frame) (m : VerifierMemoryLayout) (base words : Nat) : Layout :=
  { frame := f
    instancePtr := pn m.instanceEvalMptr
    selector := m.selectorAccMptr
    state := m.quotientTmpMptr
    stack := m.quotientStackMptr
    stackWords := words
    constBase := base
    count := f.meta_.protocol.quotient.total
    columns := sortedNats f.meta_.simpleSelectorCols }

end Midfall.CheckedGenerator.Direct
