import Midfall.Compiler.Optimized.Helpers

/-! Allocate reusable contiguous views and product tables. Existing
contiguous evaluations and pooled coefficients are read in place.
Non-contiguous vectors use whole-word copy runs and computed entries.
Allocation fails if the existing Direct scratch cannot hold a candidate. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)


open Direct (Build num)
namespace Emit

structure Stats where
  scratch : Nat := 0
  dots : Nat := 0
  tables : Nat := 0
  powers : Nat := 0
  shifted : Nat := 0
  copies : Nat := 0
  reused : Nat := 0
  deriving Repr, DecidableEq

structure Draft where
  stats : Stats := {}
  prepare : Block := []
  views : List (List Formula × Nat) := []
  tables : List ((List Limb × List Limb) × Nat) := []

abbrev Search := StateT Draft Option

def allocate (b : Build) (n : Nat) : Search Nat := do
  let s ← get
  let used := s.stats.scratch
  guard (0 < n && used+n ≤ b.layout.stackWords)
  set {s with stats := {s.stats with scratch := used+n}}
  return b.layout.stack + 32*used

def append (code : Block) : Search Unit :=
  modify fun s => {s with prepare := s.prepare ++ code}

def reused (p : Nat) : Search Nat := do
  modify fun s => {s with stats := {s.stats with reused := s.stats.reused + 1}}
  return p

structure CopyRun where
  dst : Nat
  src : Nat
  words : Nat

structure Packing where
  statements : Block := []
  pending : Option CopyRun := none
  copies : Nat := 0

def Packing.flush (s : Packing) : Packing :=
  match s.pending with
  | none => s
  | some run =>
    if run.words = 1 then
      {s with pending := none, statements := s.statements ++ [put (num run.dst) (load (num run.src))]}
    else
      { pending := none, copies := s.copies+1
        statements := s.statements ++ [copy run.dst run.src run.words] }

def Packing.add (b : Build) (p : Nat) (s : Packing) (x : Formula) : Packing :=
  match location b x with
  | some q =>
    match s.pending with
    | some run =>
      if run.src + 32*run.words = q ∧ run.dst + 32*run.words = p then
        {s with pending := some {run with words := run.words+1}}
      else {s.flush with pending := some ⟨p,q,1⟩}
    | none => {s with pending := some ⟨p,q,1⟩}
  | none =>
    let done := s.flush
    {done with statements := done.statements ++ [put (num p) (plain b x)]}

def pack (b : Build) (p : Nat) (xs : List Formula) : Search Unit := do
  let plan := (xs.zipIdx.foldl (fun s t => Packing.add b (p+32*t.2) s t.1) {}).flush
  modify fun s => {s with stats := {s.stats with copies := s.stats.copies + plan.copies}}
  append [.block (modulusAt b.layout :: plan.statements)]

def contiguous (b : Build) (xs : List Formula) : Option Nat := do
  let p ← location b (← xs.head?)
  guard (xs.zipIdx.all fun (x,i) => decide (location b x = some (p+32*i)))
  return p

def remember (xs : List Formula) (p : Nat) : Search Nat := do
  modify fun s => {s with views := (xs,p) :: s.views}
  return p

def directView (b : Build) (xs : List Formula) : Search Nat := do
  if let some p := (← get).views.lookup xs then reused p
  else if let some p := contiguous b xs then remember xs p
  else
    let p ← allocate b xs.length
    pack b p xs
    remember xs p

def shifted (xs : List Formula) : Option (List Formula × FrR) := do
  let limbs ← xs.mapM limb
  let d := (← limbs.head?).shift
  guard (d ≠ 0 && limbs.all fun x => decide (x.shift = d))
  return (limbs.map (fun x => .slot x.slot),d)

def view (b : Build) (xs : List Formula) : Search Nat := do
  if let some p := (← get).views.lookup xs then reused p
  else if let some (base,d) := shifted xs then
    let src ← directView b base
    let dst ← allocate b xs.length
    append [shiftView b.layout dst src xs.length (plain b (.constant d))]
    modify fun s => {s with stats := {s.stats with shifted := s.stats.shifted+1}}
    remember xs dst
  else directView b xs

def productTable (b : Build) (xs ys : List Limb) : Search Nat := do
  let tables := (← get).tables
  if let some p := tables.lookup (xs,ys) <|> tables.lookup (ys,xs) then reused p
  else
    let x ← view b (xs.map Limb.value)
    let y ← view b (ys.map Limb.value)
    let p ← allocate b (xs.length + ys.length - 1)
    append (productCall p x y xs.length ys.length)
    modify fun s => {s with
      tables := ((xs,ys),p) :: s.tables
      stats := {s.stats with tables := s.stats.tables + 1}}
    return p

def dotExpr (b : Build) (d : Dot) : Search Expr := do
  let coeffs ← view b d.coeffs
  let values ← view b d.values
  modify fun s => {s with stats := {s.stats with dots := s.stats.dots + 1}}
  return sumCall coeffs values d.coeffs.length

def convolutionExpr (b : Build) (d : Convolution) : Search Expr := do
  let coeffs ← view b (d.coeffs.map Direct.Expr.constant)
  let values ← productTable b d.xs d.ys
  modify fun s => {s with stats := {s.stats with dots := s.stats.dots + 1}}
  return sumCall coeffs values d.coeffs.length

end Emit



end Midfall.CheckedGenerator.Optimized

