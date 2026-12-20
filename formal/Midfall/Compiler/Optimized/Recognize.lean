import Midfall.Compiler.Optimized.Execution

/-! Optional optimization search for Direct expressions. Candidates
are never used as proof premises. Their emitted code must still pass
the same translation validator on the entire native row stream. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)

open Direct (Build Layout Gates Write heap word prime_internal)
open Direct.Structured (Bindings Output Supported Setup Changes modified one_change
  extend extend_eval start covered equivalent equivalent_sound rows Delivered Matches)
open Vm.Execution (nativeRows specialize horner)

open Direct (Slot Identity)
abbrev Formula := Direct.Expr FrR


structure Options where
  powers : Bool := true
  linear : Bool := true
  products : Bool := true
  minTerms : Nat := 3
  maxTerms : Nat := 256
  maxWidth : Nat := 32
  /-- Prefer matrix loops over materialized product tables when shared
  coefficient and limb vectors fit the Direct scratch region. -/
  compact : Bool := false
  deriving Repr, DecidableEq

def sumTerms : Formula → List Formula
  | .sum x y => sumTerms x ++ sumTerms y
  | .constant c => if c = 0 then [] else [.constant c]
  | x => [x]

def factors : Formula → FrR × List Formula
  | .product x y =>
    let (a,xs) := factors x
    let (b,ys) := factors y
    (a*b, xs ++ ys)
  | .negated x =>
    let (a,xs) := factors x
    (-a,xs)
  | .simpleSelector _ => (1,[])
  | .constant c => (c,[])
  | x => (1,[x])

def productOf : List Formula → Formula
  | [] => .constant 1
  | x :: xs => xs.foldl Direct.Expr.product x

def fifthPower (e : Formula) : Option Formula :=
  let (c,fs) := factors e
  match fs with
  | [a,b,x,y,z] => if c = 1 ∧ a = b ∧ b = x ∧ x = y ∧ y = z then some a else none
  | _ => none

structure Limb where
  slot : Slot
  shift : FrR
  deriving DecidableEq

def Limb.value (x : Limb) : Formula :=
  if x.shift = 0 then .slot x.slot else .sum (.slot x.slot) (.constant x.shift)

def limb : Formula → Option Limb
  | .slot s => some ⟨s,0⟩
  | .sum (.slot s) (.constant d)
  | .sum (.constant d) (.slot s) => some ⟨s,d⟩
  | .sum (.slot s) (.negated (.constant d))
  | .sum (.negated (.constant d)) (.slot s) => some ⟨s,-d⟩
  | _ => none

structure PairTerm where
  x : Limb
  y : Limb
  coeff : FrR

def pairTerm (e : Formula) : Option PairTerm := do
  let (c,[a,b]) := factors e | none
  return ⟨← limb a, ← limb b, c⟩

structure Convolution where
  xs : List Limb
  ys : List Limb
  coeffs : List FrR

def coefficient (ts : List PairTerm) (x y : Limb) : FrR :=
  ts.foldl (fun s t => if t.x = x ∧ t.y = y then s + t.coeff else s) 0

/-- Reconstitute a coefficient for every degree. An omitted pair is a
zero entry, so all other pairs of that degree must also have coefficient
zero. A square in which x and y are the same view needs no special rule. -/
def byDegree (opts : Options) (ts : List Formula) : Option Convolution := do
  guard (opts.products && opts.minTerms ≤ ts.length && ts.length ≤ opts.maxTerms)
  let pairs ← ts.mapM pairTerm
  let xs := (pairs.map PairTerm.x).eraseDups
  let ys := (pairs.map PairTerm.y).eraseDups
  guard (2 ≤ xs.length && 2 ≤ ys.length &&
    xs.length ≤ opts.maxWidth && ys.length ≤ opts.maxWidth)
  let cs ← (List.range (xs.length + ys.length - 1)).mapM fun k => do
    let i := k - (ys.length - 1)
    return coefficient pairs (← xs[i]?) (← ys[k-i]?)
  guard (xs.zipIdx.all fun (x,i) => ys.zipIdx.all fun (y,j) =>
    decide (cs[i+j]? = some (coefficient pairs x y)))
  return ⟨xs,ys,cs⟩

structure Dot where
  coeffs : List Formula
  values : List Formula

def scaled (e : Formula) : Option (FrR × Formula) := do
  let (c,fs) := factors e
  guard (!fs.isEmpty)
  return (c,productOf fs)

def dynamicTerm (e : Formula) : Option (Formula × Formula) := do
  let (c,a :: b :: xs) := factors e | none
  let left := if c = 1 then a else .product (.constant c) a
  return (left,productOf (b :: xs))

/-- Recognize weighted sums first. For unweighted products the left
vector may consist of actual runtime evaluations. -/
def dot (opts : Options) (ts : List Formula) : Option Dot := do
  guard (opts.linear && opts.minTerms ≤ ts.length && ts.length ≤ opts.maxTerms)
  let parts ← ts.mapM scaled
  if parts.any (fun p => decide (p.1 ≠ 1 ∧ p.1 ≠ -1)) then
    return ⟨parts.map fun p => .constant p.1, parts.map Prod.snd⟩
  else
    let xy ← ts.mapM dynamicTerm
    return ⟨xy.map Prod.fst, xy.map Prod.snd⟩

def weighted (e : Formula) : Bool :=
  let (c,fs) := factors e
  !fs.isEmpty && decide (c ≠ 1 ∧ c ≠ -1)

/-- Pull a consecutive weighted tail out of a larger sum. This exposes
shared vectors across several foreign-field or concrete gate equations. -/
def splitRun (opts : Options) (ts : List Formula) : List Formula × List Formula :=
  let xs := ts.reverse.takeWhile weighted
  if opts.minTerms ≤ xs.length then (ts.take (ts.length - xs.length),xs.reverse)
  else ([],ts)



end Midfall.CheckedGenerator.Optimized

