import Midfall.Compiler.Optimized.Views

/-! Find runs of limb products inside larger sums. In a sparse convolution
the first occurrence of a limb may be in the last row. Recover the limb
order from the concrete layout and check the coefficient of *every* pair,
including omitted pairs. A failed search leaves the scalar terms intact.
All generated choices still go through the complete Direct validator. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.CompactDirect

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open YulSemantics.EVM
open Direct (Build num)
open Optimized


def ordered (b : Build) (xs : List Limb) : List Limb :=
  xs.eraseDups.mergeSort (fun x y => decide (b.layout.ptr x.slot ≤ b.layout.ptr y.slot))

def recognize (b : Build) (opts : Options) (ts : List Formula) : Option Convolution := do
  guard (opts.products && opts.minTerms ≤ ts.length && ts.length ≤ opts.maxTerms)
  let pairs ← ts.mapM pairTerm
  let xs := ordered b (pairs.map PairTerm.x)
  let ys := ordered b (pairs.map PairTerm.y)
  guard (2 ≤ xs.length && xs.length == ys.length && xs.length ≤ opts.maxWidth)
  let coeffs ← (List.range (xs.length+ys.length-1)).mapM fun k => do
    let i := k - (ys.length-1)
    return coefficient pairs (← xs[i]?) (← ys[k-i]?)
  guard (xs.zipIdx.all fun (x,i) => ys.zipIdx.all fun (y,j) =>
    decide (coeffs[i+j]? = some (coefficient pairs x y)))
  return ⟨xs,ys,coeffs⟩

inductive Piece where
  | scalar (e : Formula)
  | matrix (d : Convolution)

def pieces (b : Build) (opts : Options) (e : Formula) : List Piece :=
  let runs := (sumTerms e).splitBy fun x y => (pairTerm x).isSome == (pairTerm y).isSome
  runs.flatMap fun ts =>
    match recognize b opts ts with
    | some d => [.matrix d]
    | none => ts.map Piece.scalar

def depth : Formula → Nat
  | .sum x y | .product x y => max (depth x) (depth y) + 1
  | .negated x => depth x + 1
  | _ => 1

def collect (b : Build) (opts : Options) : Nat → Formula → List Convolution
  | 0,_ => []
  | n+1,.sum x y => (pieces b opts (.sum x y)).flatMap fun
    | .scalar e => collect b opts n e
    | .matrix d => [d]
  | n+1,.product x y => collect b opts n x ++ collect b opts n y
  | n+1,.negated x => collect b opts n x
  | _,_ => []

def candidates (b : Build) (opts : Options) : List Convolution :=
  b.gs.flatMap fun g => collect b opts (depth g.2) g.2

def needed (ms : List Convolution) : List (List Formula) :=
  let coeffs := ms.map fun m => m.coeffs.map Direct.Expr.constant
  let limbs := ms.flatMap fun m => [m.xs.map Limb.value,m.ys.map Limb.value]
  (coeffs ++ limbs).eraseDups

/-- Prefixes of the coefficient vectors also serve as dot products on the
same limbs. A missing degree ends the prefix. Both sides are checked when
matching a candidate summand. -/
structure Pattern where
  terms : List (FrR × Formula)
  coeffs : Nat
  values : Nat

def patterns (opts : Options) (ms : List Convolution) (draft : Emit.Draft) : List Pattern :=
  if !opts.linear then [] else
  let weights := (ms.map fun m => m.coeffs).eraseDups
  let vectors := (ms.flatMap fun m => [m.xs.map Limb.value,m.ys.map Limb.value]).eraseDups
  let pats := weights.flatMap fun cs =>
    vectors.filterMap fun vs => do
      let p ← draft.views.lookup (cs.map Direct.Expr.constant)
      let q ← draft.views.lookup vs
      let ts := (cs.takeWhile (· ≠ 0)).zip vs
      guard (opts.minTerms ≤ ts.length && !ts.isEmpty)
      return Pattern.mk ts p q
  pats.mergeSort (fun x y => decide (y.terms.length ≤ x.terms.length))

def matchesPrefix (ts : List Piece) (p : Pattern) : Bool :=
  (ts.take p.terms.length).map (fun
    | .scalar e => scaled e
    | .matrix _ => none) == p.terms.map some

structure Catalog where
  draft : Emit.Draft
  patterns : List Pattern
  count : Nat

def prepare (b : Build) (opts : Options) : Option Catalog := do
  let ms := candidates b opts
  let (_,draft) ← ((needed ms).mapM (Emit.directView b)).run {}
  return ⟨draft,patterns opts ms draft,ms.length⟩

end Midfall.CheckedGenerator.CompactDirect

