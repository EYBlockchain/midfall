import Midfall.Compiler.CompactDirect.Recognize

/-! Read the shared vectors directly. One nested loop evaluates
`∑ i, x[i] * ∑ j, coeff[i+j] * y[j]`; no product table is materialized.
The running pointer left by power generation addresses the prepared
views. Expression helpers return a single word and perform no stores. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.CompactDirect

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open YulSemantics.EVM
open Direct (Build num)
open Optimized


open Optimized.Emit (plus mul load add put letOne assign modulusAt eachWord)

def convolution (l : Direct.Layout) : Stmt :=
  let i : Expr := .var "qc_i"
  let j : Expr := .var "qc_j"
  .funDef "qc_conv" ["qc_coeffs","qc_xs","qc_ys","qc_n"] ["qc_out"]
    [modulusAt l,
     eachWord "qc_i" (.var "qc_n")
       [letOne "qc_x" (load (add (.var "qc_xs") i)),
        letOne "qc_s" (num 0),
        eachWord "qc_j" (.var "qc_n")
          [letOne "qc_k" (load (add (.var "qc_coeffs") (add i j))),
           assign "qc_s" (plus (.var "qc_s")
             (mul (.var "qc_k") (load (add (.var "qc_ys") j))))],
        assign "qc_out" (plus (.var "qc_out") (mul (.var "qc_x") (.var "qc_s")))]]

def setup (b : Build) : Block :=
  let cursor : Expr := .var "qc_base"
  [Emit.clear b.layout.selector b.layout.columns.length,
   put (num b.layout.state) (num 0),
   letOne "qc_base" (num (b.layout.power 0)),
   .block [modulusAt b.layout,letOne "qo_y" (load (num b.yp)),letOne "qo_a" (num 1),
    .forLoop [] (.builtin .lt [cursor,num (b.layout.power b.layout.count)])
      [assign "qc_base" (add cursor (num 32))]
      [put cursor (.var "qo_a"),assign "qo_a" (mul (.var "qo_a") (.var "qo_y"))]]]

def address (b : Build) (p : Nat) : Expr :=
  let base := b.layout.power b.layout.count
  let pointer : Expr := .var "qc_temp"
  if p = base then pointer
  else if p < base then .builtin .sub [pointer,num (base-p)]
  else add pointer (num (p-base))

inductive Action where
  | scalar (e : Formula)
  | matrix (m : Convolution)
  | dot (p : Pattern)

def actions (cat : Catalog) : Nat → List Piece → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,.matrix m :: xs => do return .matrix m :: (← actions cat n xs)
  | n+1,.scalar x :: xs => do
    let ts := .scalar x :: xs
    match cat.patterns.find? (matchesPrefix ts) with
    | some p => return .dot p :: (← actions cat n (ts.drop p.terms.length))
    | none => return .scalar x :: (← actions cat n xs)

abbrev Lower := StateT Emit.Stats Option

def weave (b : Build) (cat : Catalog) (m : Convolution) : Lower Expr := do
  let some coeffs := cat.draft.views.lookup (m.coeffs.map Direct.Expr.constant) | failure
  let some xs := cat.draft.views.lookup (m.xs.map Limb.value) | failure
  let some ys := cat.draft.views.lookup (m.ys.map Limb.value) | failure
  modify fun s => {s with reused := s.reused+3}
  return .call "qc_conv" [address b coeffs,address b xs,address b ys,num (32*m.xs.length)]

def dot (b : Build) (p : Pattern) : Lower Expr := do
  modify fun s => {s with reused := s.reused+2,dots := s.dots+1}
  return .call "qo_sum_exprs" [address b p.coeffs,address b p.values,num (32*p.terms.length)]

def lower (b : Build) (opts : Options) (cat : Catalog) : Nat → Formula → Lower Expr
  | 0,_ => failure
  | n+1,.sum x y => do
    let ts := pieces b opts (.sum x y)
    let some instructions := actions cat ts.length ts | failure
    let terms ← instructions.mapM fun
      | .matrix m => weave b cat m
      | .dot p => dot b p
      | .scalar e => lower b opts cat n e
    match terms with
    | [] => return num 0
    | h :: t => return t.foldl plus h
  | n+1,.product (.simpleSelector _) x
  | n+1,.product x (.simpleSelector _) => lower b opts cat n x
  | n+1,.product x y => do
    if opts.powers then
      if let some z := fifthPower (.product x y) then
        modify fun s => {s with powers := s.powers+1}
        return .call "qo_pow5" [← lower b opts cat n z]
    return mul (← lower b opts cat n x) (← lower b opts cat n y)
  | n+1,.negated x => do
    -- A zero argument produces r. The enclosing modular operation
    -- reduces this representative, including at the root of an identity.
    return .builtin .sub [.var "qo_r",← lower b opts cat n x]
  | _,e => pure (Emit.plain b e)

end Midfall.CheckedGenerator.CompactDirect

