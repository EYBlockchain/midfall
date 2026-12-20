import Midfall.Compiler.CompactDirect.Lower

/-! Compact candidates for the structured argument families. Share literals
already present in the fixed verifier-key pool, compute a product together
with its derivative in a single pass, and share a lookup compression with a
scaled copy. The whole emitted program is checked against the unchanged
native formulas by `Optimized.verify`. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.CompactDirect

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open YulSemantics.EVM
open Direct (Build num)
open Optimized


open Optimized.Emit (plus mul load add put letOne assign)

namespace Families

/-- One step of a Horner chain. The optional factor multiplies the
loaded word, independent of the challenge. -/
structure Step where
  ptr : Nat
  previous : Expr
  output : String
  factor : Option String
  rest : Block

def next : Block → Option Step
  | .letDecl [x] (some (.builtin .mload [.lit (.number p)])) ::
    .letDecl [y] (some (.builtin .mulmod [.var scale,.var a,.var "qo_r"])) ::
    .letDecl [z] (some (.builtin .addmod
      [.builtin .mulmod [prev,.var "q_lookup_theta",.var "qo_r"],.var w,.var "qo_r"])) :: rest =>
      if a = x ∧ w = y then some ⟨p,prev,z,some scale,rest⟩ else none
  | .letDecl [x] (some (.builtin .mload [.lit (.number p)])) ::
    .letDecl [z] (some (.builtin .addmod
      [.builtin .mulmod [prev,.var "q_lookup_theta",.var "qo_r"],.var w,.var "qo_r"])) :: rest =>
      if w = x then some ⟨p,prev,z,none,rest⟩ else none
  | _ => none

structure Chain where
  before : Block
  inputs : List Nat
  output : String
  factor : Option String
  rest : Block

def extend : Nat → Chain → Chain
  | 0,c => c
  | n+1,c =>
    match next c.rest with
    | some a =>
      if a.factor = c.factor ∧ YulSemantics.SyntaxEq.exprBeq a.previous (.var c.output) then
        extend n {c with inputs := c.inputs ++ [a.ptr], output := a.output, rest := a.rest}
      else c
    | none => c

def chain (code : Block) : Option Chain := do
  let k ← (List.range code.length).find? fun i =>
    match next (code.drop i) with
    | some a => YulSemantics.SyntaxEq.exprBeq a.previous (num 0)
    | none => false
  let a ← next (code.drop k)
  return extend a.rest.length ⟨code.take k,[a.ptr],a.output,a.factor,a.rest⟩

/-- Factor a common scalar out of the second compression, keeping the
original declaration of its result in scope for the remaining code. -/
def share (first second : Block) : Option Stmt := do
  let a ← chain first
  let b ← chain second
  let some scale := b.factor | none
  guard (a.factor.isNone && 4 ≤ a.inputs.length && a.inputs == b.inputs)
  let save := assign "qc_shared" (.var a.output)
  let use := letOne b.output (mul (.var scale) (.var "qc_shared"))
  return .block [letOne "qc_shared" (num 0),.block (first ++ [save]),
    .block (b.before ++ [use] ++ b.rest)]

def shared (body : Block) : Block :=
  match body.reverse with
  | .block second :: .block first :: rest =>
    match share first second with
    | some s => rest.reverse ++ [s]
    | none => body
  | _ => body

/-- At a new factor f, update D := D*f+P and then P := P*f.
This also handles zero factors without inversion. -/
def derivative (n : Nat) : Block :=
  let i : Expr := .var "q_lookup_prod_i"
  let x := load (add (.var "q_lookup_f") (.builtin .shl [num 5,i]))
  let f : Expr := .var "qc_f"
  let p : Expr := .var "q_lookup_product"
  [letOne "q_lookup_sum" (num 0), letOne "q_lookup_product" (num 1),
   .forLoop [letOne "q_lookup_prod_i" (num 0)] (.builtin .lt [i,num n])
      [assign "q_lookup_prod_i" (add i (num 1))]
      [letOne "qc_f" x,
       assign "q_lookup_sum" (plus (mul (.var "q_lookup_sum") f) p),
       assign "q_lookup_product" (mul p f)]]

/-- The exact prefix/suffix expansion emitted by the structured argument
generator, after contract constants and the field variable are resolved. -/
def expansion (n : Nat) : Block :=
  let offset := fun (name index : String) =>
    add (.var name) (.builtin .shl [num 5,.var index])
  let prev : Expr → Expr := fun x => .builtin .sub [x,num 1]
  let loop := fun (i : String) (start : Nat) (body : Block) =>
    YulSemantics.Stmt.forLoop [letOne i (num start)] (.builtin .lt [.var i,num n])
      [assign i (add (.var i) (num 1))] body
  let suffixPtr : Expr := .var "q_lookup_suf_i"
  [letOne "q_lookup_product" (num 1),
   loop "q_lookup_prod_i" 0
     [assign "q_lookup_product" (mul (.var "q_lookup_product")
       (load (offset "q_lookup_f" "q_lookup_prod_i")))],
   put (.var "q_lookup_prefix") (num 1),
   loop "q_lookup_pref_i" 1
     [letOne "q_lookup_pref_prev" (prev (.var "q_lookup_pref_i")),
      put (offset "q_lookup_prefix" "q_lookup_pref_i")
        (mul (load (offset "q_lookup_prefix" "q_lookup_pref_prev"))
             (load (offset "q_lookup_f" "q_lookup_pref_prev")))],
   put (add (.var "q_lookup_suffix") (num ((n-1)*32))) (num 1),
   .forLoop [letOne "q_lookup_suf_i" (prev (num n))] (.builtin .gt [suffixPtr,num 0])
     [assign "q_lookup_suf_i" (prev suffixPtr)]
     [letOne "q_lookup_suf_prev" (prev suffixPtr),
      put (offset "q_lookup_suffix" "q_lookup_suf_prev")
        (mul (load (offset "q_lookup_suffix" "q_lookup_suf_i"))
             (load (offset "q_lookup_f" "q_lookup_suf_i")))],
   letOne "q_lookup_sum" (num 0),
   loop "q_lookup_sum_i" 0
     [assign "q_lookup_sum" (plus (.var "q_lookup_sum")
       (mul (load (offset "q_lookup_prefix" "q_lookup_sum_i"))
            (load (offset "q_lookup_suffix" "q_lookup_sum_i"))))]]

def parallel (body : Block) : Block :=
  let (prior,tail) := body.span fun
    | .letDecl ["q_lookup_product"] _ => false
    | _ => true
  match tail with
  | _ :: .forLoop _ (.builtin .lt [_,.lit (.number n)]) _ _ :: _ =>
    let original := expansion n
    if 1 < n ∧ YulSemantics.SyntaxEq.stmtsBeq (tail.take original.length) original then
      prior ++ derivative n ++ tail.drop original.length
    else body
  | _ => body

def literals (b : Build) : List (Nat × Nat) :=
  (Direct.pool b.gs).zipIdx.filterMap fun (x,i) =>
    if 2^64 ≤ x.val then some (x.val,b.layout.constPtr i) else none

def rewrite (pool : List (Nat × Nat)) : Nat → Stmt → Stmt
  | n+1,.block body => .block (shared (parallel (body.map (rewrite pool n))))
  | n+1,.funDef name params returns body =>
      .funDef name params returns (body.map (rewrite pool n))
  | _,.letDecl [x] (some (.lit (.number a))) =>
    match pool.lookup a with
    | some p => letOne x (load (num p))
    | none => letOne x (num a)
  | _,s => s

def compact (b : Build) (arguments : Stmt) : Stmt :=
  rewrite (literals b) 64 arguments

end Families

end Midfall.CheckedGenerator.CompactDirect

