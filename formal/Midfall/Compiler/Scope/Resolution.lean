import Midfall.Compiler.Scope.Names

/-!
A static derivation relates the untouched source tree to the actual
assembly tree handed to the Yul semantics. Its only leaf rewrite is
a read of an exact, in-scope contract constant. Arity is contextual,
including multi-results and calls used only for their effects.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

abbrev Cases := List (Literal × Body)

inductive Read (γ : Ctx) : Nat → E → E → Prop
  | literal {l} (ok : LiteralOK l) : Read γ 1 (.lit l) (.lit l)
  | variable {x} (live : x ∈ γ.vars) (absent : γ.constants.lookup x = none) :
      Read γ 1 (.var x) (.var x)
  | constant {x n} (absent : x ∉ γ.vars) (found : γ.constants.lookup x = some n)
      (bounded : n < 2^256) :
      Read γ 1 (.var x) (.lit (.number n))
  | builtin {op es ts k}
      (arity : builtin op = some (es.length,k))
      (size : es.length = ts.length)
      (args : ∀ p ∈ es.zip ts, Read γ 1 p.1 p.2) :
      Read γ k (.builtin op es) (.builtin op ts)
  | call {f es ts k}
      (user : SafeName f)
      (arity : γ.functions.lookup f = some (es.length,k))
      (size : es.length = ts.length)
      (args : ∀ p ∈ es.zip ts, Read γ 1 p.1 p.2) :
      Read γ k (.call f es) (.call f ts)

/-- Case labels are compared by their EVM word values. -/
def Labels (cs : Cases) (d : Option Body) : Prop :=
  (cs ≠ [] ∨ d.isSome = true) ∧ (cs.map (fun a => litValue a.1)).Nodup ∧
    ∀ a ∈ cs, LiteralOK a.1

instance (cs : Cases) (d : Option Body) : Decidable (Labels cs d) := by
  unfold Labels
  infer_instance

mutual
inductive Line : Ctx → S → S → Prop
  | block {γ a b} (region : Region γ a b) : Line γ (.block a) (.block b)
  | function {γ f ps rs a b}
      (allowed : γ.inInit = false)
      (bound : γ.functions.lookup f = some (ps.length,rs.length))
      (fresh : γ.Fresh (ps ++ rs)) (body : Region (γ.fn ps rs) a b) :
      Line γ (.funDef f ps rs a) (.funDef f ps rs b)
  | zero {γ xs} (nonempty : xs ≠ []) (fresh : γ.Fresh xs) :
      Line γ (.letDecl xs none) (.letDecl xs none)
  | init {γ xs e t} (nonempty : xs ≠ []) (fresh : γ.Fresh xs)
      (read : Read γ xs.length e t) :
      Line γ (.letDecl xs (some e)) (.letDecl xs (some t))
  | assign {γ xs e t} (write : γ.Targets xs) (read : Read γ xs.length e t) :
      Line γ (.assign xs e) (.assign xs t)
  | cond {γ e t a b} (read : Read γ 1 e t) (body : Region γ a b) :
      Line γ (.cond e a) (.cond t b)
  | switch {γ e t cs ds d f}
      (read : Read γ 1 e t) (ok : Labels cs d)
      (size : cs.length = ds.length)
      (labels : ∀ p ∈ cs.zip ds, p.1.1 = p.2.1)
      (arms : ∀ p ∈ cs.zip ds, Region γ p.1.2 p.2.2)
      (provided : d.isSome = f.isSome) (alt : Region γ (d.getD []) (f.getD [])) :
      Line γ (.switch e cs d) (.switch t ds f)
  | loop {γ i j e t p q a b}
      (noFunctions : prototypes i = [])
      (start : Region (γ.loop false true) i j)
      (test : Read (γ.afterAll i) 1 e t)
      (post : Region ((γ.afterAll i).loop false) p q)
      (body : Region ((γ.afterAll i).loop true) a b) :
      Line γ (.forLoop i e p a) (.forLoop j t q b)
  | effect {γ e t} (read : Read γ 0 e t) : Line γ (.exprStmt e) (.exprStmt t)
  | exit {γ} (inside : γ.inLoop = true) : Line γ .break .break
  | next {γ} (inside : γ.inLoop = true) : Line γ .continue .continue
  | leave {γ} (inside : γ.inFun = true) : Line γ .leave .leave

inductive Spine : Ctx → Body → Body → Prop
  | nil {γ} : Spine γ [] []
  | cons {γ s t a b} (head : Line γ s t) (tail : Spine (γ.after s) a b) :
      Spine γ (s::a) (t::b)

inductive Region : Ctx → Body → Body → Prop
  | block {γ a b}
      (fresh : γ.Fresh ((prototypes a).map Prod.fst))
      (body : Spine (γ.enter a) a b) : Region γ a b
end

end Midfall.CheckedGenerator.Scope

