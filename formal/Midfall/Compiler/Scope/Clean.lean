import Midfall.Compiler.Scope.Read
import Midfall.Lowering.InlineConstants

/-!
Executable lexical validation below the source linker. A region adds
its own functions before the first statement. A sequence extends its
variables only after each declaration. Nested helpers do not inherit
outer variables. Block-depth fuel does not depend on program length.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

/-- Walk through the literal tails of deep Direct sums. Every identifier
past the inliner's substitution depth is checked too. A constant left
as a variable there fails readCheck. This separate operational limit
for literal-only trees covers the largest admitted callback. It does
not raise the constant-substitution depth. -/
abbrev expressionAllowance : Nat := 281474976710656 -- 2^48
def exprCheck := readCheck expressionAllowance

def lineCheck (rec : Ctx → Body → Body → Bool) (γ : Ctx) : S → S → Bool
  | .block a,.block b => rec γ a b
  | .funDef f ps rs a,.funDef g qs ss b =>
      decide (f = g ∧ ps = qs ∧ rs = ss ∧
        γ.inInit = false ∧ γ.functions.lookup f = some (ps.length,rs.length) ∧ γ.Fresh (ps ++ rs)) &&
      rec (γ.fn ps rs) a b
  | .letDecl xs none,.letDecl ys none =>
      decide (xs = ys ∧ xs ≠ [] ∧ γ.Fresh xs)
  | .letDecl xs (some e),.letDecl ys (some t) =>
      decide (xs = ys ∧ xs ≠ [] ∧ γ.Fresh xs) && exprCheck γ xs.length e t
  | .assign xs e,.assign ys t =>
      decide (xs = ys ∧ γ.Targets xs) && exprCheck γ xs.length e t
  | .cond e a,.cond t b => exprCheck γ 1 e t && rec γ a b
  | .switch e cs d,.switch t ds f =>
      exprCheck γ 1 e t && decide (Labels cs d ∧ cs.length = ds.length ∧ d.isSome = f.isSome) &&
      (cs.zip ds).all (fun p => p.1.1 == p.2.1 && rec γ p.1.2 p.2.2) &&
      rec γ (d.getD []) (f.getD [])
  | .forLoop i e p a,.forLoop j t q b =>
      let outer := γ.afterAll i
      decide (prototypes i = []) && rec (γ.loop false true) i j &&
      exprCheck outer 1 e t && rec (outer.loop false) p q && rec (outer.loop true) a b
  | .exprStmt e,.exprStmt t => exprCheck γ 0 e t
  | .break,.break | .continue,.continue => γ.inLoop
  | .leave,.leave => γ.inFun
  | _,_ => false

def spineCheck (rec : Ctx → Body → Body → Bool) : Ctx → Body → Body → Bool
  | _,[],[] => true
  | γ,s::a,t::b => lineCheck rec γ s t && spineCheck rec (γ.after s) a b
  | _,_,_ => false

def regionCheck : Nat → Ctx → Body → Body → Bool
  | 0,_,_,_ => false
  | fuel+1,γ,a,b => decide (γ.Fresh ((prototypes a).map Prod.fst)) &&
      spineCheck (regionCheck fuel) (γ.enter a) a b

def checkRegion (cs : Table) (vars : Names) (raw lowered : Body) : Bool :=
  decide (Constants cs ∧ (vars = [] ∨ vars = ["vk"] ∨ vars = ["quotientEvaluator","vk"])) &&
    regionCheck Inline.inlineFuel (.root cs vars) raw lowered

def checkedInline (cs : Table) (vars : Names) (b : Body) : Bool :=
  let result := Inline.inlineScan Inline.inlineFuel cs [] b
  !result.exhausted && checkRegion cs vars b result.blks

/-- A closed assembly region. -/
def clean (cs : Table) (b : Body) : Bool := checkedInline cs [] b

/-- The assembly region immediately following the Solidity local
`address vk = AUTHORIZED_VK;`. Do not prepend a synthetic let. -/
def main (cs : Table) (b : Body) : Bool := checkedInline cs ["vk"] b

end Midfall.CheckedGenerator.Scope

