import Midfall.Compiler.Optimized.Views
import Midfall.Compiler.CompactDirect.Generate

/-! Arrange optimized gate functions, preparation of shared views, the
native order of calls, and the three generated argument families inside
one lexical block. A failed allocation rolls back the candidate. In all
cases the final body is subject to the same whole-block validator. -/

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

def reduceSum (b : Build) (opts : Options) (ts : List Formula) : Search Expr :=
  (match byDegree opts ts with
   | some p => convolutionExpr b p
   | none => failure) <|>
  (match dot opts ts with
   | some d => dotExpr b d
   | none => failure)

def optimizedSum (b : Build) (opts : Options) (e : Formula) : Search Expr := do
  guard (opts.products || opts.linear)
  let (head,run) := splitRun opts (sumTerms e)
  let result ← reduceSum b opts run
  match head with
  | [] => pure result
  | x :: xs => return plus (plain b (xs.foldl Direct.Expr.sum x)) result

def asPower (b : Build) (opts : Options) (e : Formula) : Search Expr := do
  guard opts.powers
  let some x := fifthPower e | failure
  modify fun s => {s with stats := {s.stats with powers := s.stats.powers+1}}
  return .call "qo_pow5" [plain b x]

def lower (b : Build) (opts : Options) : Formula → Search Expr
  | .sum x y =>
    optimizedSum b opts (.sum x y) <|> (do return plus (← lower b opts x) (← lower b opts y))
  | .product (.simpleSelector _) y => lower b opts y
  | .product x (.simpleSelector _) => lower b opts x
  | .product x y =>
    asPower b opts (.product x y) <|> (do return mul (← lower b opts x) (← lower b opts y))
  | .negated x => do return neg (← lower b opts x)
  | x => pure (plain b x)

def identityName (j : Nat) : String := s!"qo_identity_{j}"

def identity (b : Build) (opts : Options) (g : Direct.Identity FrR) (j : Nat) : Search Stmt := do
  let dst := num (b.layout.bucket g.1)
  let weight := load (num (b.layout.power (b.layout.count - 1 - j)))
  let e ← lower b opts g.2
  return .funDef (identityName j) [] []
    [modulusAt b.layout,letOne "qo_e" e,put dst (plus (load dst) (mul weight (.var "qo_e")))]

def helpers (b : Build) (stats : Stats) : Block :=
  [zeroWords] ++
  (if 0 < stats.powers then [powerHelper b.layout] else []) ++
  (if 0 < stats.dots then [sumHelper b.layout] else []) ++
  (if 0 < stats.tables then [productHelper b.layout] else [])

/-- The argument-family fragments refer to the surrounding scalar field
modulus. Give it a distinct function-local name when moving them to a
helper. The checker will reject any missed or captured variable. -/
def renameExpr : Nat → Expr → Expr
  | 0,e => e
  | _+1,.var x => if x = "r" then .var "qo_r" else .var x
  | n+1,.call f args => .call f (args.map (renameExpr n))
  | n+1,.builtin op args => .builtin op (args.map (renameExpr n))
  | _,e => e

def rename : Nat → Stmt → Stmt
  | 0,s => s
  | n+1,.block body => .block (body.map (rename n))
  | n+1,.letDecl xs rhs => .letDecl xs (rhs.map (renameExpr n))
  | n+1,.assign xs rhs => .assign xs (renameExpr n rhs)
  | n+1,.exprStmt e => .exprStmt (renameExpr n e)
  | n+1,.cond e body => .cond (renameExpr n e) (body.map (rename n))
  | n+1,.forLoop init e post body =>
    .forLoop (init.map (rename n)) (renameExpr n e) (post.map (rename n)) (body.map (rename n))
  | _,s => s

def argumentDecl (b : Build) (families : Block) : Stmt :=
  .funDef "qo_arguments" [] [] (modulusAt b.layout :: families.map (rename 64))

structure Generated where
  body : Block
  stats : Stats

def generate (b : Build) (opts : Options) (families : Block) : Option Generated := do
  let (defs,draft) ← (b.gs.zipIdx.mapM fun (g,j) => identity b opts g j).run {}
  let calls : Block := (List.range b.gs.length).map fun j => .exprStmt (.call (identityName j) [])
  let body := helpers b draft.stats ++ defs ++ [argumentDecl b families] ++
    setup b ++ draft.prepare ++ calls ++ [.exprStmt (.call "qo_arguments" []), finish b]
  return ⟨body,draft.stats⟩

def translate (b : Build) (cs : Source.Table) (fs : Block) (opts : Options := {}) :
    Option Generated :=
  let families := Direct.Structured.closedFamilies cs fs
  if opts.compact then
    (do
      let g ← CompactDirect.generate b opts (argumentDecl b families)
      guard (0 < g.convolutions)
      return ⟨g.body,g.stats⟩) <|> generate b opts families
  else generate b opts families

def render (b : Build) (generated : Generated) : String :=
  YulSemantics.ppStmts opName 3 (program b generated.body)

end Emit



end Midfall.CheckedGenerator.Optimized

