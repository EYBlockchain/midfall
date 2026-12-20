import Midfall.Compiler.Optimized.Recognize

/-! Typed Yul for the optimized Direct emitter. Helper arguments use
memory addresses and byte lengths. The product procedure builds a
convolution in shared scratch and the dot helper works on contiguous
VK constants or materialized scalar vectors. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)


open Direct (Build Layout num)
namespace Emit

def letOne (x : String) (e : Expr) : Stmt := .letDecl [x] (some e)
def assign (x : String) (e : Expr) : Stmt := .assign [x] e
def add (a b : Expr) : Expr := .builtin .add [a,b]
def plus (a b : Expr) : Expr := .builtin .addmod [a,b,.var "qo_r"]
def mul (a b : Expr) : Expr := .builtin .mulmod [a,b,.var "qo_r"]
def neg (a : Expr) : Expr := plus (num 0) (.builtin .sub [.var "qo_r",a])
def load (p : Expr) : Expr := .builtin .mload [p]
def put (p x : Expr) : Stmt := .exprStmt (.builtin .mstore [p,x])
def copy (p q n : Nat) : Stmt := .exprStmt (.builtin .mcopy [num p,num q,num (32*n)])
def clear (p : Nat) (n : Nat) : Stmt :=
  .exprStmt (.call "qo_clear" [num p,num (32*n)])

def eachWord (name : String) (n : Expr) (body : Block) : Stmt :=
  .forLoop [letOne name (num 0)] (.builtin .lt [.var name,n])
    [assign name (add (.var name) (num 32))] body

def modulusAt (l : Direct.Layout) : Stmt := letOne "qo_r" (load (num l.prime))

def zeroWords : Stmt :=
  .funDef "qo_clear" ["qo_dst","qo_n"] []
    [eachWord "qo_i" (.var "qo_n")
      [put (add (.var "qo_dst") (.var "qo_i")) (num 0)]]

def powerHelper (l : Direct.Layout) : Stmt :=
  let x : Expr := .var "qo_x"
  let x₂ : Expr := .var "qo_x2"
  .funDef "qo_pow5" ["qo_x"] ["qo_out"]
    [modulusAt l,letOne "qo_x2" (mul x x),assign "qo_out" (mul x (mul x₂ x₂))]

def sumHelper (l : Direct.Layout) : Stmt :=
  let atI := fun (p : String) => load (add (.var p) (.var "qo_i"))
  .funDef "qo_sum_exprs" ["qo_coeffs","qo_vec","qo_n"] ["qo_out"]
    [modulusAt l,eachWord "qo_i" (.var "qo_n")
      [assign "qo_out" (plus (.var "qo_out") (mul (atI "qo_coeffs") (atI "qo_vec")))]]

def shiftView (l : Direct.Layout) (dst src len : Nat) (shift : Expr) : Stmt :=
  .block [modulusAt l, letOne "qo_shift" shift,
    eachWord "qo_i" (num (32*len))
      [put (add (num dst) (.var "qo_i"))
        (plus (load (add (num src) (.var "qo_i"))) (.var "qo_shift"))]]

def productHelper (l : Direct.Layout) : Stmt :=
  let i : Expr := .var "qo_i"
  let j : Expr := .var "qo_j"
  let p : Expr := .var "qo_cell"
  .funDef "qo_pair_wise_prod" ["qo_dst","qo_xs","qo_ys","qo_nx","qo_ny"] []
    [modulusAt l,
      eachWord "qo_i" (.var "qo_nx")
        [letOne "qo_x" (load (add (.var "qo_xs") i)),
          eachWord "qo_j" (.var "qo_ny")
            [letOne "qo_cell" (add (.var "qo_dst") (add i j)),
             letOne "qo_y" (load (add (.var "qo_ys") j)),
             put p (plus (load p) (mul (.var "qo_x") (.var "qo_y")))]]]

def sumCall (p q n : Nat) : Expr := .call "qo_sum_exprs" [num p,num q,num (32*n)]

def productCall (p x y nx ny : Nat) : Block :=
  [clear p (nx+ny-1),
   .exprStmt (.call "qo_pair_wise_prod" [num p,num x,num y,num (32*nx),num (32*ny)])]

def powers (b : Build) : Stmt :=
  .block [modulusAt b.layout,letOne "qo_y" (load (num b.yp)),letOne "qo_a" (num 1),
    eachWord "qo_i" (num (32*b.layout.count))
      [put (add (num (b.layout.power 0)) (.var "qo_i")) (.var "qo_a"),
       assign "qo_a" (mul (.var "qo_a") (.var "qo_y"))]]

def setup (b : Build) : Block :=
  [clear b.layout.selector b.layout.columns.length, put (num b.layout.state) (num 0), powers b]

def finish (b : Build) : Stmt :=
  .block [modulusAt b.layout,put (num b.dest) (neg (load (num b.layout.state)))]

/-- New coefficients arising from regrouping need not occur in the
original VK pool. Such a coefficient is emitted as a literal. -/
def location (b : Build) : Formula → Option Nat
  | .slot s => b.layout.resolve s
  | .constant x =>
    let cs := Direct.pool b.gs
    if x ∈ cs then some (b.layout.constPtr (cs.idxOf x)) else none
  | _ => none

def plain (b : Build) : Formula → Expr
  | .constant x =>
    match location b (.constant x) with
    | some p => load (num p)
    | none => num x.val
  | .slot s => load (num (b.layout.ptr s))
  | .simpleSelector _ => num 1
  | .sum a c => plus (plain b a) (plain b c)
  | .product a c => mul (plain b a) (plain b c)
  | .negated a => neg (plain b a)

end Emit



end Midfall.CheckedGenerator.Optimized

