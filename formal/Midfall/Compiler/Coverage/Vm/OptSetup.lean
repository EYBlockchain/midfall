import Midfall.Compiler.Coverage.Vm.OptClear

/-! Shared initial state for both optimized emitters. The only live caller local in the compact case is the cursor at the end of the power table. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned.Script

open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR)
open YulSemantics.EVM (U256 Op evm)
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus
  unary binary ternary read arguments plus times effect update popScope restore)
open Direct (num word Build Layout Tree Write)
open Direct.Structured (Bindings Output)
open Formal (form scalar)
open Optimized (Stack run step one evaluate testWord localValue bindOne assignOne discard invoke
  initial outputs find scopeFind)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {c : Optimized.Context} {sc inner : Stack} {s t u v : Machine}
  {d k n p : Nat} {a b e : Expr} {x y z w : Value} {f : Op} {q : U256}
  {i : String} {vs : Locals} {xs ys ws : Cells}
  {j : Stmt} {body pre tail : Block} {code : Code} {r' : Vm.Term}
  {α β γ : Coeff} {B : Bindings} {O : Output} {db : Build} {L : Layout}

open Optimized.Emit (letOne assign load put add mul neg eachWord modulusAt)
open Interpret (nat_word)
variable {j' h : Nat} {X Y : Vm.Term}
open Optimized.Emit (Stats Generated identityName)
variable {compact : Bool} {st : Stats} {g : Generated} {es : List Expr}
  {fs : Block} {fn : String} {ps rs : List String}
open Optimized.Emit (zeroWords powerHelper sumHelper argumentDecl)
open CompactDirect (convolution)
variable {rows : Direct.Gates} {r₀ : Direct.Identity FrR}
variable {as bs ds : List Coeff} {m : Nat}
variable {cp xp yp row col : Nat} {out : Value}
open Direct.Structured (start modified Supported)
open Optimized (context consts Allowed)
variable {l : Vm.Plan} {u₀ : FrR} {bucket bucket' : Option Nat}
open Interpret (Written)
open Vm.Execution (vkBase)
open Direct (pool)
open Syntax.Access (OptimizerInput)
open Vm.Execution (Stream horner nativeRows)
variable {A A' : Option Nat → Coeff} {τ : Stream} {ts : List Vm.Term}

def zeros (db : Build) : Block :=
  [Optimized.Emit.clear db.layout.selector db.layout.columns.length,
   put (num db.layout.state) (num 0)]

theorem Cleared.board (hc : Cleared db xs db.layout.columns.length)
    (h : Geometry l db B O fs) :
    Board db ((db.layout.state,(Value.lit 0).reduce) :: xs) 0 (fun _ => 0) := by
  refine ⟨hc.internal.cons (Layout.bucket_internal (b := none) List.mem_cons_self)
      (by unfold Layout.prime; omega),?_,by intro _ hi; omega⟩
  intro i hi
  cases i with
  | none => exact Written.push zero_term
  | some i =>
    have hh : i ∈ db.layout.columns := by simpa [Layout.buckets] using hi
    have hu := List.idxOf_lt_length_of_mem hh
    have hs := h.image.selectors
    exact (hc.zero _ hu).frame (by omega)

theorem zeroRun (h : Geometry l db B O fs) (hf : Named sc zeroWords) :
    ∃ xs, Board db xs 0 (fun _ => 0) ∧
      Exec (context db B) sc ⟨[],[]⟩ (.stmts (zeros db)) ⟨[],xs⟩ 138 := by
  obtain ⟨xs,hx,hr⟩ := clearCall h hf (context db B)
  have he := Exec.mstore (s := ⟨[],xs⟩) (c := context db B) (sc := sc) le_rfl (Eval.literal 0)
    Interpret.Represents.zero.1 h.aligned h.bounds.addresses.main.2
  exact ⟨_,hx.board h,hr.cons he.single⟩

def readyVars (db : Build) (compact : Bool) (j : Nat) : Locals :=
  if compact then [("qc_base",.lit (word (db.layout.power j)))] else []

def powerVars (db : Build) (compact : Bool) (j : Nat) (y x : Value) : Locals :=
  ("qo_a",x) :: ("qo_y",y) :: withPrime (readyVars db compact j)

def powerMachine (db : Build) (compact : Bool) (j : Nat) (y x : Value)
    (xs : Cells) : Machine :=
  let s : Machine := ⟨powerVars db compact j y x,xs⟩
  if compact then s else cursor "qo_i" j s

def indexName (compact : Bool) := if compact then "qc_base" else "qo_i"

def indexWord (db : Build) (compact : Bool) (j : Nat) : Nat :=
  if compact then db.layout.power j else 32*j

def powerAddr (db : Build) (compact : Bool) : Expr :=
  if compact then .var "qc_base" else add (num (db.layout.power 0)) (.var "qo_i")

def powerBody (db : Build) (compact : Bool) : Block :=
  [put (powerAddr db compact) (.var "qo_a"),
   assign "qo_a" (mul (.var "qo_a") (.var "qo_y"))]

def powerInit (compact : Bool) : Block := if compact then [] else init "qo_i"

def powerTest (db : Build) (compact : Bool) :=
  test (indexName compact) (num (indexWord db compact db.layout.count))

def powerCode (db : Build) (compact : Bool) : Code :=
  .loop (powerTest db compact) (advance (indexName compact)) (powerBody db compact)

def powerSetup (db : Build) (compact : Bool) : Block :=
  [modulusAt db.layout,letOne "qo_y" (load (num db.yp)),letOne "qo_a" (num 1),
    .forLoop (powerInit compact) (powerTest db compact)
      (advance (indexName compact)) (powerBody db compact)]

#assert_axioms Cleared.board [propext, Classical.choice, Quot.sound] native []
#assert_axioms zeroRun [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
