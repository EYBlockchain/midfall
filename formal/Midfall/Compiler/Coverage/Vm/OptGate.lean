import Midfall.Compiler.Coverage.Vm.OptInitialize
import Midfall.Compiler.Coverage.Vm.OptDefinitions

/-! The generated gate function computes its polynomial and adds it to exactly the selected bucket with the prescribed challenge power. -/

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

def gateLocals (db : Build) (compact : Bool) : Locals :=
  if compact then [("qc_temp",.lit (word (db.layout.power db.layout.count)))] else []

def gateStore (db : Build) (i : Option Nat) (k : Nat) : Stmt :=
  let dst := num (db.layout.bucket i)
  put dst (Optimized.Emit.plus (load dst) (mul (load (num (db.layout.power k))) (.var "qo_e")))

def gateBody (db : Build) (i : Option Nat) (k : Nat) (e : Expr) : Block :=
  [modulusAt db.layout,letOne "qo_e" e,gateStore db i k]

theorem storeGate (h : Geometry l db B O fs) (hb : Board db xs db.layout.count A)
    (hi : bucket ∈ db.layout.buckets) (hk : k < db.layout.count) (hx : Residue x α)
    (vs : Locals) (sc : Stack) :
    ∃ ys, Board db ys db.layout.count (fun i => A i + credit bucket α k i) ∧
      Exec (context db B) sc ⟨("qo_e",x) :: withPrime vs,xs⟩
        (.stmt (gateStore db bucket k)) ⟨("qo_e",x) :: withPrime vs,ys⟩ 5 := by
  let c := context db B
  let σ : Machine := ⟨("qo_e",x) :: withPrime vs,xs⟩
  have hw := (h.bounds.addresses.bucket hi).2
  have hp := (h.bounds.addresses.power hk).2
  have hh := At.expr (c := c) (sc := sc) (s := σ) (hb.buckets _ hi).read (by omega)
  have hy := At.expr (c := c) (sc := sc) (s := σ) (hb.powers _ hk).read (by omega)
  have hz := Computes.var (c := c) (sc := sc) (s := σ) (i := "qo_e") rfl hx
    (by decide : 1 ≤ 2)
  have hu := hy.computes.mul hz (Eval.var (i := "qo_r") rfl (by decide))
  have hg := (hh.computes.mono (by decide : 2 ≤ 3)).add hu.computes
    (Eval.var (i := "qo_r") rfl (by decide))
  obtain ⟨X,he,hr⟩ := hg.put (by decide) (h.bucket_aligned bucket) hw
  exact ⟨_,hb.add h.supported.1 hi he,hr⟩

theorem gateCalc (h : Geometry l db B O fs) (hb : Board db xs db.layout.count A)
    (hi : bucket ∈ db.layout.buckets) (hk : k < db.layout.count)
    (hd : Derives db compact st d e α) (hn : d ≤ 32768)
    (hf : Helpers db compact st sc) :
    ∃ ys, Board db ys db.layout.count (fun i => A i + credit bucket α k i) ∧
      Exec (context db B) sc ⟨gateLocals db compact,xs⟩
        (.stmt (.block (gateBody db bucket k e))) ⟨gateLocals db compact,ys⟩ 66000 := by
  let stack := gateBody db bucket k e :: sc
  let σ : Machine := ⟨withPrime (gateLocals db compact),xs⟩
  have hm := h.reads hb.internal
  have henv : Environment db compact σ.vars := ⟨rfl,by intro hc; subst compact; rfl⟩
  have hh : Helpers db compact st stack := hf.push rfl
  obtain ⟨x,hx,he⟩ := computes (s := σ) hm henv hh hd
  obtain ⟨ys,hy,hr⟩ := storeGate h hb hi hk he (gateLocals db compact) stack
  have hu := (hm.modulus stack (gateLocals db compact)).cons ((Exec.letVal hx "qo_e").cons hr.single)
  refine ⟨ys,hy,?_⟩
  cases compact <;> exact hu.scope.mono (by omega)

#assert_axioms storeGate [propext, Classical.choice, Quot.sound] native []
#assert_axioms gateCalc [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
