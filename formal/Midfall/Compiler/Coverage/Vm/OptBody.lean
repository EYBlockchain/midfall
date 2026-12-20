import Midfall.Compiler.Coverage.Vm.OptCoverage

/-! Complete symbolic execution of a generated optimized block. The gate and argument phases share the same ordered Horner polynomial and a single write log. -/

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
open Writes (Good Suitable)

open Optimized (matchesAt)
open Optimized.Emit (finish)

def declarations (db : Build) (fs : Block) (compact : Bool) (st : Stats) (es : List Expr) :=
  helpers db compact st ++ definitions db compact es ++ [argumentDecl db fs]

theorem decl_length (h : Geometry l db B O fs)
    (compact : Bool) (st : Stats) (es : List Expr) :
    (declarations db fs compact st es).length ≤ 32773 := by
  have hn := h.bounds.powers
  have hc := h.supported.1.2.2.2.2.1
  have hh : (helpers db compact st).length ≤ 4 := by
    unfold helpers
    split_ifs <;> simp
  simp only [declarations,definitions,List.length_append,List.length_cons,List.length_nil,
    List.length_map,List.length_zipIdx,List.length_zip]
  omega

theorem setup_length (db : Build) (compact : Bool) :
    (setup db compact).length ≤ 4 := by
  cases compact
  · exact (by decide : 3 ≤ 4)
  · exact Nat.le_refl 4

theorem endRun (h : Geometry l db B O fs) (ht : Suitable l B O)
    (he : fs = weighted db O.terms.toList)
    (hf : Named sc (argumentDecl db fs))
    (hb : Board db xs db.layout.count A)
    (hp : post A (extra O.terms.toList) =
      post (fun _ => 0) (nativeRows B.input db.gs O)) (vs : Locals) :
    ∃ ys, Allowed db ys ∧ matchesAt db B O ys = true ∧
      Exec (context db B) sc ⟨vs,xs⟩
        (.stmts [.exprStmt (.call "qo_arguments" []),finish db]) ⟨vs,ys⟩ 33202 := by
  obtain ⟨ys,hy,hr⟩ := argumentCall h hb ht he hf vs
  have hh : post A (extra O.terms.toList) =
      fun i => score i (nativeRows B.input db.gs O) := by
    rw [hp]
    funext i
    rw [post,zero_add]
  rw [hh] at hy
  obtain ⟨zs,ha,hm,hq⟩ := finishRun h hy vs sc
  exact ⟨_,ha,hm,hr.cons hq.single⟩

theorem bodyRun (h : Geometry l db B O fs) (ht : Suitable l B O)
    (he : fs = weighted db O.terms.toList) (ha : Aligned db compact st db.gs es) :
    ∃ ys, Allowed db ys ∧ matchesAt db B O ys = true ∧
      Exec (context db B) [] ⟨[],[]⟩ (.stmt (.block (Tuned.body db fs compact st es)))
        ⟨[],ys⟩ 132000 := by
  let code := Tuned.body db fs compact st es
  let sc := [code]
  have hf : Helpers db compact st sc := helpers_here
  have hd : Exec (context db B) sc ⟨[],[]⟩ (.stmts (declarations db fs compact st es)) ⟨[],[]⟩
      ((declarations db fs compact st es).length+1) := Declarations.run decl
  obtain ⟨xs,hx,hr⟩ := setupRun h hf.clear compact
  obtain ⟨ws,A,hw,hp,hg⟩ := runGates h ha hx
  obtain ⟨ys,hy,hm,htail⟩ := endRun h ht he (arguments_named (compact := compact)
    (st := st) (es := es)) hw hp (readyVars db compact db.layout.count)
  have hc := (((hd.append hr).append hg).append htail).scope
  have hn := h.supported.2.1
  have hu := h.bounds.powers
  have hl := decl_length h compact st es
  have hs := setup_length db compact
  have hh : (calls db compact).length = db.gs.length := by simp [calls]
  have hf : popScope (⟨[],[]⟩ : Machine) ⟨readyVars db compact db.layout.count,ys⟩ =
      ⟨[],ys⟩ := by cases compact <;> rfl
  rw [hf] at hc
  refine ⟨ys,hy,hm,hc.mono ?_⟩
  simp only [List.length_append]
  omega

#assert_axioms decl_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms setup_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms endRun [propext, Classical.choice, Quot.sound] native []
#assert_axioms bodyRun [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
