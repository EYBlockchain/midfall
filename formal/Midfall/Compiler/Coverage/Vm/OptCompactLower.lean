import Midfall.Compiler.Coverage.Vm.OptProgram

/-! A successful compact lowering produces a derivation for the same polynomial and the same depth budget as ordinary lowering. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Optimized
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus)
open Direct (Build Layout num word Slot)
open Direct.Structured (Bindings Output)
open Optimized.Emit (Stats Draft Generated Search)
open Syntax.Access (OptimizerInput)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {b : Build} {k : Bool} {opts : Options} {fs : Block} {cs : Source.Table}
  {st : Stats} {g : Generated} {d n i j p q : Nat} {e x y : Expr}
  {es : List Expr} {z : Formula} {s t u : Draft}

open Formal (form scalar)

variable {a a' : Coeff} {z₁ z₂ : Formula} {xs ys ts : List Formula}
  {l : Slot} {v : FrR}

open Qvm (nodes)

open CompactDirect (ordered)
variable {L R : Limb} {P : PairTerm} {ps : List PairTerm}
  {ls rs : List Limb} {m : Convolution}

open CompactDirect (Piece pieces collect candidates Pattern Catalog Action actions)
variable {us vs ws : List Piece} {cat : Catalog} {pat : Pattern}

variable {as : List Action} {act : Action} {st' st₁ st₂ : Stats}

open CompactDirect (Lower)

theorem Prepared.lower (h : Prepared b cat) (ho : options opts) (n : Nat) :
    Lowered b opts cat n := by
  induction n with
  | zero =>
    intro z st st' e _ hr
    rw [CompactDirect.lower.eq_1] at hr
    contradiction
  | succ n ih =>
    intro z st st' e hz hr
    cases z with
    | sum x y =>
      rw [CompactDirect.lower.eq_2] at hr
      split at hr
      · rename_i as ha
        obtain ⟨es,t,ht,hr⟩ := bindRun hr
        have hh := h.sum (n := n) ho ih hz ha (es := es) (st := st) (st' := t) ht
        cases es <;> obtain ⟨rfl,rfl⟩ := pureRun hr <;> exact hh
      · contradiction
    | negated z =>
      rw [CompactDirect.lower.eq_6] at hr
      obtain ⟨x,t,hx,hr⟩ := bindRun hr
      obtain ⟨rfl,rfl⟩ := pureRun hr
      obtain ⟨hp,hd,he⟩ := ih (z := z) hz hx
      refine ⟨hp,hd,?_⟩
      rw [nodes,value,Nat.add_comm]
      exact .sub he
    | product x y =>
      obtain ⟨hg₁,hg₂⟩ := genuine.product.mp hz
      by_cases hx : ∃ c, x = .simpleSelector c
      · obtain ⟨c,rfl⟩ := hx
        rw [CompactDirect.lower.eq_3] at hr
        obtain ⟨hp,hd,he⟩ := ih hg₂ hr
        refine ⟨hp,hd,?_⟩
        rw [nodes,value,value,one_mul]
        exact he.mono (by omega)
      have hx' : ∀ c, x = .simpleSelector c → False := fun c h => hx ⟨c,h⟩
      by_cases hy : ∃ c, y = .simpleSelector c
      · obtain ⟨c,rfl⟩ := hy
        rw [CompactDirect.lower.eq_4 _ _ _ _ _ _ hx'] at hr
        obtain ⟨hp,hd,he⟩ := ih hg₁ hr
        refine ⟨hp,hd,?_⟩
        rw [nodes,value,value,mul_one]
        exact he.mono (by omega)
      have hy' : ∀ c, y = .simpleSelector c → False := fun c h => hy ⟨c,h⟩
      rw [CompactDirect.lower.eq_5 _ _ _ _ _ _ hx' hy'] at hr
      split at hr <;> try split at hr
      · rename_i z hq
        obtain ⟨hg,hn,he⟩ := fifth_ok hz hq
        rw [StateT.run_bind,StateT.run_modify,pure_bind] at hr
        obtain ⟨x,t,hx,hr⟩ := bindRun hr
        obtain ⟨rfl,rfl⟩ := pureRun hr
        obtain ⟨hp,hd,hy⟩ := ih hg hx
        refine ⟨(Nat.le_succ _).trans hp,hd,?_⟩
        rw [he]
        exact .mono (.power (lt_of_lt_of_le (Nat.succ_pos _) hp) hy) hn
      all_goals
        obtain ⟨e₁,t₁,h₁,hr⟩ := bindRun hr
        obtain ⟨e₂,t₂,h₂,hr⟩ := bindRun hr
        obtain ⟨rfl,rfl⟩ := pureRun hr
        obtain ⟨hp₁,hd₁,he₁⟩ := ih hg₁ h₁
        obtain ⟨hp₂,hd₂,he₂⟩ := ih hg₂ h₂
        refine ⟨hp₁.trans hp₂,hd₁.trans hd₂,?_⟩
        rw [nodes,value,add_assoc,Nat.add_comm 1]
        exact .mul ((he₁.extend hp₂ hd₂).mono (by omega)) (he₂.mono (by omega))
    | constant | simpleSelector | slot =>
      rw [CompactDirect.lower.eq_def] at hr
      obtain ⟨rfl,rfl⟩ := pureRun hr
      exact ⟨le_rfl,le_rfl,plain hz⟩

#assert_axioms Prepared.lower [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
