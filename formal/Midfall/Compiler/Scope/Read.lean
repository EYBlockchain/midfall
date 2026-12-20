import Midfall.Compiler.Scope.Resolution

/-! A total, bounded expression checker. A mismatched tree, a wrong
number of expected values, or exhausted fuel returns false. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

variable {γ : Ctx} {k fuel : Nat} {e t : E} {s u : S} {a b : Body}

def readCheck : Nat → Ctx → Nat → E → E → Bool
  | 0,_,_,_,_ => false
  | _+1,_,k,.lit l,.lit r => decide (k = 1 ∧ l = r ∧ LiteralOK l)
  | _+1,γ,k,.var x,.var y =>
      decide (k = 1 ∧ x = y ∧ x ∈ γ.vars ∧ γ.constants.lookup x = none)
  | _+1,γ,k,.var x,.lit (.number n) =>
      decide (k = 1 ∧ x ∉ γ.vars ∧ γ.constants.lookup x = some n ∧ n < 2^256)
  | n+1,γ,k,.builtin op es,.builtin op' ts =>
      decide (op = op' ∧ Scope.builtin op = some (es.length,k) ∧ es.length = ts.length) &&
      (es.zip ts).all (fun p => readCheck n γ 1 p.1 p.2)
  | n+1,γ,k,.call f es,.call g ts =>
      decide (f = g ∧ SafeName f ∧ γ.functions.lookup f = some (es.length,k) ∧
        es.length = ts.length) &&
      (es.zip ts).all (fun p => readCheck n γ 1 p.1 p.2)
  | _+1,_,_,_,_ => false

theorem read_sound (ok : readCheck fuel γ k e t = true) : Read γ k e t := by
  induction fuel generalizing e t k with
  | zero => cases ok
  | succ fuel ih =>
    cases e <;> cases t <;>
      (try simp only [readCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok)
    case lit.lit => obtain ⟨rfl,rfl,h⟩ := ok; exact .literal h
    case var.var => obtain ⟨rfl,rfl,h,hc⟩ := ok; exact .variable h hc
    case var.lit l =>
      cases l <;> simp only [readCheck,decide_eq_true_eq] at ok
      case number =>
        obtain ⟨rfl,h,hc,hb⟩ := ok
        exact .constant h hc hb
      all_goals contradiction
    case builtin.builtin =>
      obtain ⟨⟨rfl,ha,hl⟩,hk⟩ := ok
      exact .builtin ha hl fun p hp => ih (hk p hp)
    case call.call =>
      obtain ⟨⟨rfl,h,ha,hl⟩,hk⟩ := ok
      exact .call h ha hl fun p hp => ih (hk p hp)
    all_goals contradiction

theorem Read.arity {m : Nat} {u : E} (h : Read γ k e t) (g : Read γ m e u) :
    k = m := by
  cases h <;> cases g <;> try rfl
  all_goals simp_all

theorem Read.effect {e t : E} (h : Read γ 0 e t) :
    (∃ op xs, e = .builtin op xs ∧ Scope.builtin op = some (xs.length,0)) ∨
    (∃ f xs, e = .call f xs ∧ γ.functions.lookup f = some (xs.length,0)) := by
  cases h with
  | builtin hr _ _ => exact Or.inl ⟨_,_,rfl,hr⟩
  | call _ hr _ _ => exact Or.inr ⟨_,_,rfl,hr⟩

#assert_axioms read_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Read.arity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Read.effect [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

