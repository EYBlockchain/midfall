import Midfall.Compiler.Coverage.Vm.DirectPower

/-! The dot helper is pure in the permission semantics and reads exactly the bounded indexed words. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Permission.DirectPass

open Midfall Midfall.Yul Midfall.Assumptions Midfall.Lowering
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num Tree Write Build Layout)
open Direct.Structured (Bindings Output asTree)
open Vm.Execution (vkBase)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {B : Bindings} {O : Output} {db : Build}
  {i j d p q n m : Nat} {xs ys zs : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {s : S} {e a c : E} {t : Tree} {w : Write} {ws : List Write}
  {x : String} {post : Vars → Heap → Prop} {term : Vm.Term}
open Optimized.Emit (Stats Generated letOne assign plus mul load put add modulusAt eachWord)
variable {compact : Bool} {st : Stats} {g : Generated} {es : List E} {family : Body}
  {decl : Decider.Routine.Template} {fn : String} {ps rs : List String}
  {row : Direct.Identity FrR} {rows : Direct.Gates} {label : Option Nat}
  {a₁ a₂ a₃ a₄ : E} {v₁ v₂ v₃ : Value} {off : Nat}
  {args : List E} {ws' : Values} {t₀ : Nat}

def total (i : Nat) : Value := if i = 0 then .number 0 else .unknown

def dotVars (p q n : Nat) (r : Value) (i : Nat) : Vars :=
  [("qo_r",r),("qo_coeffs",.number (word p)),("qo_vec",.number (word q)),
    ("qo_n",.number (word (32*n))),("qo_out",total i)]

def dotStep : Body :=
  [assign "qo_out" (plus (.var "qo_out")
    (mul (load (add (.var "qo_coeffs") (.var "qo_i")))
      (load (add (.var "qo_vec") (.var "qo_i")))))]

theorem dot_step (hp : Room (p+32*i)) (hq : Room (q+32*i)) :
    Exec key boundary fs (index "qo_i" i (dotVars p q n v i)) h (.block dotStep)
      (Exact (index "qo_i" i (dotVars p q n v (i+1))) h) 32 := by
  apply Exec.block (after := Exact (index "qo_i" i (dotVars p q n v (i+1))) h)
  · apply Exec.one _ (by decide)
    apply Exec.assign (p := fun vs k => vs = [.unknown] ∧ k = h)
    · exact addmod (n := 12) (v := v)
        (Atom.var (x := "qo_out") (v := total i) rfl (by decide)).free
        (mulmod (n := 6) (v := v)
          (index_read (x := "qo_coeffs") (y := "qo_i") hp rfl rfl le_rfl).free
          (index_read (x := "qo_vec") (y := "qo_i") hq rfl rfl le_rfl).free
          rfl (by decide) (by decide)).free rfl (by decide) (by decide)
    · rintro _ _ ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem dot_loop (hn : n ≤ 256)
    (hr : ∀ i, i < n → Room (p+32*i) ∧ Room (q+32*i)) :
    Exec key boundary fs (dotVars p q n v 0) h
      (eachWord "qo_i" (.var "qo_n") dotStep) (Exact (dotVars p q n v n) h) (32+n+2) := by
  apply each_word (P := fun i => Exact (dotVars p q n v i) h) (n := n)
    (by omega) ⟨rfl,rfl⟩ (by decide)
  · rintro i _ _ _ ⟨rfl,rfl⟩
    exact Atom.var rfl (by decide)
  · rintro i hi _ _ ⟨rfl,rfl⟩
    exact (dot_step (hr i hi).1 (hr i hi).2).weaken
      (fun _ _ h' => ⟨_,h'.1,rfl,h'.2⟩) le_rfl
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem Book.sum (hb : Book db compact st fs parent) (hg : Placement db) (hd : 0 < st.dots)
    (hp : 0 < n) (hn : n ≤ 256) (hr : ∀ i, i < n → Room (p+32*i) ∧ Room (q+32*i)) :
    PureCall key fs h "qo_sum_exprs"
      [.number (word p),.number (word q),.number (word (32*n))] .unknown 320 := by
  apply Located.pure (ys := dotVars p q n (rvalue db key h) n) (hb.dot hd)
  · apply Exec.thenExact (r_init hg (by decide))
    apply Exec.one _ (by decide)
    exact (dot_loop (v := rvalue db key h) hn hr).cost (by omega)
  · cases n with
    | zero => omega
    | succ => rfl

#assert_axioms dot_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms dot_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.sum [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
