import Midfall.Compiler.Coverage.Vm.DirectDot

/-! The compact convolution inner loop computes only with words in the supplied coefficient and vector windows. -/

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
  {r z : Nat}

def outerVars (p q r n : Nat) (v : Value) (i : Nat) : Vars :=
  [("qo_r",v),("qc_coeffs",.number (word p)),("qc_xs",.number (word q)),
    ("qc_ys",.number (word r)),("qc_n",.number (word (32*n))),("qc_out",total i)]

def innerVars (p q r n : Nat) (v u : Value) (i j : Nat) : Vars :=
  ("qc_s",total j) :: ("qc_x",u) :: index "qc_i" i (outerVars p q r n v i)

def innerStep : Body :=
  [letOne "qc_k" (load (add (.var "qc_coeffs") (add (.var "qc_i") (.var "qc_j")))),
   assign "qc_s" (plus (.var "qc_s")
     (mul (.var "qc_k") (load (add (.var "qc_ys") (.var "qc_j")))))]

def outerStep : Body :=
  [letOne "qc_x" (load (add (.var "qc_xs") (.var "qc_i"))),
   letOne "qc_s" (num 0),
   eachWord "qc_j" (.var "qc_n") innerStep,
   assign "qc_out" (plus (.var "qc_out") (mul (.var "qc_x") (.var "qc_s")))]

theorem matrix_read (hp : Room (p+32*(i+j))) :
    Atom key boundary fs (index "qc_j" j (innerVars p q r n v u i j)) h
      (load (add (.var "qc_coeffs") (add (.var "qc_i") (.var "qc_j"))))
      (Permissions.read key h (p+32*(i+j))) 12 := by
  rw [Nat.mul_add] at hp ⊢
  apply Atom.wordLoad (n := 7) _ hp.1 hp.2 (by decide) (by decide)
  exact Atom.plus (n := 4) (.var rfl (by decide))
    (Atom.plus (n := 1) (.var rfl le_rfl) (.var rfl le_rfl) le_rfl le_rfl)
    (by decide) le_rfl

theorem inner_step (hp : Room (p+32*(i+j))) (hr : Room (r+32*j)) :
    Exec key boundary fs (index "qc_j" j (innerVars p q r n v u i j)) h (.block innerStep)
      (Exact (index "qc_j" j (innerVars p q r n v u i (j+1))) h) 32 := by
  let val := Permissions.read key h (p+32*(i+j))
  apply Exec.block (after := Exact (("qc_k",val) ::
    index "qc_j" j (innerVars p q r n v u i (j+1))) h)
  · apply Exec.thenExact (Exec.introOne ((matrix_read hp).cost (by decide)))
    apply Exec.one _ (by decide)
    apply Exec.assign (p := fun vs k => vs = [.unknown] ∧ k = h)
    · exact addmod (n := 12) (v := v)
        (Atom.var (x := "qc_s") (v := total j) rfl (by decide)).free
        (mulmod (n := 6) (v := v) (Atom.var (x := "qc_k") (v := val) rfl (by decide)).free
          (index_read (x := "qc_ys") (y := "qc_j") hr rfl rfl le_rfl).free
          rfl (by decide) (by decide)).free rfl (by decide) (by decide)
    · rintro _ _ ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem inner_loop (hn : n ≤ 32)
    (hr : ∀ j, j < n → Room (p+32*(i+j)) ∧ Room (r+32*j)) :
    Exec key boundary fs (innerVars p q r n v u i 0) h
      (eachWord "qc_j" (.var "qc_n") innerStep) (Exact (innerVars p q r n v u i n) h)
      (32+n+2) := by
  apply each_word (P := fun j => Exact (innerVars p q r n v u i j) h) (n := n)
    (by omega) ⟨rfl,rfl⟩ (by decide)
  · rintro j _ _ _ ⟨rfl,rfl⟩
    exact .var rfl (by decide)
  · rintro j hj _ _ ⟨rfl,rfl⟩
    exact (inner_step (hr j hj).1 (hr j hj).2).weaken
      (fun _ _ h' => ⟨_,h'.1,rfl,h'.2⟩) le_rfl
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

#assert_axioms matrix_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms inner_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms inner_loop [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
