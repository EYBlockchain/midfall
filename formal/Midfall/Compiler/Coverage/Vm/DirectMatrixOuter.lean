import Midfall.Compiler.Coverage.Vm.DirectMatrix

/-! The full compact convolution uses its declared helper, returns one abstract field element and leaves memory unchanged. -/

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

theorem outer_step (hn : n ≤ 32) (hq : Room (q+32*i))
    (hr : ∀ j, j < n → Room (p+32*(i+j)) ∧ Room (r+32*j)) :
    Exec key boundary fs (index "qc_i" i (outerVars p q r n v i)) h (.block outerStep)
      (Exact (index "qc_i" i (outerVars p q r n v (i+1))) h) 96 := by
  let val := Permissions.read key h (q+32*i)
  apply Exec.block (after := Exact (("qc_s",total n) :: ("qc_x",val) ::
    index "qc_i" i (outerVars p q r n v (i+1))) h)
  · apply Exec.thenExact (Exec.introOne
      (index_read (x := "qc_xs") (y := "qc_i") hq rfl rfl (by decide)))
    apply Exec.thenExact (Exec.introOne (Atom.num _ (by decide)))
    apply Exec.thenExact ((inner_loop (v := v) (u := val) hn hr).cost (by omega))
    apply Exec.one _ (by decide)
    apply Exec.assign (p := fun vs k => vs = [.unknown] ∧ k = h)
    · exact addmod (n := 12) (v := v)
        (Atom.var (x := "qc_out") (v := total i) rfl (by decide)).free
        (mulmod (n := 6) (v := v) (Atom.var (x := "qc_x") (v := val) rfl (by decide)).free
          (Atom.var (x := "qc_s") (v := total n) rfl (by decide)).free
          rfl (by decide) (by decide)).free rfl (by decide) (by decide)
    · rintro _ _ ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem outer_loop (hn : n ≤ 32)
    (hr : ∀ i j, i < n → j < n → Room (p+32*(i+j)) ∧ Room (q+32*i) ∧ Room (r+32*j)) :
    Exec key boundary fs (outerVars p q r n v 0) h
      (eachWord "qc_i" (.var "qc_n") outerStep) (Exact (outerVars p q r n v n) h)
      (96+n+2) := by
  apply each_word (P := fun i => Exact (outerVars p q r n v i) h) (n := n)
    (by omega) ⟨rfl,rfl⟩ (by decide)
  · rintro i _ _ _ ⟨rfl,rfl⟩
    exact .var rfl (by decide)
  · rintro i hi _ _ ⟨rfl,rfl⟩
    have row : ∀ j, j < n → Room (p+32*(i+j)) ∧ Room (r+32*j) :=
      fun j hj => ⟨(hr i j hi hj).1,(hr i j hi hj).2.2⟩
    exact (outer_step hn (hr i i hi hi).2.1 row).weaken
      (fun _ _ h' => ⟨_,h'.1,rfl,h'.2⟩) le_rfl
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem Book.convolution (hb : Book db true st fs parent) (hg : Placement db)
    (hp : 0 < n) (hn : n ≤ 32)
    (hr : ∀ i j, i < n → j < n → Room (p+32*(i+j)) ∧ Room (q+32*i) ∧ Room (r+32*j)) :
    PureCall key fs h "qc_conv" [.number (word p),.number (word q),.number (word r),
      .number (word (32*n))] .unknown 160 := by
  apply Located.pure (ys := outerVars p q r n (rvalue db key h) n) (hb.matrix rfl)
  · apply Exec.thenExact (r_init hg (by decide))
    apply Exec.one _ (by decide)
    exact (outer_loop (v := rvalue db key h) hn hr).cost (by omega)
  · cases n with
    | zero => omega
    | succ => rfl

#assert_axioms outer_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms outer_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.convolution [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
