import Midfall.Compiler.Coverage.Vm.DirectInvoke

/-! The ordinary power loop stores one coefficient at each internal power address and restores its enclosing frame. -/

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

def factor (i : Nat) : Value := if i = 0 then .number 1 else .unknown

def powerVars (v u : Value) (i : Nat) (xs : Vars) : Vars :=
  ("qo_a",factor i) :: ("qo_y",u) :: ("qo_r",v) :: xs

def powerStep (dst : E) : Body :=
  [put dst (.var "qo_a"),assign "qo_a" (mul (.var "qo_a") (.var "qo_y"))]

def powerOffset (db : Build) := add (num (db.layout.power 0)) (.var "qo_i")

theorem power_address :
    Atom key boundary fs (index "qo_i" i xs) h (powerOffset db)
      (.number (word (db.layout.power i))) 4 := by
  have hp : db.layout.power i = db.layout.power 0 + 32*i := by unfold Layout.power; omega
  rw [hp]
  exact Atom.plus (n := 1) (.num _ le_rfl) (index_var le_rfl) le_rfl le_rfl

theorem power_step (hg : Placement db) (hi : i < db.layout.count) :
    Exec key boundary fs (index "qo_i" i (powerVars v u i xs)) h
      (.block (powerStep (powerOffset db))) (Keep (index "qo_i" i (powerVars v u (i+1) xs)))
      32 := by
  have hr := hg.power i hi
  apply Exec.block (after := Keep (index "qo_i" i (powerVars v u (i+1) xs)))
  · apply Exec.thenKeep (Free.store power_address
      (Atom.var (x := "qo_a") (v := factor i) rfl (by decide)).free (by decide)
      (word_address hr.1 hr.2) (by decide))
    intro k
    apply Exec.one _ (by decide)
    apply Exec.assign (p := fun vs _ => vs = [.unknown])
    · exact (mulmod (n := 2) (d := 6) (v := v) (Atom.var (x := "qo_a") (v := factor i)
        rfl (by decide)).free (Atom.var (x := "qo_y") (v := u) rfl (by decide)).free
        rfl (by decide) (by decide)).weaken (fun _ _ h' => h'.1) (by decide)
    · rintro _ _ rfl
      rfl
  · rintro _ _ rfl
    simp [Keep,index,powerVars,restore]

theorem power_loop (hg : Placement db) :
    Exec key boundary fs (powerVars v u 0 xs) h
      (eachWord "qo_i" (num (32*db.layout.count)) (powerStep (powerOffset db)))
      (Keep (powerVars v u db.layout.count xs)) (32+db.layout.count+2) := by
  have hn := hg.count
  apply each_word (P := fun i => Keep (powerVars v u i xs)) (n := db.layout.count)
    (by omega) rfl (by decide)
  · rintro i _ _ _ rfl
    exact .num _ (by decide)
  · rintro i hi _ _ rfl
    exact (power_step hg hi).weaken (fun _ _ h' => ⟨_,h',rfl⟩) le_rfl
  · rintro _ _ rfl
    simp [Keep,index,powerVars,restore]

theorem powers (hg : Placement db) :
    Exec key boundary fs xs h (Optimized.Emit.powers db) (Keep xs) 33000 := by
  have hn := hg.count
  apply Exec.block (after := Keep (powerVars (rvalue db key h)
    (Permissions.read key h db.yp) db.layout.count xs))
  · apply Exec.thenExact (r_init hg (by decide))
    apply Exec.thenExact (Exec.introOne (hg.y.load (by decide)))
    apply Exec.thenExact (Exec.introOne (Atom.num _ (by decide)))
    apply Exec.one _ (by decide)
    exact (power_loop hg).cost (by omega)
  · rintro _ _ rfl
    simp [Keep,powerVars,restore,show xs.length+1+1+1-xs.length = 3 by omega]

#assert_axioms power_address [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms powers [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
