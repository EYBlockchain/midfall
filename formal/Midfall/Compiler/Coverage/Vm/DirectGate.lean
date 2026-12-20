import Midfall.Compiler.Coverage.Vm.DirectExpression

/-! Every generated identity uses the declared modulus, optional compact base, one gate expression and a bounded weighted write. -/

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

def setupVars (db : Build) (compact : Bool) (xs : Vars) : Vars :=
  if compact then ("qc_base",.number (word (db.layout.power db.layout.count))) :: xs else xs

def gateArgs (db : Build) (compact : Bool) : Values :=
  if compact then [.number (word (db.layout.power db.layout.count))] else []

def gateLocals (db : Build) (compact : Bool) : Vars :=
  (if compact then ["qc_temp"] else []).zip (gateArgs db compact) ++ zeros []

def gateBody (db : Build) (label : Option Nat) (e : E) (i : Nat) : Body :=
  let dst := num (db.layout.bucket label)
  let weight := load (num (db.layout.power (db.layout.count - 1 - i)))
  [modulusAt db.layout,letOne "qo_e" e,
   put dst (plus (load dst) (mul weight (.var "qo_e")))]

theorem gateStore (hp : Room p) (hq : Room q) :
    Exec key boundary fs (("qo_e",u)::("qo_r",v)::xs) h
      (put (num p) (plus (load (num p)) (mul (load (num q)) (.var "qo_e"))))
      (Keep (("qo_e",u)::("qo_r",v)::xs)) 32 := by
  apply Room.store (d := 20) hp _ (by decide) (by decide)
  exact (addmod (n := 12) (v := v) (hp.load (by decide)).free
    (mulmod (n := 4) (v := v) (hq.load (by decide)).free
      (Atom.var (x := "qo_e") (v := u) rfl (by decide)).free rfl (by decide) (by decide)).free
    rfl (by decide) (by decide)).free

theorem gate_body (hb : Book db compact st fs parent) (hg : Placement db)
    (he : Tuned.E db compact st 32768 e)
    (hl : label ∈ db.layout.buckets) (hi : i < db.layout.count) :
    ∃ ys, Runs key boundary ([]::fs) (gateLocals db compact) h (gateBody db label e i)
      (Keep ys) 263000 := by
  have hx : Locals db compact (("qo_r",rvalue db key h) :: gateLocals db compact) := by
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro rfl
    rfl
  obtain ⟨u,hu⟩ := expression (key := key) (h := h) hb.push hg hx he
  refine ⟨("qo_e",u)::("qo_r",rvalue db key h)::gateLocals db compact,?_⟩
  apply Exec.thenExact (r_init hg (by decide))
  apply Exec.thenExact (Exec.introOne (hu.cost (by decide)))
  have hp := hg.bucket _ hl
  have hq := hg.power (db.layout.count-1-i) (by omega)
  exact ((gateStore hp hq).one (by decide)).cost (by decide)

theorem gate_call (hb : Book db compact st fs fs) (hg : Placement db)
    (he : Tuned.E db compact st 32768 e)
    (hl : label ∈ db.layout.buckets) (hi : i < db.layout.count)
    (hf : Located fs fs (Tuned.gate db compact label e i)) :
    Exec key boundary fs (setupVars db compact xs) h (Tuned.Script.callAt compact i)
      (Keep (setupVars db compact xs)) 263100 := by
  obtain ⟨ys,hy⟩ := gate_body (key := key) (h := h) hb hg he hl hi
  rw [Tuned.gate] at hf
  unfold Tuned.Script.callAt
  apply Located.effect (vs := gateArgs db compact) (ys := ys)
    (d := 263000) (n := 263002) hf hy _ (by decide)
  · cases compact <;> decide
  · cases compact <;> decide
  · cases compact with
    | false => exact .nil
    | true => exact .cons (.var rfl (by decide)) .nil

#assert_axioms gateStore [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_call [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
