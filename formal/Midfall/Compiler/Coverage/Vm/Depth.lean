import Midfall.Compiler.Coverage.Vm.Cells

/-! Each symbolic query evaluates to an actual bound address. Unary negation costs two emitted operators. The bound is independent of evaluation values or cancellation. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Writes

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct (Tree Write)
open Direct.Structured (Bindings Output asTree covered)
open Vm (Term)

open Direct.Structured
open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b a i j d k : Nat} {cs : Array Nat} {B : Bindings}
  {δ : FrR} {s : Streams} {l : Vm.Plan} {O : Output} {x y z : Vm.Term}
  {α β : Type} {xs : List α} {ys : List β}


namespace Reader

theorem query {as : Array Vm.Term} {i : Option Nat} (h : ∀ x ∈ as.toList, Good B 2 x) :
    Gives (Flow.Guards.numbered as i) (Good B 2) := by
  cases i with
  | none => intro _ h; contradiction
  | some _ => exact Gives.index h

theorem eval (h : Reader v B) {e : Expression FrR} (he : Coverage.Term v.cs e) :
    Gives (Expression.evaluate (symbolicCallbacks (vals v B)) e) (Good B (2*height e)) := by
  induction e with
  | constant c => exact Gives.ok ((Good.lit B c).mono (show 1 ≤ 2 by decide))
  | selector | challenge => exact False.elim he
  | fixed q => exact query (i := q.index) h.fixed
  | advice q => exact query (i := q.index) h.advice
  | «instance» q => exact query (i := q.index) h.inst
  | negated e ih =>
    rw [height]
    refine Gives.step (ih he) fun x hx => Gives.ok ?_
    exact hx.neg.mono (by omega)
  | scaled e c ih =>
    rw [height]
    refine Gives.step (ih he) fun x hx => Gives.ok ?_
    exact (hx.times (Good.lit B c)).mono (by omega)
  | sum x y ih jh | product x y ih jh =>
    rw [height]
    rw [Coverage.Term] at he
    refine Gives.step (ih he.1) fun a ha => Gives.step (jh he.2) fun b hb => Gives.ok ?_
    exact (ha.plus hb).mono (by omega)

theorem expression (h : Reader v B) (hi : Initial v n b cs) {e : Expression FrR}
    (he : e ∈ expressions v.cs) :
    Gives (Expression.evaluate (symbolicCallbacks (vals v B)) e) (Good B 256) :=
  (h.eval (hi.key.terms e he)).post fun _ hu =>
    hu.mono (by have := hi.dimensions.depth _ he; omega)

theorem compress_fold {ts : List Vm.Term} {θ a : Vm.Term}
    (ht : ∀ t ∈ ts, Good B 256 t) (hθ : Good B 2 θ)
    (hd : 256 ≤ d) (ha : Good B d a) :
    Good B (d + 2*ts.length) (ts.foldl (fun x y => Vm.Term.add (.mul x θ) y) a) := by
  induction ts generalizing a d with
  | nil => exact ha
  | cons t ts ih =>
    rw [List.forall_mem_cons] at ht
    rw [List.foldl_cons,List.length_cons]
    have hx : Good B (d+2) (.add (.mul a θ) t) :=
      ((ha.times hθ).plus ht.1).mono (by omega)
    exact (ih ht.2 (by omega) hx).mono (by omega)

def Row (v : Key) (es : Array (Expression FrR)) : Prop :=
  es.size ≤ 32 ∧ ∀ x ∈ es.toList, x ∈ expressions v.cs

theorem compressed (h : Reader v B) (hi : Initial v n b cs) {es : Array (Expression FrR)}
    (he : Row v es) : Gives (compress (vals v B) B.input.theta es) (Good B 320) := by
  unfold compress
  refine Gives.step (Gives.array (fun e hm => h.expression hi (he.2 e hm))) ?_
  rintro ts ⟨hl,ht⟩
  refine Gives.ok ?_
  rw [← Array.foldl_toList]
  exact (compress_fold ht h.theta le_rfl ((Good.lit B 0).mono (by decide))).mono
    (by rw [Array.length_toList,hl]; have := he.1; omega)

end Reader

#assert_axioms Reader.query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.expression [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.compress_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.compressed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

