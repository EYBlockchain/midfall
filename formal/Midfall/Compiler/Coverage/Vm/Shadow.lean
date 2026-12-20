import Midfall.Compiler.Coverage.Vm.RuntimeAccess
import Midfall.Compiler.Coverage.External.Shadow

/-! Standalone replay has the same executable program windows. Coefficients outside the guarded byte range move into the field array and can no longer be used as concrete control-flow data. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

open External (shadow)

theorem filtered {H : Type} (ds : List (Nat × H)) (f : Nat → Bool) (p : Nat) :
    (ds.filter (fun e => f e.1)).lookup p =
      if f p then ds.lookup p else none := by
  induction ds with
  | nil => simp
  | cons e ds ih =>
    obtain ⟨i,a⟩ := e
    by_cases h : p = i
    · subst i
      cases he : f p <;> simp [he,ih]
    · cases he : f i <;> simp [he,ih,List.lookup_cons,beq_eq_false_iff_ne.mpr h]

theorem project {H K : Type} (ds : List (Nat × H)) (f : H → K) (p : Nat) :
    (ds.map (fun e => (e.1,f e.2))).lookup p = (ds.lookup p).map f := by
  induction ds with
  | nil => rfl
  | cons e ds ih =>
    obtain ⟨i,a⟩ := e
    cases h : p == i <;> simp only [List.map_cons,List.lookup_cons,h,ih]
    rfl

variable {o : CertOut}

theorem shadow_out (hp : vkBase o.out.plan + o.out.plan.vk.len ≤ p) :
    (shadow o B g).fixed.lookup p = none := by
  unfold shadow
  dsimp only
  rw [filtered _ (fun i => decide ((stream o.out.plan g).Inside i)),window_out hp]
  simp

theorem retained {p : Nat} (hx : (inputFields o.out.plan B).lookup p = some X) :
    (shadow o B g).fields.lookup p = some X := by
  unfold shadow
  dsimp only
  rw [List.lookup_append,hx]
  rfl

theorem shadow_const (h : Storage o.out.plan B d) (hg : Region o.out.plan g)
    (hi : p < g.build.consts.length) :
    let l := o.out.plan
    let addr := vkBase l + coeff l p
    (shadow o B g).fixed.lookup addr = none ∧
      (shadow o B g).fields.lookup addr = some (.lit (window l.vk (coeff l p)).toNat) := by
  have hr := hg.const_out hi
  have ht := hg.word hi
  have hx := no_input h (p := vkBase o.out.plan + coeff o.out.plan p) (by omega)
  unfold shadow
  dsimp only
  rw [List.lookup_append,hx,
    project _ (fun w : U256 => Vm.Term.lit w.toNat),
    filtered _ (fun i => decide ((stream o.out.plan g).Inside i)),
    filtered _ (fun i => decide (¬(stream o.out.plan g).Inside i))]
  simp [hr,window_in (hg.args hi)]

theorem replay (h : Storage o.out.plan B d) (hg : Region o.out.plan g) :
    Access o.out.plan g B (shadow o B g) := by
  let l := o.out.plan
  refine ⟨hg,?_,?_,?_,?_⟩
  · intro p hp
    exact At.initial (h.input _ hp).2.2.2.2 (shadow_out (h.input _ hp).1)
      (retained (lookup_in h hp))
  · exact At.initial h.challenge (shadow_out h.first) (retained (by simp [inputFields]))
  · intro i hi
    rw [startPC,Nat.add_assoc]
    apply fixed
    unfold shadow
    dsimp only
    rw [filtered _ (fun i => decide ((stream o.out.plan g).Inside i))]
    simp [hg.code_in hi,window_in (hg.ops hi),chip]
  · intro i hi a ha
    rw [add_coeff]
    obtain ⟨hd,he⟩ := shadow_const h hg hi
    have hp : (vkBase l + coeff l i) % 32 = 0 := by
      have h' : vkBase l % 32 = 0 := h.aligned
      unfold coeff
      omega
    refine (At.initial (c := shadow o B g) hp hd he).rewrite ?_
    rw [ha,frWord_toNat r_bound,ZMod.natCast_zmod_val,form]

#assert_axioms filtered [propext, Classical.choice, Quot.sound] native []
#assert_axioms project [propext, Classical.choice, Quot.sound] native []
#assert_axioms shadow_out [propext, Classical.choice, Quot.sound] native []
#assert_axioms retained [propext, Classical.choice, Quot.sound] native []
#assert_axioms shadow_const [propext, Classical.choice, Quot.sound] native []
#assert_axioms replay [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

