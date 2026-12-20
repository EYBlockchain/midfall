import Midfall.Compiler.Coverage.Vm.Names

/-! Invert the original stateful gate traversal to show successful planning already had every diagnostic label. The adapter therefore preserves every previously successful plan exactly, including gate source names. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Diagnostics


variable {F A B C : Type} {s t : Evaluator F} {x : A} {y : B}

theorem bind {a : E F A} {f : A → E F B}
    (h : (a >>= f).run s = .ok (y,t)) :
    ∃ x u, a.run s = .ok (x,u) ∧ (f x).run u = .ok (y,t) := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨x,u⟩,hx,hu⟩ := Runs.bind.mp h
  exact ⟨x,u,hx,hu⟩

theorem visited {xs : List A} {ys : List B} {f : A → E F B}
    (pred : A → Prop) (out : B → C) (source : A → C)
    (h : (xs.mapM f).run s = .ok (ys,t))
    (k : ∀ a b s t, (f a).run s = .ok (b,t) → pred a ∧ out b = source a) :
    (∀ a ∈ xs, pred a) ∧ ys.map out = xs.map source := by
  induction xs generalizing ys s with
  | nil =>
    rw [List.mapM_nil] at h
    cases h
    exact ⟨by simp,rfl⟩
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b,u,hb,h⟩ := bind h
    obtain ⟨zs,w,hw,h⟩ := bind h
    cases h
    obtain ⟨hp,he⟩ := k _ _ _ _ hb
    obtain ⟨hq,hv⟩ := ih hw
    exact ⟨List.forall_mem_cons.mpr ⟨hp,hq⟩,by rw [List.map_cons,he,hv,List.map_cons]⟩

theorem first (g : Gate F) :
    (g.queriedSelectors.toList.find? (fun s => s.isSimple)).map (fun s => s.index) =
      Direct.target g := by
  rw [Direct.target]
  generalize g.queriedSelectors.toList = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hs : a.isSimple <;> simp [List.find?,hs,ih]

def labels (g : Gate F) := List.replicate g.polys.size (Direct.target g)

def lawful (s : ConstraintSystem F) :=
  ∀ g ∈ s.gates.toList, g.polys.size ≤ g.constraintNames.size

private theorem complete_of_each {g : Gate F}
    (h : ∀ p ∈ g.polynomials.toList.zipIdx, p.2 < g.constraintNames.size) :
    g.polys.size ≤ g.constraintNames.size := by
  by_contra! hh
  let i := g.constraintNames.size
  have hi : i < g.polynomials.toList.length := by
    simpa [i,Gate.polynomials] using hh
  have hf := h (g.polynomials.toList[i],i) (List.mem_zipIdx_iff_getElem?.mpr
    (List.getElem?_eq_getElem hi))
  exact (Nat.lt_irrefl i) hf

private theorem unindex {xs : List A} {v : A → B} {p : A → Prop}
    (h : ∀ a ∈ xs.zipIdx, p a.1) (e : List C) (w : B → List C)
    (he : e = (xs.zipIdx.map (fun a => w (v a.1))).flatten) :
    (∀ a ∈ xs, p a) ∧ e = xs.flatMap (fun a => w (v a)) := by
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ha
    exact h (a,k) (List.mem_zipIdx_iff_getElem?.mpr hk)
  · rw [he]
    change (xs.zipIdx.map (((fun a => w (v a)) ∘ Prod.fst))).flatten = _
    rw [← List.map_map,List.zipIdx_map_fst]
    rfl

variable [BEq F]

theorem gate_visit {items : List (GateComputation F)}
    (h : evRunOn gateComputationsTagged s = .ok (items,t)) :
    lawful s.cs ∧ items.map (·.simpleSelectorIndex) = s.cs.gates.toList.flatMap labels := by
  rw [evRunOn,gateComputationsTagged] at h
  obtain ⟨st,u,hst,h⟩ := bind h
  cases hst
  obtain ⟨per,w,hp,h⟩ := bind h
  cases h
  have outer := visited
    (fun p : Gate F × Nat => p.1.polys.size ≤ p.1.constraintNames.size)
    (List.map (fun a : GateComputation F => a.simpleSelectorIndex))
    (fun p : Gate F × Nat => labels p.1) hp (by
      rintro ⟨g,j⟩ bs s t h
      have inner := visited
        (fun p : Expression F × Nat => p.2 < g.constraintNames.size)
        (fun a : GateComputation F => a.simpleSelectorIndex)
        (fun _ : Expression F × Nat => Direct.target g) h (by
          rintro ⟨e,i⟩ b s t h
          obtain ⟨⟨ls,v⟩,u,_,h⟩ := bind h
          obtain ⟨name,w,hs,h⟩ := bind h
          cases h
          change (StateT.lift (g.constraintName i)).run u = _ at hs
          rw [StateT.run_lift] at hs
          obtain ⟨x,hx,_⟩ := Runs.bind.mp hs
          rw [Gate.constraintName] at hx
          split at hx
          · rename_i y hy
            exact ⟨(Array.getElem?_eq_some_iff.mp hy).choose,first g⟩
          · contradiction)
      refine ⟨complete_of_each inner.1,?_⟩
      rw [inner.2]
      simp [labels,Gate.polynomials])
  rw [List.map_flatten,outer.2]
  exact unindex (v := id) (p := fun g => g.polys.size ≤ g.constraintNames.size)
    outer.1 _ labels rfl

variable {f : FieldCtx F} {a : ConstraintSystemMeta} {d : Data}
  {p : QuotientIdentityParts} {s' : ConstraintSystem F}
  {q : QuotientProgramPlan}

theorem successful (h : quotientIdentityParts f s' a d = .ok p) : lawful s' := by
  unfold quotientIdentityParts at h
  obtain ⟨⟨items,u⟩,hi,_⟩ := Runs.bind.mp h
  exact (gate_visit hi).1

theorem parts_preserved (h : quotientIdentityParts f s' a d = .ok p) :
    legacy f s' a d = .ok p := by
  rw [legacy,complete (successful h)]
  exact h

theorem planner_preserved (h : quotientProgramPlan f s' a d = .ok q) :
    planner f s' a d = .ok q := by
  have hh := h
  unfold quotientProgramPlan at hh
  obtain ⟨p,hp,_⟩ := Runs.bind.mp hh
  rw [planner,complete (successful hp)]
  exact h

theorem original_rejects (h : ¬lawful s') :
    ∃ ex, quotientIdentityParts f s' a d = .error ex := by
  cases he : quotientIdentityParts f s' a d with
  | ok p => exact False.elim (h (successful he))
  | error e => exact ⟨e,rfl⟩

end Diagnostics

#assert_axioms Diagnostics.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.visited [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.gate_visit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.successful [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.parts_preserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.planner_preserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Diagnostics.original_rejects [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
