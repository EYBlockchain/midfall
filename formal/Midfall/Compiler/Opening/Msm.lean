import Midfall.Compiler.Opening.Memory
import Midfall.Lowering.Accumulator

/-!
Evaluation and length preservation for the native MSM constructors. This
keeps the lockstep condition on both operands of every concatenation,
including the linearization, zero inputs and collapse.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


abbrev Msm (G : Type) := MSMKZG FrR G

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {m n : Msm G} {x y : G}


structure Denotes (m : Msm G) (x : G) : Prop where
  aligned : m.scalars.size = m.bases.size
  value : m.eval = x

theorem Denotes.init : Denotes (MSMKZG.init : Msm G) 1 :=
  ⟨rfl,by rw [Lowering.MSMKZG.eval_eq_msmSpecific]; rfl⟩

theorem Denotes.scale (h : Denotes m x) (a : FrR) : Denotes (m.scale a) (gsmul a x) := by
  exact ⟨by simp [MSMKZG.scale,h.aligned],by rw [Lowering.MSMKZG.eval_scale,h.value]⟩

theorem Denotes.add (hm : Denotes m x) (hn : Denotes n y) : Denotes (m.addMsm n) (x*y) := by
  exact ⟨by simp [MSMKZG.addMsm,hm.aligned,hn.aligned],
    by rw [Lowering.MSMKZG.eval_addMsm m n hm.aligned hn.aligned,hm.value,hn.value]⟩

theorem Denotes.collapse (h : Denotes m x) : Denotes m.collapse x :=
  ⟨rfl,by rw [MSMKZG.collapse,Lowering.MSMKZG.eval_fromBase,h.value]⟩

theorem Denotes.single (a : FrR) (Q : G) (l : CommitmentLabel) :
    Denotes (⟨#[a],#[Q],#[l]⟩ : Msm G) (gsmul a Q) := by
  refine ⟨rfl,?_⟩
  rw [Lowering.MSMKZG.eval_eq_msmSpecific]
  by_cases h : a = 0 <;> simp [msmSpecific,h,gsmul_zero]

theorem Denotes.append (hm : Denotes m x) (a : FrR) (Q : G) (l : CommitmentLabel) :
    Denotes (m.appendTerm a Q l) (x * gsmul a Q) := by
  have h := hm.add (Denotes.single a Q l)
  simpa [MSMKZG.appendTerm,MSMKZG.addMsm] using h

theorem Denotes.base (Q : G) (l : CommitmentLabel) :
    Denotes (MSMKZG.appendTerm (MSMKZG.init : Msm G) 1 Q l) Q := by
  simpa [gsmul_one] using Denotes.init.append 1 Q l

def combinePoints (xs : List Point) (weights : List Term) : Point :=
  (xs.zip weights).flatMap (fun e => scaled e.2 e.1)

theorem inner_fold {ms : List (Msm G)} {xs : List Point}
    (hs : List.Forall₂ (fun m p => Denotes m (sumPoint ι p)) ms xs)
    (weights : List Term) (hm : Denotes m x) :
    Denotes ((ms.zip (weights.map (Term.eval ι.scalar))).foldl
        (fun acc e => acc.addMsm (e.1.scale e.2)) m)
      (x * sumPoint ι (combinePoints xs weights)) := by
  induction hs generalizing weights m x with
  | nil => simpa [combinePoints,sumPoint] using hm
  | @cons a b _ _ h _ ih =>
    cases weights with
    | nil => simpa [combinePoints,sumPoint] using hm
    | cons w ws =>
      rw [List.map_cons,List.zip_cons_cons,List.foldl_cons]
      have he := ih ws (hm.add (h.scale (w.eval ι.scalar)))
      simp only [combinePoints,List.zip_cons_cons,List.flatMap_cons,sumPoint_append,
        sumPoint_scaled,mul_assoc] at he ⊢
      exact he

theorem inner_msm {ms : Array (Msm G)} {xs : List Point}
    (hs : List.Forall₂ (fun m p => Denotes m (sumPoint ι p)) ms.toList xs)
    (weights : List Term) :
    Denotes (msmInnerProduct ms (weights.map (Term.eval ι.scalar)).toArray)
      (sumPoint ι (combinePoints xs weights)) := by
  simpa only [msmInnerProduct,List.toList_toArray,one_mul] using inner_fold hs weights Denotes.init

#assert_axioms inner_msm [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
