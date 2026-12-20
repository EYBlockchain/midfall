import Midfall.Compiler.Coverage.Vm.TrashBound

/-! Bounds for both sides of each permutation product. The right product tracks the growing symbolic delta power alongside the accumulated product. -/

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
open Permutation (chunkOf)

theorem column (h : Reader v B) (u : Column) :
    Gives (columnTerm v.cs (vals v B) u) (Good B 2) := by
  unfold columnTerm
  refine Gives.bind (fun _ => ?_)
  cases u.columnType with
  | advice _ => exact Gives.index h.advice
  | fixed => exact Gives.index h.fixed
  | «instance» => exact Gives.index h.inst

def Left (B : Bindings) (j : Nat) := Good B (5+j)
def Right (B : Bindings) (j : Nat) (p : Vm.Term × Vm.Term) :=
  Good B (6+j) p.1 ∧ Good B (4+j) p.2

theorem product_term (h : Reader v B) (i : Nat) (hd : d ≤ 7) :
    Gives (productTerm v.cs (vals v B) B.input d i) (Good B 400) := by
  have hs : ∀ p ∈ chunkOf B.input.common.permutationEvals i d, Good B 2 p :=
    fun _ hp => h.sigma _ (List.mem_of_mem_drop (List.mem_of_mem_take hp))
  unfold productTerm
  dsimp only
  refine (Gives.index h.sets).step ?_
  intro s he
  have hl : Left B 0 s.permutationProductNextEval := he.2.1.mono (by decide)
  have hr : Right B 0 (s.permutationProductEval,
      Vm.Term.mul (.mul B.input.beta B.input.x) (.lit (powVartime B.input.delta (i*d)))) :=
    ⟨he.1.mono (by decide),(h.beta.times h.point).times (Good.lit ..)⟩
  refine Gives.step (Gives.loop hl ?_) (fun x hx => Gives.step (Gives.loop hr ?_) ?_)
  · intro p hp j a ha
    have hu := hs _ (List.of_mem_zip hp).2
    rcases p with ⟨col,t⟩
    refine (h.column col).step fun u hb => Gives.ok ⟨_,rfl,?_⟩
    unfold Left at ha ⊢
    exact (ha.times ((hb.plus (h.beta.times hu)).plus h.gamma)).mono (by omega)
  · intro col _ j a ha
    refine (h.column col).step fun u hb => Gives.ok ⟨_,rfl,?_,?_⟩
    · exact (ha.1.times ((hb.plus ha.2).plus h.gamma)).mono (by omega)
    · exact (ha.2.times (Good.lit ..)).mono (by omega)
  · intro p hp
    unfold Left at hx
    refine Gives.ok (((hx.minus hp.1).times h.active).mono ?_)
    simp only [chunkOf,List.length_zip,List.length_take]
    omega

end Reader

#assert_axioms Reader.column [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.product_term [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

