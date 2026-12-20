import Midfall.Compiler.Coverage.Pcs.Project

/-! Input-derived bound and unconditional convergence of the verifier reservation loop. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}

open Allocation
variable {vk : Key} {n i j b : Nat} {cs : Array Nat}
  {m : VerifierMemoryLayout} {v : Halo2VerifyingKey}
  {q : QueryKey} {g : Nat → Allocation.Cell} {ys : List Nat}


theorem needed_bound (s : Streams) : needed s ≤ s.pcs.length := by
  have step (xs : List (List Nat)) (t : Index) :
      (xs.foldl btreeMapEntryOrInsert t).length ≤ t.length + xs.length := by
    induction xs generalizing t with
    | nil => exact le_rfl
    | cons x xs ih =>
      rw [List.foldl_cons,List.length_cons]
      refine (ih _).trans ?_
      cases hx : t.any fun p => p.1 == x with
      | true => rw [Midfall.LoweringV3.btreeMapEntryOrInsert_of_mem _ _ hx]; omega
      | false => rw [Midfall.LoweringV3.btreeMapEntryOrInsert_length_of_not_mem _ _ hx]; omega
  apply (step (masks (order s)) []).trans
  rw [List.length_nil,Nat.zero_add,masks,List.length_map]
  exact (first_le _).trans (by rw [List.length_map,order,List.length_map]; exact (ZData.perm s).length_eq.le)

theorem Form.ordered (h : Form s) : (order s).Nodup :=
  (((ZData.perm s).map (ref s)).nodup_iff).mpr h.unique

theorem Form.width (h : Form s) (ha : Available s d) (hd : d.dummyEvalWords = []) :
    numPointSets s.metadata d = .ok (needed s) := by
  have hs := ha.single h.unique
  have hu : Unique ((ZData.permuted s).map (go s d)) :=
    ((((ZData.perm s).map (go s d)).map site).nodup_iff).mpr hs
  obtain ⟨gen,hg,_,hl,_⟩ := intermediate hs
  obtain ⟨out,ho,_,hw,_⟩ := intermediate hu
  have he := Except.ok.inj (hg.symm.trans ((ha.zs.equivalence hs).trans ho))
  subst out
  rw [(ha.count h.unique hd).1,← hl,hw,projection ha]

theorem Form.sized (h : Form s) (hf : v.fixedComms.length = s.fixed)
    (hp : v.permutationComms.length = s.columns.length) (n off : Nat) :
    numPointSets s.metadata (Layout.raw s n v off) = .ok (needed s) :=
  h.width (h.available hf hp n 0 off verifierMemoryLayoutConfigDefault) rfl

theorem Form.reserved {P : Type} {env : VkBuildEnv P} (h : Form s)
    (henv : env.newVerifierMemoryLayout = VerifierMemoryLayout.new)
    (hf : v.fixedComms.length = s.fixed) (hp : v.permutationComms.length = s.columns.length) (n : Nat) :
    metaDataForStableStaticLayout Features.solidity env s.metadata n v =
      .ok (Layout.finished s n (needed s) v) :=
  Layout.stable h.toFresh henv (h.sized hf hp _ _) (h.sized hf hp _ _)

theorem reservation {P : Type} {env : VkBuildEnv P} (h : Initial vk n b cs)
    (henv : env.newVerifierMemoryLayout = VerifierMemoryLayout.new)
    (hf : v.fixedComms.length = (schedule vk b cs).fixed)
    (hp : v.permutationComms.length = (schedule vk b cs).columns.length) :
    let s := schedule vk b cs
    metaDataForStableStaticLayout Features.solidity env s.metadata n v =
      .ok (Layout.finished s n (needed s) v) ∧ needed s ≤ 2000 :=
  ⟨(form h).reserved henv hf hp _,(needed_bound _).trans h.fits.traces⟩

end Pcs


#assert_axioms Pcs.needed_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Form.ordered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Form.width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Form.sized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Form.reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.reservation [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
