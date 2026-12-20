import Midfall.Compiler.Coverage.Pcs.Reach
import Midfall.Compiler.Coverage.Pcs.Emit
import Midfall.Compiler.Coverage.Offsets

/-! The transcript absorption list equals the supplied query commitments, limbs and two final points. -/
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


variable {p : EcPoint} {ps : List EcPoint} {k : Nat} {z : IntermediateSets}
  {w : VerifierMemoryLayout} {ms : ConstraintSystemMeta} {xs : List TrackedG1}

def tailPoints (w : VerifierMemoryLayout) := [EcPoint.new w.fComMptr,EcPoint.new w.piMptr]

theorem forget_labels (ps : List EcPoint) (f : Nat × EcPoint → String) :
    ((enumIdx ps).map fun z => TrackedG1.new (f z) z.2).map TrackedG1.point = ps := by
  rw [List.map_map]
  exact Render.enum ps

theorem forget_helpers (hs : List (List EcPoint)) (f : Nat × List EcPoint → Nat × EcPoint → String) :
    ((enumIdx hs).flatMap (fun z =>
      (enumIdx z.2).map (fun t => TrackedG1.new (f z t) t.2))).map TrackedG1.point =
      hs.flatten := by
  rw [List.map_flatMap]
  simp only [forget_labels]
  exact congrArg List.flatten (Render.enum hs)

theorem absorbed_points (ms : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout) :
    (proofAbsorbedG1s ms d w).map TrackedG1.point =
      supplied d ++ quotientLimbComms ms w ++ tailPoints w := by
  simp only [proofAbsorbedG1s,List.map_append,forget_helpers,forget_labels]
  rfl

theorem Sizes.total (h : Sizes s d) (hm : ms.numQuotients = s.quotient)
    (w : VerifierMemoryLayout) (pc e k : Nat) :
    (proofAbsorbedG1s ms d w).length = (WirePlan.offsets s pc e k).totalG1Count := by
  rw [← List.length_map (f := TrackedG1.point),absorbed_points,WirePlan.total_g1,
    s.length_commitments]
  simp only [supplied,List.length_append,List.length_flatten,h.helper,h.adv,h.mult,h.z,h.acc,
    h.trash,quotientLimbComms,takeIter,List.length_map,List.length_range,hm,tailPoints,
    List.length_cons,List.length_nil]
  omega

theorem Available.kept (h : Available s d) (hf : Form s) (hd : d.dummyEvalWords = [])
    (hz : intermediateSets (s.metadata.setNumPointSets k) d = .ok z) :
    z.commitments.map CommitmentEntry.comm = firsts (keys (s.pcs.map (go s d))) :=
  comm_sets (h.single hf.unique)
    ((Midfall.LoweringV3.queries_setNumPointSets _ _ _).trans (h.answered hf.unique)) hd hz

theorem Available.present (h : Available s d)
    (he : z.commitments.map CommitmentEntry.comm = firsts (keys (s.pcs.map (go s d))))
    (ha : a ∈ s.pcs) (hx : address d (ref s a).1 = some p) :
    p ∈ z.commitments.map CommitmentEntry.comm := by
  rw [he,first_mem]
  exact List.mem_map.mpr ⟨_,List.mem_map_of_mem ha, Option.some.inj
    ((h.links _ ha).ptr.symm.trans hx)⟩

theorem Available.ordinary (h : Available s d)
    (he : z.commitments.map CommitmentEntry.comm = firsts (keys (s.pcs.map (go s d))))
    (hp : Uses s d p) : p ∈ z.commitments.map CommitmentEntry.comm ∧ p ≠ g1Identity ∧
        p ≠ linearizationComm d := by
  obtain ⟨a,ha,hx,hn,hi⟩ := hp
  refine ⟨h.present he ha hx,?_,?_⟩
  · intro he'
    apply hi
    apply injective h.separated hx
    simp [address,h.identity,he']
  · intro he'
    apply hn
    apply injective h.separated hx
    rw [he']
    rfl

end Pcs


#assert_axioms Pcs.forget_labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.forget_helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.absorbed_points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Sizes.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Available.kept [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Available.present [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Available.ordinary [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
