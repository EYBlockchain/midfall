import Midfall.Compiler.Coverage.Pcs.Track

/-! Close PCS emission and G1 validation directly from the native circuit and the two commitment lengths. -/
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

theorem coverage (hi : Initial vk n b cs)
    (ha : Available (schedule vk b cs) d) (hl : Sizes (schedule vk b cs) d)
    (hd : d.dummyEvalWords = []) (w : VerifierMemoryLayout) (pc e : Nat) :
    let t := schedule vk b cs
    validateAbsorbedG1PrecompileCoverage (t.metadata.setNumPointSets (needed t)) d w
      (WirePlan.offsets t pc e (needed t)) = .ok (.ok ()) := by
  let t := schedule vk b cs
  let meta_ := t.metadata.setNumPointSets (needed t)
  have ht := hl.total (ms := meta_) rfl w pc e (needed t)
  obtain ⟨z,bs,hz⟩ := sizing hi ha hd
  have he := ha.kept (form hi) hd hz.generated
  have hp := validates (covered he ha (fun _ h => hl.reach (fun _ => adv_ref hi) h) meta_ w)
  change validateAbsorbedG1PrecompileCoverage meta_ d w (WirePlan.offsets t pc e (needed t)) = _
  simp only [validateAbsorbedG1PrecompileCoverage,ht,t,bne_self_eq_false,Bool.false_eq_true,ite_false]
  refine consume (input_list hz.generated w) ?_
  exact congrArg (fun e : Except String Unit => (Except.ok e : Except Fault _)) hp

theorem columns (vk : Key) (b : Nat) (cs : Array Nat) (v : Halo2VerifyingKey)
    (m : VerifierMemoryLayout) (k : Nat) :
    let t := schedule vk b cs
    Render.Columns (t.metadata.setNumPointSets k) (result t v m) := by
  intro t i hi
  have he : i < t.fixed := List.mem_range.mp (List.mem_filter.mp hi).1
  simpa only [result,points,takeIter,List.length_map,List.length_range] using he

theorem checks (hi : Initial vk n b cs) (hf : v.fixedComms.length = (schedule vk b cs).fixed)
    (hp : v.permutationComms.length = (schedule vk b cs).columns.length)
    (off : Nat) (w : VerifierMemoryLayout) (pc e : Nat) :
    let t := schedule vk b cs
    validateAbsorbedG1PrecompileCoverage (t.metadata.setNumPointSets (needed t))
      (Layout.raw t n v off) w (WirePlan.offsets t pc e (needed t)) = .ok (.ok ()) :=
  coverage hi ((form hi).available hf hp n 0 off verifierMemoryLayoutConfigDefault)
    (allocated_sizes _ _ _) rfl w pc e

theorem emitted (hi : Initial vk n b cs) (hf : v.fixedComms.length = (schedule vk b cs).fixed)
    (hp : v.permutationComms.length = (schedule vk b cs).columns.length)
    (off : Nat) (w : VerifierMemoryLayout) (tr : Bool) :
    let t := schedule vk b cs
    let meta_ := t.metadata.setNumPointSets (needed t)
    let dat := Layout.raw t n v off
    ∃ z bs, Planned meta_ dat z bs ∧ computations meta_ dat w tr false =
      .ok (Render.blocks meta_ dat w z bs tr) := by
  obtain ⟨z,bs,hz⟩ := sizing hi
    ((form hi).available hf hp n 0 off verifierMemoryLayoutConfigDefault) (by rfl)
  exact ⟨z,bs,hz,Render.total hz (columns _ _ _ _ _ _) w tr⟩

end Pcs


#assert_axioms Pcs.coverage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.emitted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
