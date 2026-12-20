import Midfall.Compiler.Coverage.Pcs.Absorption

/-! The actual precompile tracker covers every absorbed G1 point, including the synthetic expansion. -/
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

def limbInputs (ms : ConstraintSystemMeta) (w : VerifierMemoryLayout) : List TrackedG1 :=
  (enumIdx (quotientLimbComms ms w)).map fun (idx,point) =>
    TrackedG1.new ("quotient_limb[" ++ toString idx ++ "] via final PCS G1MSM") point

def expand (ms : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (c : CommitmentEntry) : List TrackedG1 :=
  if ecPointBeq c.comm g1Identity then []
  else if ecPointBeq c.comm (linearizationComm d) then limbInputs ms w
  else [TrackedG1.new "PCS query commitment" c.comm]

def inputs (ms : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (z : IntermediateSets) :=
  z.commitments.flatMap (expand ms d w) ++
    [TrackedG1.new "f_com via final PCS G1MSM" (EcPoint.new w.fComMptr),
     TrackedG1.new "pi via final pairing input" (EcPoint.new w.piMptr)]

theorem input_list (hz : intermediateSets ms d = .ok z) (w : VerifierMemoryLayout) :
    precompileValidatedG1s ms d w = .ok (inputs ms d w z) := by
  let step (xs : List TrackedG1) (c : CommitmentEntry) : Except Fault (List TrackedG1) :=
    if ecPointBeq c.comm g1Identity then pure xs
    else if ecPointBeq c.comm (linearizationComm d) then pure (xs ++ limbInputs ms w)
    else pure (xs ++ [TrackedG1.new "PCS query commitment" c.comm])
  have he (xs : List TrackedG1) (c : CommitmentEntry) :
      step xs c = .ok (xs ++ expand ms d w c) := by
    unfold step expand
    split
    · rw [List.append_nil]; rfl
    split <;> rfl
  have h (cs : List CommitmentEntry) (xs : List TrackedG1) :
      cs.foldlM step xs = .ok (xs ++ cs.flatMap (expand ms d w)) := by
    induction cs generalizing xs with
    | nil => simp; rfl
    | cons x cs ih =>
      rw [List.foldlM_cons,he,List.flatMap_cons,← List.append_assoc]
      exact ih _
  rw [precompileValidatedG1s]
  exact consume hz (consume (h z.commitments []) rfl)

theorem covered (he : z.commitments.map CommitmentEntry.comm = firsts (keys (s.pcs.map (go s d))))
    (ha : Available s d) (hp : ∀ p ∈ supplied d, Uses s d p) (ms : ConstraintSystemMeta)
    (w : VerifierMemoryLayout) : (proofAbsorbedG1s ms d w).map TrackedG1.point ⊆
      (inputs ms d w z).map TrackedG1.point := by
  rw [absorbed_points,inputs,List.map_append]
  intro p hx
  rcases List.mem_append.mp hx with hx|hx
  · refine List.mem_append_left _ ?_
    rw [List.map_flatMap]
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨hc,hi,hl⟩ := ha.ordinary he (hp _ hx)
      obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hc
      exact List.mem_flatMap.mpr ⟨c,hcm,by rw [expand,ite_eq_right (mt (ec_true ..).mp hi),
        ite_eq_right (mt (ec_true ..).mp hl)]; exact List.mem_cons_self⟩
    · have hm : linearizationComm d ∈ z.commitments.map CommitmentEntry.comm :=
        ha.present (a := .linearization) he (by simp [pcs]) rfl
      obtain ⟨c,hc,hec⟩ := List.mem_map.mp hm
      have hn : linearizationComm d ≠ g1Identity := by
        intro hh
        have ht : address d (some (.instance_ 0 0)) = some g1Identity :=
          by simp [address,ha.identity]
        have := injective ha.separated (c := none) (x := g1Identity)
          (show address d none = some g1Identity from congrArg some hh) ht
        contradiction
      refine List.mem_flatMap.mpr ⟨c,hc,?_⟩
      rw [expand,hec,ite_eq_right (mt (ec_true ..).mp hn),ite_eq_left ((ec_true ..).mpr rfl),
        limbInputs,forget_labels]
      exact hx
  · exact List.mem_append_right _ hx

theorem validates {ys : List TrackedG1}
    (h : xs.map TrackedG1.point ⊆ ys.map TrackedG1.point) :
    validateG1PrecompileCoverage xs ys = .ok () := by
  have he : xs.filter (fun a => !ys.any fun b => ecPointBeq b.point a.point) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨b,hb,hb'⟩ := List.mem_map.mp (h (List.mem_map_of_mem ha))
    have hh : (ys.any fun b => ecPointBeq b.point a.point) = true :=
      List.any_eq_true.mpr ⟨b,hb,(ec_true ..).mpr hb'⟩
    simp [hh]
  simp only [validateG1PrecompileCoverage,he]
  rfl

end Pcs


#assert_axioms Pcs.input_list [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.covered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.validates [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
