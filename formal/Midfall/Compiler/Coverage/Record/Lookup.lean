import Midfall.Compiler.Coverage.Record.Labels

/-! The global index used by the generator agrees with the local lookup and chunk index in the fold checker. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace Record

open Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientEvaluator
open Direct (Build Families Gates)
open Midfall.Generator.QuotientFoldCompute

variable {b k j m : Nat} {cs : Array Nat} {δ : FrR}
  {l : Direct.Layout} {w : Vm.Plan} {gs : Gates} {families : Families}
  {a : ConstraintSystemMeta} {parts : QuotientIdentityParts}
  {ys : List QuotientIdentityManifestEntry} {e : QuotientIdentityManifestEntry}
  {ctx : FoldContext} {recd : FoldRecord} {f : Row} {fs : List Row}
  {cols : List Nat} {bucket : FoldBucket} {label : FoldLabel}
  {α β γ : Type} {z : α} {zs : List α}
set_option maxHeartbeats 1250000
set_option maxRecDepth 8192



def raw (ks : List Nat) (idx : Nat) :=
  (ks.zipIdx idx).flatMap fun p => List.replicate (p.1+2) p.2

def localNames (ks : List Nat) (idx : Nat) :=
  (ks.zipIdx idx).flatMap fun p => (List.range (p.1+2)).map (identifies p.2)

def indexed (ks : List Nat) (j start : Nat) (p : Nat × Nat) :=
  Tag.lookup p.1 (lookupPosition.go p.2 ks j start)

theorem one_chunk (k j base : Nat) (ks : List Nat) :
    ((List.replicate (k+2) j).zipIdx base).map (indexed (k::ks) j base) =
    (List.range (k+2)).map (identifies j) := by
  apply List.ext_getElem
  · simp
  intro i hi _
  simp only [List.length_map,List.length_zipIdx,List.length_replicate] at hi
  simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_replicate,
    List.getElem_range,indexed,lookupPosition.go,if_pos (show base+i < base+k+2 by omega),
    Nat.add_sub_cancel_left,identifies]

theorem unroll (ks : List ℕ) (j base : Nat) :
    ((raw ks j).zipIdx base).map (indexed ks j base) = localNames ks j := by
  induction ks generalizing j base with
  | nil => rfl
  | cons k ks ih =>
    rw [raw,localNames,List.zipIdx_cons,List.flatMap_cons,List.flatMap_cons]
    simp only [List.zipIdx_append,List.length_replicate,List.map_append,one_chunk]
    congr 1
    rw [Nat.add_assoc base k 2 |>.symm]
    refine Eq.trans ?_ (ih (j+1) (base+k+2))
    apply List.map_congr_left
    rintro ⟨i,u⟩ hmem
    have hu := (List.mem_zipIdx hmem).1
    simp only [indexed,lookupPosition.go,if_neg (Nat.not_lt.mpr hu)]

theorem origins (ks : List Nat) :
    (Descriptor.lookupOrigins ks).zipIdx.map (fun p =>
      Tag.lookup p.1 (lookupPosition ks p.2)) = lookupKeys ks :=
  unroll ks 0 0

end Record

#assert_axioms Record.one_chunk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.unroll [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.origins [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
