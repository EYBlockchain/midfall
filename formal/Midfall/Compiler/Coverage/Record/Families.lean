import Midfall.Compiler.Coverage.Record.Locate

/-! Resolve the boundary, continuity, product, lookup helper and accumulator labels at their exact protocol indices. -/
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



def identifies (u i : Nat) := Tag.lookup u (some (u,i))

theorem perm_at (hn : (tags ctx).Nodup) (he : (tags ctx)[i]? = some (.permutation j)) :
    ctx.manifest.entries.findIdx? (fun e => match e.source with
      | .permutation u => u == j
      | _ => false) = some i :=
  locate hn he (fun s => match s with
    | .permutation u => u == j | _ => false) (by intro s; cases s <;> simp [origin])

theorem lookup_at (hn : (tags ctx).Nodup) (he : (tags ctx)[i]? = some (identifies j k)) :
    ctx.manifest.entries.findIdx? (fun e => match e.source with
      | .lookup idx u _ => u == j && lookupPosition ctx.lookupChunks idx == some (j,k)
      | _ => false) = some i :=
  locate hn he (fun s => match s with
    | .lookup idx u _ => u == j && lookupPosition ctx.lookupChunks idx == some (j,k)
    | _ => false) (by intro s; cases s <;> simp [origin,identifies])

theorem first (h : 0 < ctx.permutationSets) :
    Selects ctx (.permutationFirstBoundary) (.permutation (0)) := by
  intro i hn he
  simp only [resolve,h,ite_true,bind,Option.bind]
  erw [perm_at hn he]

theorem last (h : 0 < ctx.permutationSets) :
    Selects ctx (.permutationLastBoundary) (.permutation (1)) := by
  intro i hn he
  simp only [resolve,h,ite_true,bind,Option.bind]
  erw [perm_at hn he]

theorem continuity (h : 1 ≤ k) (hu : k < ctx.permutationSets) :
    Selects ctx (.permutationContinuity k) (.permutation (1+k)) := by
  intro i hn he
  simp only [resolve,h,hu,decide_true,Bool.true_and,and_self,ite_true,bind,Option.bind]
  erw [perm_at hn he]

theorem product (h : k < ctx.permutationSets) :
    Selects ctx (.permutationProduct k) (.permutation (1+ctx.permutationSets+k)) := by
  intro i hn he
  simp only [resolve,h,ite_true,bind,Option.bind]
  erw [perm_at hn he]

theorem beginLookup (h : ctx.lookupChunks[j]? = some k) :
    Selects ctx (.lookupBoundary j) (identifies j (0)) := by
  intro i hn he
  simp only [resolve,List.head?_drop,h,bind,Option.bind]
  erw [lookup_at hn he]

theorem helper (h : ctx.lookupChunks[j]? = some k) (hu : m < k) :
    Selects ctx (.lookupHelper j m) (identifies j (1+m)) := by
  intro i hn he
  simp only [resolve,List.head?_drop,h,hu,ite_true,bind,Option.bind]
  erw [lookup_at hn he]

theorem endLookup (h : ctx.lookupChunks[j]? = some k) :
    Selects ctx (.lookupAccumulator j) (identifies j (1+k)) := by
  intro i hn he
  simp only [resolve,List.head?_drop,h,bind,Option.bind]
  erw [lookup_at hn he]

end Record

#assert_axioms Record.perm_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.lookup_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.last [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.continuity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.product [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.beginLookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.helper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.endLookup [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
