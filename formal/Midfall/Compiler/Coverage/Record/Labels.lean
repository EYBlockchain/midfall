import Midfall.Compiler.Coverage.Record.Families

/-! Every structured family site is paired with its own distinct logical position, including empty families. -/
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



section
variable {R : α → β → Prop} {u u' : List α} {v v' : List β}
theorem join (hp : List.Forall₂ R u v) (hq : List.Forall₂ R u' v') :
    List.Forall₂ R (u ++ u') (v ++ v') := by
  induction hp with
  | nil => exact hq
  | cons h _ ih => exact .cons h ih

theorem along {l : List γ} {f : γ → α} {g : γ → β}
    (h : ∀ i ∈ l, R (f i) (g i)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (h _ (List.mem_cons_self ..)) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem alongBlocks {l : List γ} {f : γ → List α} {g : γ → List β}
    (h : ∀ i ∈ l, List.Forall₂ R (f i) (g i)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact join (h _ (List.mem_cons_self ..)) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
end

theorem splitRange (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun i => a+i) := by
  rw [← List.range'_eq_map_range,List.range_eq_range',List.range_eq_range']
  simpa only [one_mul,zero_add] using
    (List.range'_append (s:=0) (m:=a) (n:=b) (step:=1)).symm

def permCount (n : Nat) := if n == 0 then 0 else 2+(n-1)+n

theorem perm_labels (hc : ctx.permutationSets = n) :
    List.Forall₂ (Selects ctx) (Callback.permutationLabels n)
      ((List.range (permCount n)).map Tag.permutation) := by
  by_cases hn : n = 0
  · rw [hn]; exact .nil
  simp only [Callback.permutationLabels,hn,ite_false,permCount,beq_eq_false_iff_ne.mpr hn,
    Bool.false_eq_true]
  rw [splitRange (2+(n-1)) n,splitRange 2 (n-1),List.map_append,List.map_append]
  simp only [List.map_map,Function.comp_def]
  refine join (join ?_ ?_) ?_
  · exact .cons (first (by omega)) (.cons (last (by omega)) .nil)
  · apply along
    intro i hi
    have := List.mem_range.mp hi
    rw [show 2 + i = 1 + (i+1) by omega]
    exact continuity (by omega) (by omega)
  · apply along
    intro i hi
    have := List.mem_range.mp hi
    rw [show 2+(n-1)+i = 1 + ctx.permutationSets + i by omega]
    exact product (by omega)

/-- Local lookup positions restart after each accumulator. -/
def lookupKeys (chunks : List Nat) :=
  chunks.zipIdx.flatMap fun p => (List.range (p.1+2)).map (identifies p.2)

theorem one_lookup (h : ctx.lookupChunks[j]? = some k) :
    List.Forall₂ (Selects ctx) (Callback.lookupLabels j k)
      ((List.range (k+2)).map (identifies j)) := by
  rw [Callback.lookupLabels,List.range_succ,show k+1 = 1+k by omega,splitRange 1 k,
    List.map_append,List.map_append,List.map_map,List.map_singleton]
  refine join (join (.cons (beginLookup h) .nil) ?_) (.cons (endLookup h) .nil)
  exact along fun _ hi => helper h (List.mem_range.mp hi)

theorem lookup_labels (hc : ctx.lookupChunks = cols) :
    List.Forall₂ (Selects ctx)
      (cols.zipIdx.flatMap fun (k,i) => Callback.lookupLabels i k) (lookupKeys cols) := by
  subst cols
  exact alongBlocks fun p hp => one_lookup (List.mem_zipIdx_iff_getElem?.mp hp)

def extraKeys (a : ConstraintSystemMeta) :=
  ((List.range a.protocol.quotient.permutation).map Tag.permutation) ++
    lookupKeys a.protocol.lookupChunks ++
    (List.range a.protocol.quotient.trash).map Tag.trash

theorem extra_labels (hp : ctx.permutationSets = a.numPermutationZs)
    (hl : ctx.lookupChunks = a.protocol.lookupChunks)
    (hc : a.protocol.quotient.permutation = permCount a.numPermutationZs) :
    List.Forall₂ (Selects ctx) (Callback.labels a) (extraKeys a) := by
  rw [extraKeys,hc]
  exact join (join (perm_labels hp) (lookup_labels hl)) (along fun i _ => trash i)

end Record

#assert_axioms Record.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.along [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.alongBlocks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.splitRange [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.perm_labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.one_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.lookup_labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.extra_labels [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
