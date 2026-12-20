import Midfall.Compiler.Coverage.Record.Grouping

/-! The first-match resolver identifies the unique gate polynomial or trash argument by position, independently of its diagnostics. -/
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



/-- Only fields read by the native resolver. Names and diagnostic strings
are immaterial to locating an occurrence. -/
inductive Tag
  | gate (index poly : ℕ)
  | permutation (position : ℕ)
  | lookup (index : ℕ) (position : Option (ℕ × ℕ))
  | trash (index : ℕ)
  deriving DecidableEq

def origin (chunks : List ℕ) : QuotientIdentitySource → Tag
  | .gate g _ _ _ p => .gate g p
  | .permutation u => .permutation u
  | .lookup i j _ => .lookup j (lookupPosition chunks i)
  | .trash u _ => .trash u

def tags (ctx : FoldContext) :=
  ctx.manifest.entries.map fun e => origin ctx.lookupChunks e.source

abbrev Selects (ctx : FoldContext) (la : FoldLabel) (name : Tag) :=
  ∀ i : Nat, (tags ctx).Nodup → (tags ctx)[i]? = some name → resolve la ctx = .ok i

theorem locate {name : Tag} (hn : (tags ctx).Nodup) (he : (tags ctx)[i]? = some name)
    (test : QuotientIdentitySource → Bool)
    (h : ∀ s, test s = true ↔ origin ctx.lookupChunks s = name) :
    ctx.manifest.entries.findIdx? (fun e => test e.source) = some i := by
  have ht := (List.getElem?_eq_some_iff.mp he).choose
  have hi : i < ctx.manifest.entries.length := by simpa [tags] using ht
  apply List.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨hi,(h _).mpr ?_,?_⟩
  · rw [tags,List.getElem?_map,List.getElem?_eq_getElem hi] at he
    exact Option.some.inj he
  intro j hj hp
  have hj' := hj.trans ht
  have he' : (tags ctx)[j]? = some name := by
    rw [tags,List.getElem?_map,List.getElem?_eq_getElem (hj.trans hi)]
    exact congrArg some ((h _).mp hp)
  rw [List.getElem?_eq_getElem ht] at he
  rw [List.getElem?_eq_getElem hj'] at he'
  have ee : (⟨j,hj'⟩ : Fin (tags ctx).length) = ⟨i,ht⟩ :=
    List.nodup_iff_injective_getElem.mp hn (Option.some.inj (he'.trans he.symm))
  exact hj.ne (congrArg Fin.val ee)

theorem gate (g p : Nat) : Selects ctx (.gate g p) (.gate g p) := by
  intro i hn he
  have h := locate hn he (fun s => match s with
    | .gate x _ _ _ y => x == g && y == p
    | _ => false) (by intro s; cases s <;> simp [origin])
  unfold resolve
  dsimp only
  erw [h]

theorem trash (u : Nat) : Selects ctx (.trash u) (.trash u) := by
  intro i hn he
  have h := locate hn he (fun s => match s with
    | .trash v _ => v == u
    | _ => false) (by intro s; cases s <;> simp [origin])
  unfold resolve
  dsimp only
  erw [h]

end Record

#assert_axioms Record.locate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.gate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.trash [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
