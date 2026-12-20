import Midfall.Compiler.Coverage.Vm.Lookup

/-! Sequential composition of the actual Horner-family blocks. Both optional body lists are empty by construction of the typed arithmetic plan. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Callback

open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b k : Nat} {cs : Array Nat}
  {l : LogupBatchedArgument FrR} {chunk : LogupChunkedArgument FrR}
  {ev : Evaluator FrR} {a : ConstraintSystemMeta} {d : Data} {δ : FrR}

variable {c : ConstraintSystem FrR} {e : Expression FrR} {f : Vm.Frame}
  {m : VerifierMemoryLayout} {x : Halo2VerifyingKey} {q : Column}
  {y z : Expression FrR} {term : FrR}
  {α β γ : Type} {i : Nat} {r₀ : Int}
variable {P : Evaluator FrR → Prop} {t : Evaluator FrR} {x₀ : E FrR α}
  {k₀ : α → E FrR β} {es : List (Expression FrR)} {xs : List α}

theorem both {p : Prop} [Decidable p] {x y : Except Fault (α × β)}
    (hx : ∃ a b, x = .ok (a,b)) (hy : ∃ a b, y = .ok (a,b)) :
    ∃ a b, (if p then x else y) = .ok (a,b) := by
  split <;> assumption

theorem proceed {x : FM FrR (Option (List String))}
    {k : Option (List String) × List FoldSite × Evaluator FrR → Except Fault (α × β)}
    (hx : Produces P x) (he : P ev) (hk : ∀ z, P z.2.2 → ∃ a b, k z = .ok (a,b)) :
    ∃ a b, (runFamilyBlock ev x >>= k) = .ok (a,b) := by
  obtain ⟨y,sites,t,hu,ht⟩ := hx.result he
  rw [hu]
  exact hk (y,sites,t) ht

theorem compact (h : Initial v n b cs) (hs : Sources v.cs a d)
    (q : QuotientProgramPlan) (hi : q.inlineIdentities = []) (hn : q.nativeIdentities = [])
    (ptr : Nat) (slots : QuotientStateSlots) (trace : Bool) (δ : FrR) :
    ∃ blocks sites, compactQuotientComputationBlocks (frFieldCtx δ) v.cs a d q ptr slots trace =
      .ok (blocks,sites) := by
  rw [compactQuotientComputationBlocks]
  simp only [hi,hn,List.mapM_nil,pure_bind]
  have he : Context v.cs a d δ ((Evaluator.new (frFieldCtx δ) v.cs a d).withPow5Helper true) :=
    ⟨rfl,rfl,rfl,rfl⟩
  apply both
  case' hx => refine proceed (trash h hs _ _) he ?_; intro _ h1
  all_goals
    apply both
    case' hx =>
      refine proceed (P := Context v.cs a d δ) (permutation h hs _ _ _) ?_ ?_
      · assumption
      intro _ h2
    all_goals
      apply both
      · refine proceed (P := Context v.cs a d δ) (lookup h hs _ _ _) ?_ ?_
        · assumption
        intro _ _
        exact ⟨_,_,rfl⟩
      · exact ⟨_,_,rfl⟩

end Callback

end Qvm

#assert_axioms Qvm.Callback.both [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.proceed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.compact [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

