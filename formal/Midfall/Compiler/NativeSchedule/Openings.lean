import Midfall.Compiler.NativeSchedule.Shadow
import Midfall.LoweringV3.QueryBlockShape

/-!
Openings in native `collectQueries` order. The indices identify allocations.
Openings include the reversed permutation tail and all helper commitments,
even when two of their concrete group values happen to be equal.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.NativeSchedule
open Midfall Midfall.Halo2 Midfall.LoweringV3

abbrev Opening := CommitSlot × Rotation

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}

/-- Opening at an actual field point. No distinctness or order assumption
on the domain is needed to compute this point. -/
def openAt (d : EvaluationDomain (Fr p)) (x : Fr p) (o : Opening) : Entry (Fr p) :=
  (some o.1, d.rotateOmega x o.2)

theorem openAt_cur (d : EvaluationDomain (Fr p)) (x : Fr p) (s : CommitSlot) :
    openAt d x (s, .cur) = (some s, x) := by
  simp [openAt, EvaluationDomain.rotateOmega, Rotation.int, powVartime]

def schedule (d : EvaluationDomain (Fr p)) (x : Fr p) (os : List Opening) :
    List (Entry (Fr p)) :=
  os.map (openAt d x) ++ [(none, x)]

theorem ordered_schedule (d : EvaluationDomain (Fr p)) (x : Fr p) (os : List Opening) :
    Ordered (schedule d x os) := by
  induction os with
  | nil => simp [Ordered, schedule]
  | cons o os ih =>
    unfold Ordered schedule at *
    rw [List.map_cons, List.cons_append, List.pairwise_cons]
    exact ⟨fun _ _ => rfl, ih⟩

theorem schedule_scale (d : EvaluationDomain (Fr p)) (x : Fr p) (os : List Opening) :
    schedule d x os = (schedule d 1 os).map (scale x) := by
  have heq : openAt d x = scale x ∘ openAt d 1 := by
    funext o
    simp only [openAt, scale, mapPoint, Function.comp_apply, EvaluationDomain.rotateOmega]
    split <;> simp
  simp only [schedule, heq, List.map_append, List.map_map, List.map_singleton]
  simp [scale, mapPoint]

/-- All commitments from the Solidity profile correspond to proof number zero. -/
def adviceSlots (cs : ConstraintSystem (Fr p)) : List Opening :=
  (List.zip (List.range cs.adviceQueries.size) cs.adviceQueries.toList).flatMap
    fun q => [(.advice 0 q.2.1.index, q.2.2)]

def instanceSlots (cs : ConstraintSystem (Fr p)) : List Opening :=
  (List.zip (List.range cs.instanceQueries.size) cs.instanceQueries.toList).flatMap
    fun q => if q.2.1.index < 1 then [(.instance_ 0 q.2.1.index, q.2.2)] else []

def permSlots (n bf : Nat) : List Opening :=
  (List.range n).flatMap (fun i =>
    [(.permProduct 0 i, .cur), (.permProduct 0 i, .next)]) ++
  ((List.range n).reverse.drop 1).flatMap (fun i =>
    [(.permProduct 0 i, .value (Permutation.negI32 (Permutation.asI32 (bf + 1))))])

def lookupRow (i helpers : Nat) : List Opening :=
  [(.lookupM 0 i, .cur)] ++
  (List.range helpers).map (fun j => (.lookupHelper 0 i j, .cur)) ++
  [(.lookupAcc 0 i, .cur), (.lookupAcc 0 i, .next)]

def lookupSlots (helpers : List Nat) : List Opening :=
  (List.zip (List.range helpers.length) helpers).flatMap (fun e => lookupRow e.1 e.2)

def trashSlots (n : Nat) : List Opening :=
  (List.range n).flatMap (fun i => [(.trash 0 i, .cur)])

def fixedSlots (cs : ConstraintSystem (Fr p)) : List Opening :=
  ((List.zip (List.range cs.fixedQueries.size) cs.fixedQueries.toList).filter
    (fun q => !cs.hasSimpleSelectorCol q.2.1.index)).map
    (fun q => (.fixed q.2.1.index, q.2.2))

def sigmaSlots (n : Nat) : List Opening :=
  (List.range n).map (fun i => (.sigma i, .cur))

def openings (vk : VerifyingKey (Fr p) G₁) (bf permCount : Nat) (helpers : List Nat) :
    List Opening :=
  adviceSlots vk.cs ++ instanceSlots vk.cs ++ permSlots permCount bf ++
  lookupSlots helpers ++ trashSlots vk.cs.trashcans.size ++ fixedSlots vk.cs ++
  sigmaSlots vk.permutation.commitments.size

section ListTools

theorem project_mapM {α β γ ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (g : β → γ) (k : α → γ) (h : xs.mapM f = .ok ys)
    (hf : ∀ x y, f x = .ok y → g y = k x) :
    ys.map g = xs.map k := by
  induction xs generalizing ys with
  | nil => rw [List.mapM_nil] at h; cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h'⟩ := except_bind_ok h
    obtain ⟨zs, hz, h''⟩ := except_bind_ok h'
    cases h''
    rw [List.map_cons, List.map_cons, hf _ _ hy, ih hz]

theorem project_flatMapM {α β γ δ ε : Type} {f : α → Except ε (List β)}
    {xs : List α} {ys : List (List β)} (g : β → γ) (k : α → List δ) (m : δ → γ)
    (h : xs.mapM f = .ok ys)
    (hf : ∀ x y, f x = .ok y → y.map g = (k x).map m) :
    ys.flatten.map g = (xs.flatMap k).map m := by
  have hmap := project_mapM (List.map g) (fun x => (k x).map m) h hf
  rw [List.map_flatten, hmap, List.flatMap_def, List.map_flatten, List.map_map]
  rfl

theorem zip_range_map {α β : Type} (n : Nat) (xs : List α) (f : Nat → β)
    (hn : n ≤ xs.length) :
    ((List.range n).zip xs).map (fun z => f z.1) = (List.range n).map f := by
  have hz : ((List.range n).zip xs).map Prod.fst = List.range n :=
    List.map_fst_zip (by simpa)
  have h := congrArg (List.map f) hz
  rw [List.map_map] at h
  exact h

theorem zip_range_flatMap {α β : Type} (n : Nat) (xs : List α) (f : Nat → List β)
    (hn : n ≤ xs.length) :
    ((List.range n).zip xs).flatMap (fun z => f z.1) = (List.range n).flatMap f := by
  have hz : ((List.range n).zip xs).map Prod.fst = List.range n :=
    List.map_fst_zip (by simpa)
  rw [← List.flatMap_map Prod.fst f, hz]

end ListTools

theorem advice_slots (vk : VerifyingKey (Fr p) G₁) (x : Fr p)
    (ac : Array G₁) (ae : Array (Fr p)) {adv : List (List (VerifierQuery (Fr p) G₁))}
    (h : (List.zip (List.range vk.cs.adviceQueries.size) vk.cs.adviceQueries.toList).mapM
      (adviceQueryFn vk x ac ae 0) = .ok adv) :
    adv.flatten.map entry = (adviceSlots vk.cs).map (openAt vk.domain x) := by
  unfold adviceSlots
  refine project_flatMapM _ _ _ h ?_
  intro q ys hy
  unfold adviceQueryFn at hy
  obtain ⟨_, _, h1⟩ := except_bind_ok hy
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  cases h2
  rfl

theorem instance_slots (vk : VerifyingKey (Fr p) G₁) (x : Fr p)
    (ci : Array G₁) (ie : Array (Fr p)) {inst : List (List (VerifierQuery (Fr p) G₁))}
    (h : (List.zip (List.range vk.cs.instanceQueries.size) vk.cs.instanceQueries.toList).mapM
      (instanceQueryFn 1 vk x ci ie 0) = .ok inst) :
    inst.flatten.map entry = (instanceSlots vk.cs).map (openAt vk.domain x) := by
  unfold instanceSlots
  refine project_flatMapM _ _ _ h ?_
  intro q ys hy
  unfold instanceQueryFn at hy
  split at hy
  · rename_i hlt
    obtain ⟨_, _, h1⟩ := except_bind_ok hy
    obtain ⟨_, _, h2⟩ := except_bind_ok h1
    cases h2
    rw [ite_eq_left hlt]
    rfl
  · rename_i hge
    cases hy
    rw [ite_eq_right hge]
    rfl

theorem fixed_slots (vk : VerifyingKey (Fr p) G₁) (x : Fr p) (fe : Array (Fr p))
    {fixed : List (VerifierQuery (Fr p) G₁)}
    (h : ((List.zip (List.range vk.cs.fixedQueries.size) vk.cs.fixedQueries.toList).filter
      (fun q => !vk.cs.hasSimpleSelectorCol q.2.1.index)).mapM
      (fixedQueryFn vk x fe) = .ok fixed) :
    fixed.map entry = (fixedSlots vk.cs).map (openAt vk.domain x) := by
  unfold fixedSlots
  rw [List.map_map]
  refine project_mapM _ _ h ?_
  intro q y hy
  unfold fixedQueryFn at hy
  obtain ⟨_, _, h1⟩ := except_bind_ok hy
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  cases h2
  rfl

end Midfall.CheckedGenerator.NativeSchedule
