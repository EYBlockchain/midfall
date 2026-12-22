import Midfall.Proofs.Algebra.Stages.TranscriptStep

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptVNames: reads by name

## Purpose
The Reference puts what it reads into records; the typed walk (Transcript.lean) keeps lists, and a
value has a name, which gives its position. This file has the rules with which "the record is the
one made by name" is proved for a computation that reads values of one kind. Layer: algebra
(SPEC §10), part 2, group V1 of docs/STAGES.md.

## Main definitions
* `Named`: a result is `Φ f` for every naming `f` that gives the values read.
* `ReadsN E H step K ns m Φ`: **the Reference's computation `m` reads the values named `ns`, in this
  order, and its result is `Φ f`**. `K` is what is known of the naming from the reads before.

## Main statements
* `map_getD_idxOf`: with different names, the list by name is the list.
* `ReadsN.pure`, `.imp`, `.bind`, `.bindEnd`, `.weaken`: composition.
* `ReadsN.one`, `.many`: the reads. `ReadsN.mapM`, `.push`: loops.
* `foldlM_push`, `forIn_push`: a loop that pushes its results is a `mapM`.

## Proof strategy
`ReadsN` is `Follows` (TranscriptStep.lean) with the relation `Named`. In a sequence the names are
appended, and a naming of the whole list is one of both parts, because the lengths are known.

## Assumptions
None.

## Not covered
Computations that read points and scalars, or squeeze between two reads: they use `Follows`.

## References
docs/STAGES.md §4; `Stages/TranscriptStep.lean` (`Follows`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (ProtocolPlan ProofPoint)

/-! ### Values by name -/

/-- **A value looked up by its name is the value at its position**, for all names at once: if the
    names are different and there is one value for each, the list of the values by name is the list
    of the values. -/
theorem map_getD_idxOf {N T : Type} [BEq N] [LawfulBEq N] {ns : List N} (h : ns.Nodup) {vs : List T}
    (hl : vs.length = ns.length) (d : T) : ns.map (fun n => vs.getD (ns.idxOf n) d) = vs := by
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  simp [h.idxOf_getElem, h2]

/-- `timesT` is a map over any list of that length, with the same step for each element. -/
theorem timesT_add {F G A : Type} (m : SpongeM F G A) (a b : ℕ) :
    timesT m (a + b) = (do let x ← timesT m a; let y ← timesT m b; return x ++ y) := by
  induction a with
  | zero => simp [timesT]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [timesT, ih, bind_assoc, pure_bind, List.cons_append]

/-- Doing a step once. -/
theorem timesT_one {F G A : Type} (m : SpongeM F G A) :
    timesT m 1 = m >>= fun a => pure [a] := by simp [timesT]

/-- `timesT m n` reads `n` values. -/
theorem timesT_length {F G A : Type} (m : SpongeM F G A) : ∀ (n : ℕ) (s s' : Sponge F G)
    (l : List A), (timesT m n).run s = some (l, s') → l.length = n
  | 0, s, s', l, h => by cases h; rfl
  | n + 1, s, s', l, h => by
      obtain ⟨⟨a, s₁⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      obtain ⟨⟨as, s₂⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact congrArg (· + 1) (timesT_length m n _ _ _ h2)

/-- A left fold that puts the result of each step at the end of an array is a map. -/
theorem foldlM_push {m : Type → Type} [Monad m] [LawfulMonad m] {α A : Type} (F : α → m A) :
    ∀ (l : List α) (acc : Array A), l.foldlM (fun acc x => F x >>= fun v => pure (acc.push v)) acc =
      l.mapM F >>= fun vs => pure (acc ++ vs.toArray)
  | [], acc => by simp
  | x :: l, acc => by simp [List.mapM_cons]

/-- The same for a `for` loop. -/
theorem forIn_push {m : Type → Type} [Monad m] [LawfulMonad m] {α A : Type} (F : α → m A) :
    ∀ (l : List α) (acc : Array A),
      forIn l acc (fun x acc => F x >>= fun v => pure (.yield (acc.push v))) =
      l.mapM F >>= fun vs => pure (acc ++ vs.toArray)
  | [], acc => by simp
  | x :: l, acc => by simp [List.mapM_cons]

section
variable {q : ℕ} [Fact (Nat.Prime q)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ q] [PrimeOrderWith G₂ q] [PrimeOrderWith Gₜ q]
  [Module (ZMod q) (Additive G₁)] [Module (ZMod q) (Additive G₂)]
  [Module (ZMod q) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv q G₁ G₂ Gₜ} {H : Halo2.Hash} {A B N T : Type}

/-- Reading `n` values in a row, with the number of values. -/
theorem Follows.timesLen {h : Halo2.Hashable T} {m' : SpongeM (Fr q) G₁ T}
    (h1 : Follows E H (· = ·) (tmRead h) m') (n : ℕ) :
    Follows E H (fun a l => a = l.toArray ∧ l.length = n) (tmReadN h n) (timesT m' n) := by
  intro t s l s' hs hr
  obtain ⟨a, t', ha, hab, hs'⟩ := Follows.times h1 n t s l s' hs hr
  exact ⟨a, t', ha, ⟨hab, timesT_length m' n s s' l hr⟩, hs'⟩

/-- `a` is the value `Φ f` for every naming `f` of the values `bs` by the names `ns`. -/
def Named (K : (N → T) → Prop) (ns : List N) (Φ : (N → T) → A) (a : A) (bs : List T) : Prop :=
  bs.length = ns.length ∧ ∀ f, K f → ns.map f = bs → a = Φ f

/-- **The Reference's computation `m` reads the values with the names `ns`, one after the other,
    and its result is `Φ f`** for every naming `f` of the values read. -/
def ReadsN (E : VerifierEnv q G₁ G₂ Gₜ) (H : Halo2.Hash) (step : SpongeM (Fr q) G₁ T)
    (K : (N → T) → Prop) (ns : List N) (m : TranscriptM A) (Φ : (N → T) → A) : Prop :=
  Follows E H (Named K ns Φ) m (timesT step ns.length)

variable {step : SpongeM (Fr q) G₁ T} {K : (N → T) → Prop}

/-- A value reads nothing. It may use what is known of the values read before (`K`). -/
theorem ReadsN.pure {a : A} {Φ : (N → T) → A} (h : ∀ f, K f → a = Φ f) :
    ReadsN E H step K [] (pure a) Φ :=
  Follows.pure ⟨rfl, fun f hf _ => h f hf⟩

/-- The names and the result may be written in another way. -/
theorem ReadsN.imp {ns ns' : List N} {m : TranscriptM A} {Φ Φ' : (N → T) → A}
    (h : ReadsN E H step K ns m Φ) (hn : ns = ns') (hΦ : ∀ f, K f → Φ f = Φ' f) :
    ReadsN E H step K ns' m Φ' := by
  subst hn
  exact Follows.imp h fun a b hab => ⟨hab.1, fun f hf hb => (hab.2 f hf hb).trans (hΦ f hf)⟩

/-- **Sequencing**: the second computation reads after the first, and may use that `a` is the result
    of the first for every naming. -/
theorem ReadsN.bind {ns₁ ns₂ : List N} {m : TranscriptM A} {k : A → TranscriptM B}
    {Φ₁ : (N → T) → A} {Φ₂ : (N → T) → B} (hm : ReadsN E H step K ns₁ m Φ₁)
    (hk : ∀ a, ReadsN E H step (fun f => K f ∧ a = Φ₁ f) ns₂ (k a) Φ₂) :
    ReadsN E H step K (ns₁ ++ ns₂) (m >>= k) Φ₂ := by
  unfold ReadsN
  rw [List.length_append, timesT_add]
  refine Follows.bind hm fun a bs ha => ?_
  rw [← bind_pure (k a)]
  refine Follows.bind (hk a) fun a' bs' ha' => Follows.pure ⟨?_, fun f hf hb => ?_⟩
  · rw [List.length_append, List.length_append, ha.1, ha'.1]
  · rw [List.map_append] at hb
    obtain ⟨h1, h2⟩ := List.append_inj hb (by rw [List.length_map, ha.1])
    exact ha'.2 f ⟨hf, ha.2 f hf h1⟩ h2

/-- Sequencing when only the first computation reads. -/
theorem ReadsN.bindEnd {ns : List N} {m : TranscriptM A} {k : A → TranscriptM B}
    {Φ₁ : (N → T) → A} {Φ₂ : (N → T) → B} (hm : ReadsN E H step K ns m Φ₁)
    (hk : ∀ a, ReadsN E H step (fun f => K f ∧ a = Φ₁ f) [] (k a) Φ₂) :
    ReadsN E H step K ns (m >>= k) Φ₂ :=
  (hm.bind hk).imp (List.append_nil ns) fun _ _ => rfl

/-- One value: its name is `n`. -/
theorem ReadsN.one {h : Halo2.Hashable T} (h1 : Follows E H (· = ·) (tmRead h) step) (n : N) :
    ReadsN E H step K [n] (tmRead h) fun f => f n := by
  unfold ReadsN
  rw [List.length_singleton, timesT_one, ← bind_pure (tmRead h)]
  exact Follows.bind h1 fun a b hab => Follows.pure ⟨rfl, fun f _ hb => by
    rw [hab]; exact (List.cons.inj hb).1.symm⟩

/-- Several values in a row, with the names `ns`. -/
theorem ReadsN.many {h : Halo2.Hashable T} (h1 : Follows E H (· = ·) (tmRead h) step)
    (ns : List N) {n : ℕ} (hn : n = ns.length) :
    ReadsN E H step K ns (tmReadN h n) fun f => (ns.map f).toArray := by
  subst hn
  exact Follows.imp (h1.timesLen ns.length) fun a bs hab =>
    ⟨hab.2, fun f _ hb => by subst hb; exact hab.1⟩

/-- More may be known of the naming. -/
theorem ReadsN.weaken {K' : (N → T) → Prop} {ns : List N} {m : TranscriptM A} {Φ : (N → T) → A}
    (h : ReadsN E H step K ns m Φ) (hK : ∀ f, K' f → K f) : ReadsN E H step K' ns m Φ :=
  Follows.imp h fun _ _ hab => ⟨hab.1, fun f hf hb => hab.2 f (hK f hf) hb⟩

/-- **A computation for each element of a list**: element `x` at position `i` reads the names
    `k i x`, and its result is `φ i x f`. -/
theorem ReadsN.mapM {α : Type} {F : α → TranscriptM A} : ∀ (l : List α) {k : ℕ → α → List N}
    {φ : ℕ → α → (N → T) → A} (_ : ∀ i x, l[i]? = some x → ReadsN E H step K (k i x) (F x) (φ i x)),
    ReadsN E H step K (l.mapIdx k).flatten (l.mapM F) fun f => l.mapIdx fun i x => φ i x f
  | [], _, _, _ => by
    rw [List.mapM_nil]
    exact ReadsN.pure fun _ _ => rfl
  | x :: l, k, φ, h => by
    rw [List.mapM_cons, List.mapIdx_cons, List.flatten_cons]
    refine (h 0 x rfl).bind fun a => ReadsN.bindEnd
      (Φ₁ := fun f => l.mapIdx fun i x => φ (i + 1) x f)
      ((ReadsN.mapM l fun i y hy => h (i + 1) y hy).weaken fun f hf => hf.1) fun as =>
        ReadsN.pure fun f hf => ?_
    rw [List.mapIdx_cons, ← hf.1.2, ← hf.2]

/-- A map over one element. -/
theorem ReadsN.single {α : Type} {F : α → TranscriptM A} {x : α} {ns : List N} {φ : (N → T) → A}
    (h : ReadsN E H step K ns (F x) φ) : ReadsN E H step K ns ([x].mapM F) fun f => [φ f] := by
  rw [List.mapM_cons, List.mapM_nil]
  exact h.bindEnd fun a => .pure fun f hf => by simp [hf.2]

/-- **A loop that puts the result of each round at the end of an array**: round `i` reads the
    names `k i x`. -/
theorem ReadsN.push {α : Type} {F : α → TranscriptM A} (l : List α) {k : ℕ → α → List N}
    {φ : ℕ → α → (N → T) → A} (h : ∀ i x, l[i]? = some x → ReadsN E H step K (k i x) (F x) (φ i x))
    {m : TranscriptM (Array A)} (hm : m = l.mapM F >>= fun vs => Pure.pure (#[] ++ vs.toArray)) :
    ReadsN E H step K (l.mapIdx k).flatten m fun f => (l.mapIdx fun i x => φ i x f).toArray := by
  subst hm
  exact (ReadsN.mapM l h).bindEnd fun a => .pure fun f hf => by simp [hf.2]

end

end Midfall.Proofs.Algebra.Stages
