import Midfall.Proofs.Algebra.Stages.Transcript.Shape

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Kinds: when the typed walk has a value

## Purpose
The typed transcript has a value exactly when the messages have the kinds of the plan: points and
scalars in the right order, none missing and none too many. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `ReadsKinds f K`: **the step `f` reads exactly messages of the kinds `K`**.

## Main statements
* `ReadsKinds.bind`, `ReadsKinds.pure` and one lemma for each step.
* `transcriptT_isSome`: **the typed walk has a value exactly on the plan's kinds**.

## Proof strategy
`ReadsKinds` is closed under sequencing: the kinds are put behind each other. The kinds of the whole
walk are then runs of points and of scalars with the counts of the plan, which is `planKinds`.

## Assumptions
None. `PhasesFit` is a hypothesis: without it the walk drops the phases that one of the two lists
does not have.

## Not covered
What the value is: `Transcript/Section.lean`.

## References
`Midfall/Proofs/Algebra/Stages/Transcript.lean` (the walk); `EarlyRel.lean` (`planKinds`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir
open Midfall.Gen (Plan ProtocolPlan)

variable {G : Type} {g1 : G1Codec G} {H : Halo2.Hash} {A B : Type}

/-- **The step `f` reads exactly messages of the kinds `K`.**

    In words: whenever it has a result, the messages that were there had the kinds `K` and then the
    kinds of those that are left; and if the kinds of the messages start with `K`, it has a result,
    and what is left has the kinds after them. -/
def ReadsKinds (f : SpongeM (Fr r) G A) (K : List WireSlot) : Prop :=
  ∀ s : Sponge (Fr r) G,
    (∀ a s', f.run s = some (a, s') → s.rest.map Msg.slot = K ++ s'.rest.map Msg.slot) ∧
    ∀ K', s.rest.map Msg.slot = K ++ K' → ∃ a s', f.run s = some (a, s') ∧
      s'.rest.map Msg.slot = K'

/-- A value is returned without reading. -/
theorem ReadsKinds.pure (a : A) : ReadsKinds (Pure.pure a : SpongeM (Fr r) G A) [] := by
  refine fun s => ⟨fun b s' h => ?_, fun K' h => ⟨a, s, rfl, h⟩⟩
  cases h
  rfl

/-- **Two steps in a row** read the kinds of the first, then those of the second. -/
theorem ReadsKinds.bind {f : SpongeM (Fr r) G A} {g : A → SpongeM (Fr r) G B}
    {K K₂ : List WireSlot} (h : ReadsKinds f K) (h' : ∀ a, ReadsKinds (g a) K₂) :
    ReadsKinds (f >>= g) (K ++ K₂) := by
  refine fun s => ⟨fun b s'' hr => ?_, fun K' hK => ?_⟩
  · rw [StateT.run_bind] at hr
    obtain ⟨⟨a, s'⟩, ha, hb⟩ := Option.bind_eq_some_iff.mp hr
    rw [(h s).1 a s' ha, (h' a s').1 b s'' hb, List.append_assoc]
  · obtain ⟨a, s', ha, e⟩ := (h s).2 (K₂ ++ K') (by rw [hK, List.append_assoc])
    obtain ⟨b, s'', hb, e'⟩ := (h' a s').2 K' e
    exact ⟨b, s'', by rw [StateT.run_bind, ha]; exact hb, e'⟩

/-- A step that reads nothing in front of another one. -/
theorem ReadsKinds.first {f : SpongeM (Fr r) G A} {g : A → SpongeM (Fr r) G B} {K : List WireSlot}
    (h : ReadsKinds f []) (h' : ∀ a, ReadsKinds (g a) K) : ReadsKinds (f >>= g) K := h.bind h'

/-- A step that reads nothing behind another one. -/
theorem ReadsKinds.last {f : SpongeM (Fr r) G A} {g : A → SpongeM (Fr r) G B} {K : List WireSlot}
    (h : ReadsKinds f K) (h' : ∀ a, ReadsKinds (g a) []) : ReadsKinds (f >>= g) K := by
  have := h.bind h'
  rwa [List.append_nil] at this

/-- A result changed at the end. -/
theorem ReadsKinds.map {f : SpongeM (Fr r) G A} {K : List WireSlot} (h : ReadsKinds f K)
    (g : A → B) : ReadsKinds (f >>= fun a => Pure.pure (g a)) K :=
  h.last fun a => ReadsKinds.pure (g a)

/-! ### The steps -/

/-- Absorbing public data reads nothing. -/
theorem absorbT_kinds (b : Bytes) : ReadsKinds (absorbT b : SpongeM (Fr r) G Unit) [] := by
  refine fun s => ⟨fun a s' h => ?_, fun K' h => ⟨(), _, rfl, h⟩⟩
  cases h
  rfl

/-- A squeeze reads nothing. -/
theorem squeezeT_kinds : ReadsKinds (squeezeT H : SpongeM (Fr r) G (Fr r)) [] := by
  refine fun s => ⟨fun a s' h => ?_, fun K' h => ⟨_, _, rfl, h⟩⟩
  cases h
  rfl

/-- `pointT` reads one point. -/
theorem pointT_kinds : ReadsKinds (pointT g1 : SpongeM (Fr r) G G) [.g1] := by
  rintro ⟨st, ms⟩
  match ms with
  | [] => exact ⟨fun _ _ h => (by cases h), fun K' h => (by cases h)⟩
  | .g1 P :: ms =>
      refine ⟨fun _ _ h => (by cases h; rfl), fun K' h => ⟨P, _, rfl, ?_⟩⟩
      exact (List.cons.inj h).2
  | .fr a :: ms => exact ⟨fun _ _ h => (by cases h), fun K' h => (by cases h)⟩

/-- `scalarT` reads one scalar. -/
theorem scalarT_kinds : ReadsKinds (scalarT : SpongeM (Fr r) G (Fr r)) [.fr] := by
  rintro ⟨st, ms⟩
  match ms with
  | [] => exact ⟨fun _ _ h => (by cases h), fun K' h => (by cases h)⟩
  | .fr a :: ms =>
      refine ⟨fun _ _ h => (by cases h; rfl), fun K' h => ⟨a, _, rfl, ?_⟩⟩
      exact (List.cons.inj h).2
  | .g1 a :: ms => exact ⟨fun _ _ h => (by cases h), fun K' h => (by cases h)⟩

/-- `n` steps that read one message of the kind `k` each. -/
theorem timesT_kinds {f : SpongeM (Fr r) G A} {k : WireSlot} (h : ReadsKinds f [k]) :
    ∀ n, ReadsKinds (timesT f n) (List.replicate n k)
  | 0 => ReadsKinds.pure []
  | n + 1 => h.bind fun a => (timesT_kinds h n).map (a :: ·)

/-- `n` steps that read nothing. -/
theorem timesT_none {f : SpongeM (Fr r) G A} (h : ReadsKinds f []) :
    ∀ n, ReadsKinds (timesT f n) []
  | 0 => ReadsKinds.pure []
  | n + 1 => h.bind fun a => (timesT_none h n).map (a :: ·)

/-- The public data read nothing of the proof. -/
theorem headT_kinds [One G] (digest : Fr r) (inst : Array (Fr r)) :
    ReadsKinds (headT g1 digest inst) [] := by
  have h : ∀ l : List (Fr r), ReadsKinds
      (l.forM fun v => absorbT (frToInputBE v) : SpongeM (Fr r) G Unit) [] := by
    intro l
    induction l with
    | nil => exact ReadsKinds.pure ()
    | cons a l ih => exact (absorbT_kinds _).first fun _ => ih
  exact (absorbT_kinds _).first fun _ => (absorbT_kinds _).first fun _ =>
    (absorbT_kinds _).first fun _ => h _

/-- The user phases read their advice commitments. -/
theorem phasesT_kinds : ∀ l : List (ℕ × ℕ),
    ReadsKinds (phasesT g1 H l) (List.replicate (l.map Prod.fst).sum .g1)
  | [] => ReadsKinds.pure _
  | (a, c) :: l => by
      rw [List.map_cons, List.sum_cons, List.replicate_add]
      exact (timesT_kinds pointT_kinds a).bind fun _ => (timesT_none squeezeT_kinds c).first
        fun _ => (phasesT_kinds l).map _

/-- The lookups read their helpers and one running sum each. -/
theorem lookupsT_kinds : ∀ l : List ℕ,
    ReadsKinds (lookupsT g1 l) (List.replicate (l.sum + l.length) .g1)
  | [] => ReadsKinds.pure _
  | n :: l => by
      rw [List.sum_cons, List.length_cons, show n + l.sum + (l.length + 1) =
        n + (1 + (l.sum + l.length)) by omega, List.replicate_add, List.replicate_add]
      exact (timesT_kinds pointT_kinds n).bind fun _ => pointT_kinds.bind fun _ =>
        (lookupsT_kinds l).map _

/-! ### The walk -/

/-- **The first half reads the plan's commitments, the limbs and the evaluations.** -/
theorem firstT_kinds [One G] {p : Plan} (hp : PhasesFit p) (digest : Fr r) (inst : Array (Fr r)) :
    ReadsKinds (firstT g1 H p.protocol digest inst)
      (List.replicate p.layout.commitmentG1s .g1 ++ List.replicate p.layout.numEvals .fr) := by
  have h1 : p.layout.commitmentG1s = p.layout.totalAdvices + (p.protocol.helpers.length +
      (p.protocol.permSets + ((p.protocol.helpers.sum + p.protocol.helpers.length) +
        p.protocol.trash))) + p.protocol.limbs := by
    have : p.layout.commitmentG1s = p.layout.totalAdvices + p.protocol.helpers.length +
      p.protocol.permSets + p.protocol.helpers.sum + p.protocol.helpers.length + p.protocol.trash +
      p.protocol.limbs := rfl
    omega
  have h2 : (((p.protocol.advicePhases.map List.length).zip
      (p.protocol.challengePhases.map List.length)).map Prod.fst).sum = p.layout.totalAdvices := by
    rw [List.map_fst_zip (by rw [List.length_map, List.length_map]; exact hp.le)]
    rfl
  rw [h1, List.replicate_add, List.replicate_add, List.replicate_add, List.replicate_add,
    List.replicate_add, List.append_assoc (List.replicate _ _ ++ _)]
  refine (headT_kinds digest inst).first fun _ => ReadsKinds.bind ?_ fun t => ?_
  · unfold traceT
    refine (h2 ▸ phasesT_kinds _).bind fun _ => squeezeT_kinds.first fun _ =>
      (timesT_kinds pointT_kinds _).bind fun _ => squeezeT_kinds.first fun _ =>
      squeezeT_kinds.first fun _ => (timesT_kinds pointT_kinds _).bind fun _ =>
      (lookupsT_kinds _).bind fun _ => squeezeT_kinds.first fun _ =>
      (timesT_kinds pointT_kinds _).last fun _ => squeezeT_kinds.map _
  · unfold algebraT
    exact (timesT_kinds pointT_kinds _).bind fun _ => squeezeT_kinds.first fun _ =>
      (timesT_kinds scalarT_kinds _).map _

/-- **The opening argument reads `f_com`, the evaluations at `x3` and `pi`.** -/
theorem openT_kinds (trunc : Bool) (n : ℕ) : ReadsKinds (openT g1 H trunc n)
    ([.g1] ++ (List.replicate n .fr ++ [.g1])) :=
  squeezeT_kinds.first fun _ => squeezeT_kinds.first fun _ => pointT_kinds.bind fun _ =>
    squeezeT_kinds.first fun _ => (timesT_kinds scalarT_kinds _).bind fun _ =>
    squeezeT_kinds.first fun _ => pointT_kinds.map _

/-- **The typed walk has a value exactly on the plan's kinds.**

    In words: too few messages, too many, or one of the wrong kind give `none`; messages of the
    kinds of `planKinds` give a value, whatever they are. Used by `transcript_refines`. -/
theorem transcriptT_isSome [One G] {p : Plan} (hp : PhasesFit p) (digest : Fr r)
    (inst : Array (Fr r)) (ms : List (Msg (Fr r) G)) :
    (transcriptT g1 H p digest inst ms).isSome ↔ ms.map Msg.slot = planKinds p := by
  have hK := (firstT_kinds (g1 := g1) (H := H) hp digest inst).bind fun _ =>
    openT_kinds (g1 := g1) (H := H) p.input.render.truncatedChallenges p.sets.length
  have hk : (List.replicate p.layout.commitmentG1s WireSlot.g1 ++
      List.replicate p.layout.numEvals .fr) ++ ([.g1] ++ (List.replicate p.sets.length .fr ++
        [.g1])) = planKinds p := by
    unfold planKinds
    simp only [List.append_assoc]
    rfl
  rw [hk] at hK
  have hK := hK ⟨Bytes.empty, ms⟩
  constructor
  · intro h
    obtain ⟨rd, h⟩ := Option.isSome_iff_exists.mp h
    unfold transcriptT at h
    obtain ⟨⟨a, s⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b, s'⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h2 h
    have hnil : s'.rest = [] := by
      by_contra hne
      rw [ite_eq_right (by simpa using hne)] at h
      cases h
    have := hK.1 b s' ((StateT.run_bind _ _ _).trans
      (Option.bind_eq_some_iff.mpr ⟨(a, s), h1, h2⟩))
    rwa [hnil, List.map_nil, List.append_nil] at this
  · intro h
    obtain ⟨b, s', hr, e⟩ := hK.2 [] (by rw [List.append_nil]; exact h)
    rw [StateT.run_bind] at hr
    obtain ⟨⟨a, s⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    have hnil : s'.rest = [] := List.map_eq_nil_iff.mp e
    refine Option.isSome_iff_exists.mpr ⟨.ofParts a b, ?_⟩
    rw [transcriptT, h1, Option.bind_eq_bind, Option.bind_some]
    dsimp only at h2 ⊢
    rw [h2, Option.bind_eq_bind, Option.bind_some]
    exact ite_eq_left (by simpa using hnil)

end Midfall.Proofs.Algebra.Stages
