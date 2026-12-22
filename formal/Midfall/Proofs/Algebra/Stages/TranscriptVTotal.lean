import Midfall.Proofs.Algebra.Stages.TranscriptCode
import Midfall.Proofs.Algebra.Stages.TranscriptVKey
import Midfall.Proofs.Algebra.Stages.TranscriptVTrace

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptVTotal: the typed walk has a value

## Purpose
Facts on the plan that the transcript needs, and: on messages of the plan's kinds the typed walk
does not fail. Layer: algebra (SPEC §10), part 2, group V1 of docs/STAGES.md.

## Main definitions
* `Eats ks m`: the step `m` reads messages of the kinds `ks`, whatever they are, and does not fail.

## Main statements
* `phasesFit_of`: the phases of the plan fit.
* `schedule_mapG`: the schedule does not look at the commitments.
* `transcriptT_some`: **the typed transcript has a value on messages of the plan's kinds**.

## Proof strategy
Each step of the walk eats its kinds, and a sequence eats the concatenation. The number of points is
that of `LayoutPlan.commitmentG1s`, summed by argument.

## Assumptions
None.

## Not covered
That the walk fails on other messages: `transcriptT_isSome` (`Stages/Transcript/Kinds.lean`).

## References
`Midfall/Gen/MemoryMap.lean` (`commitmentG1s`); docs/STAGES.md §3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (Plan ProtocolPlan QuotientSizes)

/-! ### Facts on the plan -/

/-- **The plan's phases fit.** `ProtocolPlan.ofKey` makes both lists from the key's list of phases,
    and `Plan.of` returns that plan. -/
theorem phasesFit_of {I : GenInput} {q : QuotientSizes} {p : Plan} (hp : Plan.of I q = .ok p) :
    PhasesFit p := by
  unfold PhasesFit
  rw [(checked_of_plan hp).protocol]
  simp [ProtocolPlan.ofKey]

/-- **The schedule does not look at the commitments**: it is the same for the raw key and the typed
    key. With `planKinds_eq_schedule` for `I.vk` this gives `hsch` of
    `transcript_total`. Strategy: the only field that `mapG` changes and the schedule reads is the
    number of the permutation's commitments, in the evaluations and in the queries. -/
theorem schedule_mapG {G G' : Type} (vk : VerifyingKey (Fr r) G) (f : G → G') (F : Features) :
    schedule (vk.mapG f) F = schedule vk F := by
  have hs : (vk.mapG f).permutation.commitments.size = vk.permutation.commitments.size :=
    Array.size_map ..
  have he : Schedule.evalReads (vk.mapG f) F = Schedule.evalReads vk F := by
    unfold Schedule.evalReads
    rw [hs]
    rfl
  have hq : Schedule.queryShape (vk.mapG f) F = Schedule.queryShape vk F := by
    unfold Schedule.queryShape
    rw [hs]
    rfl
  have hp : Schedule.pointSetCount (vk.mapG f) F = Schedule.pointSetCount vk F := by
    unfold Schedule.pointSetCount Schedule.pointSetsAt
    rw [hq]
    rfl
  unfold schedule
  rw [he, hp]
  rfl

/-! ### The typed walk has a value on the plan's kinds -/

section Total

section Rules
variable {F G : Type}

/-- The step `m` reads messages of the kinds `ks`, whatever they are, and does not fail. -/
def Eats {A : Type} (ks : List WireSlot) (m : SpongeM F G A) : Prop :=
  ∀ (st : Bytes) (ms rest : List (Msg F G)), ms.map Msg.slot = ks →
    ∃ a st', m ⟨st, ms ++ rest⟩ = some (a, ⟨st', rest⟩)

/-- A value reads nothing. -/
theorem Eats.pure {A : Type} (a : A) : Eats [] (pure a : SpongeM F G A) := by
  intro st ms rest h
  rw [List.map_eq_nil_iff.mp h]
  exact ⟨a, st, rfl⟩

/-- Two steps read what the first and then the second reads. -/
theorem Eats.bind {A B : Type} {ks ks' : List WireSlot} {m : SpongeM F G A}
    {f : A → SpongeM F G B} (h : Eats ks m) (h' : ∀ a, Eats ks' (f a)) :
    Eats (ks ++ ks') (m >>= f) := by
  intro st ms rest hms
  obtain ⟨m1, m2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hms
  obtain ⟨a, st1, e1⟩ := h st m1 (m2 ++ rest) h1
  obtain ⟨b, st2, e2⟩ := h' a st1 m2 rest h2
  refine ⟨b, st2, ?_⟩
  rw [List.append_assoc]
  exact Option.bind_eq_some_iff.mpr ⟨_, e1, e2⟩

/-- A step that ends reading nothing more. -/
theorem Eats.last {A B : Type} {ks : List WireSlot} {m : SpongeM F G A}
    {f : A → SpongeM F G B} (h : Eats ks m) (h' : ∀ a, Eats [] (f a)) :
    Eats ks (m >>= f) := List.append_nil ks ▸ h.bind h'

/-- The same step `n` times. -/
theorem Eats.times {A : Type} {k : List WireSlot} {m : SpongeM F G A} (h : Eats k m) :
    ∀ n, Eats (List.replicate n k).flatten (timesT m n)
  | 0 => .pure _
  | n + 1 => h.bind fun _ => (h.times n).last fun _ => .pure _

end Rules

variable {q : ℕ} {G : Type} {g1 : G1Codec G} {H : Halo2.Hash}

/-- Absorbing reads no message. -/
theorem Eats.absorb (b : Bytes) : Eats [] (absorbT b : SpongeM (Fr q) G Unit) := by
  intro st ms rest h
  rw [List.map_eq_nil_iff.mp h]
  exact ⟨_, _, rfl⟩

/-- A point. -/
theorem Eats.point : Eats [.g1] (pointT g1 : SpongeM (Fr q) G G) := by
  intro st ms rest h
  match ms, h with
  | [.g1 P], _ => exact ⟨_, _, rfl⟩

/-- `n` points. -/
theorem Eats.points (n : ℕ) :
    Eats (List.replicate n .g1) (timesT (pointT g1) n : SpongeM (Fr q) G (List G)) := by
  have h := Eats.times (Eats.point (q := q) (g1 := g1)) n
  rwa [List.flatten_replicate_singleton] at h

variable [Fact (Nat.Prime q)]

/-- Squeezing reads no message. -/
theorem Eats.squeeze : Eats [] (squeezeT H : SpongeM (Fr q) G (Fr q)) := by
  intro st ms rest h
  rw [List.map_eq_nil_iff.mp h]
  exact ⟨_, _, rfl⟩

/-- A scalar. -/
theorem Eats.scalar : Eats [.fr] (scalarT : SpongeM (Fr q) G (Fr q)) := by
  intro st ms rest h
  match ms, h with
  | [.fr a], _ => exact ⟨_, _, rfl⟩

/-- `n` scalars. -/
theorem Eats.scalars (n : ℕ) :
    Eats (List.replicate n .fr) (timesT scalarT n : SpongeM (Fr q) G (List (Fr q))) := by
  have h := Eats.times (Eats.scalar (q := q) (G := G)) n
  rwa [List.flatten_replicate_singleton] at h

/-- `n` challenges. -/
theorem Eats.squeezes (n : ℕ) :
    Eats [] (timesT (squeezeT H) n : SpongeM (Fr q) G (List (Fr q))) := by
  have h := Eats.times (Eats.squeeze (q := q) (G := G) (H := H)) n
  simpa using h

/-- The user phases read one point for each advice column. -/
theorem Eats.phases : ∀ l : List (ℕ × ℕ),
    Eats (List.replicate (l.map (·.1)).sum .g1) (phasesT g1 H l : SpongeM (Fr q) G _)
  | [] => .pure _
  | (a, c) :: l => by
    rw [List.map_cons, List.sum_cons, List.replicate_add]
    exact (Eats.points a).bind fun _ => (Eats.squeezes c).bind (ks := []) fun _ =>
      (Eats.phases l).last fun _ => .pure _

/-- The public data reads no message. -/
theorem Eats.head [One G] (digest : Fr q) (inst : Array (Fr q)) :
    Eats [] (headT g1 digest inst : SpongeM (Fr q) G Unit) := by
  have h : ∀ l : List (Fr q), Eats [] (l.forM fun v => absorbT (frToInputBE v) :
      SpongeM (Fr q) G Unit) := by
    intro l
    induction l with
    | nil => exact .pure _
    | cons v l ih => exact (Eats.absorb _).bind (ks := []) fun _ => ih
  exact (Eats.absorb _).bind (ks := []) fun _ => (Eats.absorb _).bind (ks := []) fun _ =>
    (Eats.absorb _).bind (ks := []) fun _ => h _

/-- The number of points before the limbs, summed by argument. -/
theorem commitments_count {P : ProtocolPlan}
    (hfit : P.advicePhases.length = P.challengePhases.length) :
    P.commitments.length = (((P.advicePhases.map List.length).zip
      (P.challengePhases.map List.length)).map (·.1)).sum + (P.helpers.length + (P.permSets +
        ((ProtocolPlan.lookupComs 0 P.helpers).length + P.trash))) := by
  rw [List.map_fst_zip (by simp [hfit])]
  simp [ProtocolPlan.commitments, Function.comp_def]

/-- One helper polynomial for each, and one running sum for each lookup. -/
theorem lookupComs_length : ∀ (ns : List ℕ) (l : ℕ),
    (ProtocolPlan.lookupComs l ns).length = ns.sum + ns.length
  | [], _ => rfl
  | n :: ns, l => by
    rw [ProtocolPlan.lookupComs, List.length_append, lookupComs_length ns (l + 1)]
    simp
    omega

/-- **The first half of the walk** reads the commitments, the limbs and the evaluations. -/
theorem Eats.first [One G] {P : ProtocolPlan}
    (hfit : P.advicePhases.length = P.challengePhases.length) (digest : Fr q)
    (inst : Array (Fr q)) :
    Eats (List.replicate (P.commitments.length + P.limbs) .g1 ++
      List.replicate P.evals.length .fr) (firstT g1 H P digest inst) := by
  have ht : Eats (List.replicate P.commitments.length .g1)
      (traceT g1 H P : SpongeM (Fr q) G _) := by
    rw [commitments_count hfit, List.replicate_add, List.replicate_add, List.replicate_add,
      List.replicate_add]
    unfold traceT
    rw [lookupsT_eq g1 P.helpers 0]
    exact (Eats.phases _).bind fun _ => Eats.squeeze.bind (ks := []) fun _ =>
      (Eats.points _).bind fun _ => Eats.squeeze.bind (ks := []) fun _ =>
      Eats.squeeze.bind (ks := []) fun _ => (Eats.points _).bind fun _ =>
      (Eats.points _).bind fun _ => Eats.squeeze.bind (ks := []) fun _ =>
      (Eats.points _).last fun _ => Eats.squeeze.bind (ks := []) fun _ => .pure _
  rw [List.replicate_add, List.append_assoc]
  exact (Eats.head digest inst).bind (ks := []) fun _ => ht.bind fun _ =>
    (Eats.points _).bind fun _ => Eats.squeeze.bind (ks := []) fun _ =>
      (Eats.scalars _).last fun _ => .pure _

/-- **The opening argument** reads a point, a scalar for each point set, and a point. -/
theorem Eats.opening (trunc : Bool) (n : ℕ) :
    Eats ([.g1] ++ List.replicate n .fr ++ [.g1]) (openT g1 H trunc n : SpongeM (Fr q) G _) := by
  rw [List.append_assoc]
  exact Eats.squeeze.bind (ks := []) fun _ => Eats.squeeze.bind (ks := []) fun _ =>
    Eats.point.bind fun _ => Eats.squeeze.bind (ks := []) fun _ =>
    (Eats.scalars n).bind fun _ => Eats.squeeze.bind (ks := []) fun _ =>
    Eats.point.last fun _ => .pure _

/-- **The typed transcript has a value on messages of the plan's kinds.** This is one direction of
    `transcriptT_isSome` (`Stages/Transcript/Kinds.lean`), the one that is needed here. -/
theorem transcriptT_some [One G] {p : Plan} (hfit : PhasesFit p) (digest : Fr q)
    (inst : Array (Fr q)) (ms : List (Msg (Fr q) G)) (hms : ms.map Msg.slot = planKinds p) :
    ∃ rd, transcriptT g1 H p digest inst ms = some rd := by
  have hk : planKinds p = (List.replicate (p.protocol.commitments.length + p.protocol.limbs) .g1 ++
      List.replicate p.protocol.evals.length .fr) ++
      ([.g1] ++ List.replicate p.sets.length .fr ++ [.g1]) := by
    have h1 : p.layout.commitmentG1s = p.protocol.commitments.length + p.protocol.limbs := by
      rw [commitments_count hfit, lookupComs_length, List.map_fst_zip (by simpa using hfit.le)]
      show (p.protocol.advicePhases.map List.length).sum + p.protocol.helpers.length +
        p.protocol.permSets + p.protocol.helpers.sum + p.protocol.helpers.length +
          p.protocol.trash + p.protocol.limbs = _
      omega
    unfold planKinds
    rw [h1, List.append_assoc, List.append_assoc, ← List.append_assoc [WireSlot.g1]]
    rfl
  obtain ⟨m1, m2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp (hms.trans hk)
  obtain ⟨a, s1, e1⟩ := Eats.first (g1 := g1) (H := H) hfit digest inst Bytes.empty m1 m2 h1
  obtain ⟨b, s2, e2⟩ := Eats.opening (g1 := g1) (H := H) p.input.render.truncatedChallenges
    p.sets.length s1 m2 [] h2
  rw [List.append_nil] at e2
  refine ⟨.ofParts a b, ?_⟩
  unfold transcriptT
  exact Option.bind_eq_some_iff.mpr ⟨_, e1, Option.bind_eq_some_iff.mpr ⟨_, e2, rfl⟩⟩

end Total

/-! ### The first halves agree -/

end Midfall.Proofs.Algebra.Stages
