/- Trial 4. The Rust function is `read_n_loop` of `rust/extract.rs`: the crate's `read_n`
   (`proofs/src/transcript/mod.rs:178-184`) with its closure written as a loop, because Lean refuses
   the translation of the closure.

   Main result: `read_n_same`. If one read of the two transcripts agrees, then `n` reads agree.
   So it says nothing about a single read: that is the hypothesis `hread`.

   How it is proved: induction over the number of reads that are left (`read_n_loop`). -/
import Proto.Rel
open Aeneas Aeneas.Std Result ControlFlow
open Extracted
namespace Proto
open Midfall Midfall.Halo2

/-- The two sides of a read: both give related values and related transcripts, or neither gives a
    value. `RelT` relates the two transcripts; the transcript after a failure is not compared. -/
def SameM {τ α β ε : Type} (RelT : τ → Transcript → Prop) (R : α → β → Prop)
    (x : Result (core.result.Result α ε × τ)) (y : Except Fault (β × Transcript)) : Prop :=
  match y with
  | .ok (b, u) => ∃ a t, x = ok (.Ok a, t) ∧ R a b ∧ RelT t u
  | .error _ => (∃ e t, x = ok (.Err e, t)) ∨ ∃ e, x = fail e

/-- A range that is not empty gives its first number. -/
theorem range_next {i e : Std.Usize} (h : i.val < e.val) :
    ∃ j : Std.Usize, j.val = i.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, e⟩ = ok (some i, ⟨j, e⟩) := by
  have := core.iter.range.IteratorRange.next_UScalar_some_spec (ty := .Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun a b => by simp [core.cmp.impls.PartialOrdUsize.lt]) ⟨i, e⟩ h
  obtain ⟨⟨o, r⟩, hr, h1, h2, h3⟩ := spec_imp_exists this
  obtain ⟨s, e'⟩ := r
  simp only at h1 h2 h3
  subst h1 h3
  exact ⟨s, h2, hr⟩

/-- An empty range gives nothing. -/
theorem range_end {i e : Std.Usize} (h : ¬ i.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, e⟩ = ok (none, ⟨i, e⟩) := by
  have := core.iter.range.IteratorRange.next_UScalar_none_spec (ty := .Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun a b => by simp [core.cmp.impls.PartialOrdUsize.lt]) ⟨i, e⟩ (by simpa using h)
  obtain ⟨⟨o, r⟩, hr, h1, h2⟩ := spec_imp_exists this
  simpa [h1, h2] using hr

/-- `Vec::push` below the largest length. -/
theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w : alloc.vec.Vec α, w.val = v.val ++ [x] ∧ alloc.vec.Vec.push v x = ok w := by
  obtain ⟨w, hw, h'⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v x h)
  exact ⟨w, h', hw⟩

variable {C τ H I O I' O' : Type} (D : transcript.Transcript τ H I O)
  (hD : transcript.Hashable C H I' O') (h : Halo2.Hashable C) (RelT : τ → Transcript → Prop)

/-- The loop, from any point: `m` reads are left. -/
theorem read_n_loop (hread : ∀ t u, RelT t u → SameM RelT (· = ·) (D.read hD t) (u.read h)) :
    ∀ (m : Nat) (i e : Std.Usize) (t : τ) (u : Transcript) (v : alloc.vec.Vec C),
      i.val + m = e.val → v.val.length = i.val → RelT t u →
      SameM RelT (fun w a => w.val.toArray = a)
        (extract.read_n_loop_loop D hD ⟨i, e⟩ t v) (Transcript.readN.go h u v.val.toArray m) := by
  intro m
  induction m with
  | zero =>
    intro i e t u v hm hv ht
    have hn := range_end (i := i) (e := e) (by omega)
    rw [Transcript.readN.go]
    refine ⟨v, t, loop_done ?_, rfl, ht⟩
    simp [extract.read_n_loop_loop.body, hn]
  | succ m ih =>
    intro i e t u v hm hv ht
    obtain ⟨j, hj, hn⟩ := range_next (i := i) (e := e) (by omega)
    have hr := hread t u ht
    rw [Transcript.readN.go]
    cases hu : u.read h with
    | error f =>
      rw [hu] at hr
      rcases hr with ⟨x, t', hr⟩ | ⟨x, hr⟩
      · refine .inl ⟨x, t', loop_done ?_⟩
        simp [extract.read_n_loop_loop.body, hn, hr, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · refine .inr ⟨x, loop_fail ?_⟩
        simp [extract.read_n_loop_loop.body, hn, hr]
    | ok r =>
      obtain ⟨b, u'⟩ := r
      rw [hu] at hr
      obtain ⟨a, t', hr, rfl, ht'⟩ := hr
      obtain ⟨w, hw, hp⟩ := push_ok v a (by scalar_tac)
      have := ih j e t' u' w (by omega) (by simp [hw, hv, hj]) ht'
      rw [show w.val.toArray = v.val.toArray.push a by rw [hw]; simp] at this
      refine cast ?_ this
      congr 1
      refine (loop_cont ?_).symm
      simp [extract.read_n_loop_loop.body, hn, hr, hp, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- **`n` reads agree if one read does**: the translated loop and the port's `readN` return the same
    values and related transcripts, or neither returns values. -/
theorem read_n_same (hread : ∀ t u, RelT t u → SameM RelT (· = ·) (D.read hD t) (u.read h))
    (t : τ) (u : Transcript) (ht : RelT t u) (n : Std.Usize) :
    SameM RelT (fun w a => w.val.toArray = a) (extract.read_n_loop D hD t n) (u.readN h n.val) := by
  have := read_n_loop D hD h RelT hread n.val 0#usize n t u (alloc.vec.Vec.new C) (by simp) (by simp) ht
  simpa [extract.read_n_loop, Transcript.readN] using this
#print axioms read_n_same
end Proto
