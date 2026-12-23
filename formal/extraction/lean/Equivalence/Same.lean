import Aeneas
import Midfall.Reference.Exec.Transcript

/-!
# The relations between the extracted verifier and the Reference

`docs/EXTRACTION-PLAN.md` §5 (decision 130 of `docs/PLAN.md`). The extracted verifier is the Lean text that
Charon and Aeneas make from the patched Rust crate (`formal/extraction`); the Reference is
`Midfall/Reference`, the port that the certified generator is proved against. This file says what "the
same" means between the two, for a function that reads the transcript.

The two sides differ in three ways, and the relations are built around them:

1. **Failure.** Rust has two ways to fail: an `Err` value, which the caller can handle, and a panic. Aeneas
   writes the first as `.ok (.Err e)` and the second as `.fail e` of its `Result` monad. The Reference writes
   both as `.error` of `Except Fault`, with `Fault.error` for the first and `Fault.panic` for the second (port
   rule R4). The relations keep the two apart: an `Err` is related only to `Fault.error`, and a panic only to
   `Fault.panic`. They do not compare which panic: Aeneas's error codes (`integerOverflow`,
   `assertionFailure`, …) and the Reference's site strings name different things.
2. **The transcript.** An extracted function takes the transcript as a value of its own type `τ` and gives
   back the new value; the Reference runs in `TranscriptM`, a state monad over `Transcript`. The relation
   `RelT` between the two states is a parameter. On an `Err`, Rust also gives back a transcript; the
   Reference gives none, so the relations ask nothing of it.
3. **The values.** Rust's values are Aeneas's types (`alloc.vec.Vec`, `Std.Usize`, …); the Reference's are
   Lean's (`Array`, `Nat`). The relation `R` between the two is a parameter.

The relations are those of `docs/AENEAS-PLAN.md` §4.1, made stronger in one point: there, an error of the
Reference was related to either kind of Rust failure; here, each to its own.
-/

namespace Midfall.Extraction

open Aeneas Aeneas.Std
open Midfall.Halo2 (Transcript TranscriptM Fault tmRead tmReadN)

/-- One run of an extracted function that takes `&mut transcript` and returns `Result<α, ε>`, against
    one run of the Reference.

    In words: if the Reference returns `b` and the transcript `u'`, then Rust returns `Ok a` and a
    transcript `t'`, with `a` related to `b` and `t'` to `u'`. If the Reference fails with the error `e`,
    then Rust returns some `Err e'`, with `e'` related to `e`. If the Reference panics, Rust panics. In no
    case may Rust diverge (`div`), since every case asks for an `.ok` or a `.fail`. -/
def SameRun {τ α β ε : Type} (RelT : τ → Transcript → Prop) (R : α → β → Prop)
    (RelE : ε → Midfall.Halo2.Error → Prop) (r : Result (core.result.Result α ε × τ)) :
    Except Fault (β × Transcript) → Prop
  | .ok (b, u') => ∃ a t', r = .ok (.Ok a, t') ∧ R a b ∧ RelT t' u'
  | .error (.error e) => ∃ e' t', r = .ok (.Err e', t') ∧ RelE e' e
  | .error (.panic _) => ∃ e, r = .fail e

/-- An extracted function `x` that takes `&mut transcript` is the Reference's `y`: from any two related
    transcripts, one run of each is related by `SameRun`. -/
def SameM {τ α β ε : Type} (RelT : τ → Transcript → Prop) (R : α → β → Prop)
    (RelE : ε → Midfall.Halo2.Error → Prop) (x : τ → Result (core.result.Result α ε × τ))
    (y : TranscriptM β) : Prop :=
  ∀ t u, RelT t u → SameRun RelT R RelE (x t) (y.run u)

/-- A pure extracted function without `Err` (its result is `α`, not `Result<α, ε>`), against a pure
    function of the Reference: both return related values, or both fail. As in `SameRun`, the extracted
    side may not diverge. -/
def SameV {α β : Type} (R : α → β → Prop) (x : Result α) (y : Except Fault β) : Prop :=
  match y with
  | .ok b => ∃ a, x = .ok a ∧ R a b
  | .error _ => ∃ e, x = .fail e

/-! ## The Reference's reads, run

`tmRead` and `tmReadN` are `Transcript.read` and `Transcript.readN` lifted into `TranscriptM`. The two
lemmas below take the lift off, so that a proof can work with the plain functions. -/

/-- Running `tmRead h` from `u` is `u.read h`. -/
theorem tmRead_run {β : Type} (h : Midfall.Halo2.Hashable β) (u : Transcript) :
    (tmRead h).run u = u.read h := by
  cases hr : u.read h with
  | error e => simp [tmRead, StateT.run, hr, StateT.lift, Bind.bind, StateT.bind, Except.bind, StateT.get, StateT.set, pure, Except.pure, StateT.pure]
  | ok p => simp [tmRead, StateT.run, hr, StateT.lift, Bind.bind, StateT.bind, Except.bind, StateT.get, StateT.set, pure, Except.pure, StateT.pure]

/-- Running `tmReadN h n` from `u` is `u.readN h n`. -/
theorem tmReadN_run {β : Type} (h : Midfall.Halo2.Hashable β) (n : Nat) (u : Transcript) :
    (tmReadN h n).run u = u.readN h n := by
  cases hr : u.readN h n with
  | error e => simp [tmReadN, StateT.run, hr, StateT.lift, Bind.bind, StateT.bind, Except.bind, StateT.get, StateT.set, pure, Except.pure, StateT.pure]
  | ok p => simp [tmReadN, StateT.run, hr, StateT.lift, Bind.bind, StateT.bind, Except.bind, StateT.get, StateT.set, pure, Except.pure, StateT.pure]

/-- `n` reads in a row from `t`, collected after `acc`: the first read, then the `n - 1` others. -/
theorem readN_go_succ {β : Type} (h : Midfall.Halo2.Hashable β) (t : Transcript) (acc : Array β) (m : Nat) :
    Transcript.readN.go h t acc (m + 1) =
      match t.read h with
      | .ok (v, t2) => Transcript.readN.go h t2 (acc.push v) m
      | .error e => .error e := by
  rw [Transcript.readN.go]
  cases t.read h with
  | error e => rfl
  | ok p => rfl

/-- No read at all returns what was collected, and the same transcript. -/
theorem readN_go_zero {β : Type} (h : Midfall.Halo2.Hashable β) (t : Transcript) (acc : Array β) :
    Transcript.readN.go h t acc 0 = .ok (acc, t) := by
  rw [Transcript.readN.go]

/-! ## Results built from a run

A Reference function often ends with `return f a`, building its result from the value `a` of a call. The
two lemmas below move that `f` from the Reference's side of `SameRun` into the relation. -/

/-- A run of the Reference with its value mapped by `f`, the transcript kept. -/
def mapRun {β γ : Type} (f : β → γ) : Except Fault (β × Transcript) → Except Fault (γ × Transcript)
  | .ok (a, u') => .ok (f a, u')
  | .error e => .error e

/-- Running `do let a ← m; return f a` is running `m` and applying `f` to its value. -/
theorem run_bind_pure {β γ : Type} (m : TranscriptM β) (f : β → γ) (u : Transcript) :
    (do let a ← m; return f a : TranscriptM γ).run u = mapRun f (m.run u) := by
  cases hm : m.run u with
  | error e =>
    simp only [StateT.run] at hm
    simp [StateT.run, Bind.bind, StateT.bind, Except.bind, hm, StateT.pure, Pure.pure, Except.pure, mapRun]
  | ok q =>
    simp only [StateT.run] at hm
    simp [StateT.run, Bind.bind, StateT.bind, Except.bind, hm, StateT.pure, Pure.pure, Except.pure, mapRun]

/-- `SameRun` against a run whose value is then mapped by `f` follows from `SameRun` against the run
    itself, with `f` applied inside the relation. -/
theorem SameRun.map {τ α β γ ε : Type} {RelT : τ → Transcript → Prop} {R : α → γ → Prop}
    {RelE : ε → Midfall.Halo2.Error → Prop} {r : Result (core.result.Result α ε × τ)}
    {y : Except Fault (β × Transcript)} (f : β → γ)
    (h : SameRun RelT (fun a b => R a (f b)) RelE r y) :
    SameRun RelT R RelE r (mapRun f y) := by
  match y, h with
  | .ok (b, u'), h => exact h
  | .error (.error e), h => exact h
  | .error (.panic _), h => exact h

/-- Running `m >>= f`: run `m`, then `f` on its value from the transcript it leaves; an error stops. -/
theorem run_bind {β γ : Type} (m : TranscriptM β) (f : β → TranscriptM γ) (u : Transcript) :
    (m >>= f).run u =
      match m.run u with
      | .ok (a, u') => (f a).run u'
      | .error e => .error e := by
  cases h : m.run u with
  | error e =>
    simp only [StateT.run] at h
    simp [StateT.run, Bind.bind, StateT.bind, Except.bind, h]
  | ok q =>
    simp only [StateT.run] at h
    simp [StateT.run, Bind.bind, StateT.bind, Except.bind, h]

/-- Running `pure x`: `x`, the same transcript. -/
theorem run_pure {β : Type} (x : β) (u : Transcript) :
    (pure x : TranscriptM β).run u = .ok (x, u) := rfl

/-! ## `for` loops of the Reference

A `for x in xs do …` with a `let mut` elaborates to `forIn xs init body`. The two lemmas below run it one
item at a time. -/

/-- Running `forIn` over `a :: l`: the body on `a`, then the rest, unless the body stopped the loop. -/
theorem forIn_cons_run {α σ : Type} (a : α) (l : List α) (b : σ)
    (f : α → σ → TranscriptM (ForInStep σ)) (u : Transcript) :
    (forIn (a :: l) b f).run u =
      match (f a b).run u with
      | .ok (.done b', u') => .ok (b', u')
      | .ok (.yield b', u') => (forIn l b' f).run u'
      | .error e => .error e := by
  rw [List.forIn_cons]
  cases h : (f a b).run u with
  | error e =>
    simp only [StateT.run] at h
    simp [StateT.run, Bind.bind, StateT.bind, Except.bind, h]
  | ok q =>
    obtain ⟨st, u'⟩ := q
    simp only [StateT.run] at h
    cases st <;> simp [StateT.run, Bind.bind, StateT.bind, Except.bind, h, Pure.pure, StateT.pure,
      Except.pure]

/-- Running `forIn` over the empty list: the initial value, the same transcript. -/
theorem forIn_nil_run {α σ : Type} (b : σ) (f : α → σ → TranscriptM (ForInStep σ)) (u : Transcript) :
    (forIn ([] : List α) b f).run u = .ok (b, u) := by
  simp [StateT.run, Pure.pure, StateT.pure, Except.pure]

end Midfall.Extraction
