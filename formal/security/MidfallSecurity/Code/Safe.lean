import Midfall.Proofs.Algebra.Schedule.Reads

/-!
# Code.Safe: "this computation panics only at these sites"

## What this file is
A small program logic for the failures of the Reference verifier, the dual of the main package's
`Reads` (`Proofs/Algebra/Schedule/Reads.lean`), which says nothing of failing runs. The
judgement `Safe S m Q` says: from every transcript state, the computation `m` either succeeds
with a value that satisfies `Q`, or fails with an ordinary error (`Fault.error`), or panics at a
site in `S`. `SafeE S Q r` says the same of one result `r : Except Fault β`.

## What it is for
T10 (`Statements.NoPanic`, chapter `docs/security/J-code.md`). Each stage of `Verifier.prepare`
is shown `Safe` for the sites it may panic at; the postcondition carries the sizes that a later
stage needs to exclude its own panic sites.

## Where it sits
Imports only `Proofs/Algebra/Schedule/Reads.lean` (for `tmReadN`'s size, `Reads.readN`).
Imported by every other file of `Code/`.

## The main declarations
`SafeE`, `Safe`; closure rules `SafeE.bind`, `SafeE.mapM`, `SafeE.foldlM`, `Safe.bind`,
`Safe.lift`, `Safe.foldlM`, `Safe.mapM`, `Safe.forIn`, `Safe.forInYield`, `SafeE.mapExcept`; the primitives `Safe.read`,
`Safe.readN`, `Safe.common`, `Safe.squeeze`.

## How to read it
`S` is a predicate on site strings: `fun _ => False` for "no panic at all". A postcondition is
needed because later sites depend on earlier values (the number of advice evaluations decides
whether a gate's query index is in range). The rule for binds hands it on; the rules for loops
take an invariant over the elements already visited, as `Reads.foldlM` does.

## What it does not do
No claim about which runs succeed. No claim about the transcript state after a run.

## Trust
No `sorry`, no axiom.
-/

set_option autoImplicit false

namespace Midfall.Security.Code

open Midfall Midfall.Halo2 Midfall.Lowering

variable {α β γ : Type}

/-! ### One result -/

/-- **A result that panics only at a site in `S`**, and whose value, when there is one,
    satisfies `Q`. An ordinary error (`Fault.error`) is always allowed. -/
def SafeE (S : String → Prop) (Q : β → Prop) : Except Fault β → Prop
  | .ok b => Q b
  | .error (.panic s) => S s
  | .error (.error _) => True

/-- The panic of a `SafeE` result is at a site of `S`. -/
theorem SafeE.site {S : String → Prop} {Q : β → Prop} {r : Except Fault β} {s : String}
    (h : SafeE S Q r) (hr : r = .error (.panic s)) : S s := by
  subst hr; exact h

/-- The value of a `SafeE` result satisfies `Q`. -/
theorem SafeE.value {S : String → Prop} {Q : β → Prop} {r : Except Fault β} {b : β}
    (h : SafeE S Q r) (hr : r = .ok b) : Q b := by
  subst hr; exact h

/-- A value that satisfies `Q`. -/
theorem SafeE.ok {S : String → Prop} {Q : β → Prop} {b : β} (h : Q b) :
    SafeE S Q (.ok b) := h

/-- An ordinary error. -/
theorem SafeE.error {S : String → Prop} {Q : β → Prop} (e : Error) :
    SafeE S Q (.error (.error e)) := trivial

/-- A panic at an allowed site. -/
theorem SafeE.panic {S : String → Prop} {Q : β → Prop} {s : String} (h : S s) :
    SafeE S Q (.error (.panic s)) := h

/-- A result with a value is safe for any `S` once the value satisfies `Q`. -/
theorem SafeE.of_ok {S : String → Prop} {Q : β → Prop} {r : Except Fault β}
    (h : ∀ b, r = .ok b → Q b) (hn : ∀ s, r ≠ .error (.panic s)) : SafeE S Q r := by
  cases r with
  | ok b => exact h b rfl
  | error e =>
      cases e with
      | panic s => exact absurd rfl (hn s)
      | error e => trivial

/-- A weaker postcondition and more allowed sites. -/
theorem SafeE.imp {S S' : String → Prop} {Q Q' : β → Prop} {r : Except Fault β}
    (h : SafeE S Q r) (hS : ∀ s, S s → S' s) (hQ : ∀ b, Q b → Q' b) : SafeE S' Q' r := by
  cases r with
  | ok b => exact hQ b h
  | error e =>
      cases e with
      | panic s => exact hS s h
      | error e => trivial

/-- **Sequencing in `Except Fault`**: the second computation is analysed under the postcondition
    of the first. -/
theorem SafeE.bind {S : String → Prop} {Q₁ : α → Prop} {Q : β → Prop} {r : Except Fault α}
    {f : α → Except Fault β} (hr : SafeE S Q₁ r) (hf : ∀ a, Q₁ a → SafeE S Q (f a)) :
    SafeE S Q (r >>= f) := by
  cases r with
  | ok a => exact hf a hr
  | error e =>
      cases e with
      | panic s => exact hr
      | error e => trivial

/-- **A map in `Except Fault`**: each element gives a value related to it by `R`. -/
theorem SafeE.mapM {S : String → Prop} {R : α → β → Prop} {f : α → Except Fault β}
    (l : List α) (hf : ∀ x ∈ l, SafeE S (R x) (f x)) :
    SafeE S (List.Forall₂ R l) (l.mapM f) := by
  induction l with
  | nil => exact SafeE.ok .nil
  | cons a l ih =>
      rw [List.mapM_cons]
      refine SafeE.bind (hf a List.mem_cons_self) fun b hb => ?_
      refine SafeE.bind (ih fun x hx => hf x (List.mem_cons_of_mem a hx)) fun bs hbs => ?_
      exact SafeE.ok (.cons hb hbs)

/-- **A left fold in `Except Fault`**, with an invariant over the elements visited so far. -/
theorem SafeE.foldlM {S : String → Prop} {f : β → α → Except Fault β} {I : List α → β → Prop}
    (l : List α) {init : β} (h0 : I [] init)
    (hf : ∀ pre x b, x ∈ l → I pre b → SafeE S (I (pre ++ [x])) (f b x)) :
    SafeE S (I l) (l.foldlM f init) := by
  -- Induction on the list, with the visited part generalised.
  suffices H : ∀ (l pre : List α) (init : β), I pre init →
      (∀ pre x b, x ∈ l → I pre b → SafeE S (I (pre ++ [x])) (f b x)) →
      SafeE S (I (pre ++ l)) (l.foldlM f init) by
    simpa using H l [] init h0 hf
  intro l
  induction l with
  | nil => intro pre init h0 _; exact SafeE.ok (by simpa using h0)
  | cons a l ih =>
      intro pre init h0 hf
      rw [List.foldlM_cons]
      refine SafeE.bind (hf pre a init List.mem_cons_self h0) fun b hb => ?_
      simpa using ih (pre ++ [a]) b hb fun pre x b hx => hf pre x b (List.mem_cons_of_mem a hx)

/-- Relating one more element at the end. -/
theorem forall₂_snoc {R : α → β → Prop} {l : List α} {l' : List β} {a : α} {b : β}
    (h : List.Forall₂ R l l') (hab : R a b) : List.Forall₂ R (l ++ [a]) (l' ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

/-- What a relation says of every right-hand element. -/
theorem forall₂_right {R : α → β → Prop} {P : β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (hR : ∀ a b, R a b → P b) : ∀ b ∈ l', P b := by
  induction h with
  | nil => intro b hb; cases hb
  | cons h _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hR _ _ h
      · exact ih b hb

/-- **`mapExceptArray`** (the port's `Array.mapM` in `Except Fault`): each element gives a value
    related to it by `R`. -/
theorem SafeE.mapExcept {S : String → Prop} {R : α → β → Prop} {f : α → Except Fault β}
    (xs : Array α) (hf : ∀ x ∈ xs.toList, SafeE S (R x) (f x)) :
    SafeE S (fun ys => List.Forall₂ R xs.toList ys.toList) (Midfall.Halo2.mapExceptArray f xs) := by
  -- The loop `go` with its accumulator: the accumulator's elements are related to the visited
  -- prefix.
  unfold Midfall.Halo2.mapExceptArray
  suffices H : ∀ (l pre : List α) (acc : Array β), List.Forall₂ R pre acc.toList →
      (∀ x ∈ l, SafeE S (R x) (f x)) →
      SafeE S (fun ys => List.Forall₂ R (pre ++ l) ys.toList) (Midfall.Halo2.mapExceptArray.go f l acc) by
    simpa using H xs.toList [] #[] .nil hf
  intro l
  induction l with
  | nil => intro pre acc h _; simp only [Midfall.Halo2.mapExceptArray.go]; exact SafeE.ok (by simpa using h)
  | cons a l ih =>
      intro pre acc h hf
      simp only [Midfall.Halo2.mapExceptArray.go]
      refine SafeE.bind (hf a List.mem_cons_self) fun b hb => ?_
      have := ih (pre ++ [a]) (acc.push b)
        (by simpa using forall₂_snoc h hb)
        fun x hx => hf x (List.mem_cons_of_mem a hx)
      simpa using this

/-! ### Computations on the transcript -/

/-- **From every state, `m` panics only at a site in `S`**, and its value, when there is one,
    satisfies `Q`. -/
def Safe (S : String → Prop) (m : TranscriptM α) (Q : α → Prop) : Prop :=
  ∀ t : Transcript, SafeE S (fun r : α × Transcript => Q r.1) (m.run t)

/-- A weaker postcondition and more allowed sites. -/
theorem Safe.imp {S S' : String → Prop} {m : TranscriptM α} {Q Q' : α → Prop}
    (h : Safe S m Q) (hS : ∀ s, S s → S' s) (hQ : ∀ a, Q a → Q' a) : Safe S' m Q' :=
  fun t => (h t).imp hS fun r hr => hQ r.1 hr

/-- Returning a value. -/
theorem Safe.pure {S : String → Prop} {Q : α → Prop} {a : α} (h : Q a) :
    Safe S (StateT.pure a) Q := fun _ => h

/-- Returning a value, written with `Pure.pure`. -/
theorem Safe.pure' {S : String → Prop} {Q : α → Prop} {a : α} (h : Q a) :
    Safe S (Pure.pure a : TranscriptM α) Q := fun _ => h

/-- **Sequencing**: the second computation is analysed under the postcondition of the first. -/
theorem Safe.bind {S : String → Prop} {m : TranscriptM α} {f : α → TranscriptM β}
    {Q₁ : α → Prop} {Q : β → Prop} (hm : Safe S m Q₁) (hf : ∀ a, Q₁ a → Safe S (f a) Q) :
    Safe S (m >>= f) Q := by
  intro t
  show SafeE S _ (m t >>= fun q : α × Transcript => f q.1 q.2)
  exact SafeE.bind (hm t) fun q hq => hf q.1 hq q.2

/-- A computation outside the transcript. -/
theorem Safe.lift {S : String → Prop} {r : Except Fault α} {Q : α → Prop} (h : SafeE S Q r) :
    Safe S (StateT.lift r) Q := by
  intro t
  show SafeE S _ (r >>= fun a => .ok (a, t))
  exact SafeE.bind h fun a ha => SafeE.ok ha

/-- An ordinary error. -/
theorem Safe.throwError {S : String → Prop} {Q : α → Prop} (e : Error) :
    Safe S (throw (Fault.error e) : TranscriptM α) Q := fun _ => trivial

/-- A panic at an allowed site. -/
theorem Safe.throwPanic {S : String → Prop} {Q : α → Prop} {s : String} (h : S s) :
    Safe S (throw (Fault.panic s) : TranscriptM α) Q := fun _ => h

/-- **A check that throws an ordinary error**: only the branch that goes on matters, and there
    the check has passed. This is the shape `do if c then throw e; k` elaborates to. -/
theorem Safe.guardWhen {S : String → Prop} {c : Prop} [Decidable c] {e : Error}
    {k : TranscriptM β} {Q : β → Prop} (hk : ¬ c → Safe S k Q) :
    Safe S (if c then ((MonadExcept.throw (Fault.error e) : TranscriptM γ) >>= fun _ => k)
      else k) Q := by
  split
  · intro t; trivial
  · rename_i h; exact hk h

/-- The same with the branches the other way round (`unless c do throw e; k`). -/
theorem Safe.guard' {S : String → Prop} {c : Prop} [Decidable c] {e : Error}
    {k : TranscriptM β} {Q : β → Prop} (hk : c → Safe S k Q) :
    Safe S (if c then k
      else ((MonadExcept.throw (Fault.error e) : TranscriptM γ) >>= fun _ => k)) Q := by
  split
  · rename_i h; exact hk h
  · intro t; trivial

/-- Reading the state. -/
theorem Safe.get {S : String → Prop} : Safe S (StateT.get : TranscriptM Transcript)
    (fun _ => True) := fun _ => trivial

/-- Writing the state. -/
theorem Safe.set {S : String → Prop} (t : Transcript) :
    Safe S (StateT.set t : TranscriptM PUnit) (fun _ => True) := fun _ => trivial

/-- **A left fold**, with an invariant over the elements visited so far. -/
theorem Safe.foldlM {S : String → Prop} {f : β → α → TranscriptM β} {I : List α → β → Prop}
    (l : List α) {init : β} (h0 : I [] init)
    (hf : ∀ pre x b, x ∈ l → I pre b → Safe S (f b x) (I (pre ++ [x]))) :
    Safe S (l.foldlM f init) (I l) := by
  suffices H : ∀ (l pre : List α) (init : β), I pre init →
      (∀ pre x b, x ∈ l → I pre b → Safe S (f b x) (I (pre ++ [x]))) →
      Safe S (l.foldlM f init) (I (pre ++ l)) by
    simpa using H l [] init h0 hf
  intro l
  induction l with
  | nil => intro pre init h0 _; exact Safe.pure (by simpa using h0)
  | cons a l ih =>
      intro pre init h0 hf
      rw [List.foldlM_cons]
      refine (hf pre a init List.mem_cons_self h0).bind fun b hb => ?_
      simpa using ih (pre ++ [a]) b hb fun pre x b hx => hf pre x b (List.mem_cons_of_mem a hx)

/-- **A left fold** whose invariant does not depend on the visited elements. -/
theorem Safe.foldlM' {S : String → Prop} {f : β → α → TranscriptM β} {I : β → Prop}
    (l : List α) {init : β} (h0 : I init) (hf : ∀ x b, x ∈ l → I b → Safe S (f b x) I) :
    Safe S (l.foldlM f init) I :=
  Safe.foldlM (I := fun _ b => I b) l h0 fun _ x b hx hb => hf x b hx hb

/-- **A map**: each element gives a value related to it by `R`. -/
theorem Safe.mapM {S : String → Prop} {f : α → TranscriptM β} {R : α → β → Prop}
    (l : List α) (hf : ∀ x ∈ l, Safe S (f x) (R x)) :
    Safe S (l.mapM f) (List.Forall₂ R l) := by
  induction l with
  | nil => exact Safe.pure .nil
  | cons a l ih =>
      rw [List.mapM_cons]
      refine (hf a List.mem_cons_self).bind fun b hb => ?_
      exact (ih fun x hx => hf x (List.mem_cons_of_mem a hx)).bind fun bs hbs =>
        Safe.pure (.cons hb hbs)

/-- **A `for` loop over a list**, with an invariant on the state of the loop. -/
theorem Safe.forIn {S : String → Prop} {f : α → β → TranscriptM (ForInStep β)} {I : β → Prop}
    (l : List α) {init : β} (h0 : I init)
    (hf : ∀ x b, x ∈ l → I b → Safe S (f x b) fun r => I r.value) :
    Safe S (forIn l init f) I := by
  induction l generalizing init with
  | nil => exact Safe.pure h0
  | cons a l ih =>
      rw [List.forIn_cons]
      refine (hf a init List.mem_cons_self h0).bind fun r hr => ?_
      cases r with
      | done b => exact Safe.pure hr
      | yield b => exact ih hr fun x b hx hb => hf x b (List.mem_cons_of_mem a hx) hb

/-- **A `for` loop whose body always goes on**, with an invariant over the elements visited so
    far: the body at `x`, after the prefix `pre`, yields a state that satisfies the invariant at
    `pre ++ [x]`. -/
theorem Safe.forInYield {S : String → Prop} {f : α → β → TranscriptM (ForInStep β)}
    {I : List α → β → Prop} (l : List α) {init : β} (h0 : I [] init)
    (hf : ∀ pre x suf b, l = pre ++ x :: suf → I pre b →
      Safe S (f x b) fun r => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b') :
    Safe S (ForIn.forIn l init f) (I l) := by
  -- Induction on the unvisited suffix, with the visited prefix generalised.
  suffices H : ∀ (suf pre : List α) (b : β), l = pre ++ suf → I pre b →
      Safe S (ForIn.forIn suf b f) (I l) by
    exact H l [] init rfl h0
  intro suf
  induction suf with
  | nil => intro pre b hl hb; exact Safe.pure (by simpa [hl] using hb)
  | cons x suf ih =>
      intro pre b hl hb
      rw [List.forIn_cons]
      refine (hf pre x suf b hl hb).bind fun r hr => ?_
      obtain ⟨b', rfl, hb'⟩ := hr
      exact ih (pre ++ [x]) b' (by simp [hl]) hb'

/-- The element of `List.range k` after a prefix `pre` is `pre.length`, and it is below `k`. -/
theorem range_eq_append {k x : Nat} {pre suf : List Nat}
    (h : List.range k = pre ++ x :: suf) : x = pre.length ∧ pre.length < k := by
  have hk : pre.length < k := by
    have := congrArg List.length h
    simp at this; omega
  have := congrArg (·[pre.length]?) h
  simp only [List.getElem?_range hk, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at this
  exact ⟨this.symm, hk⟩

/-- **A `for` loop over an array.** -/
theorem Safe.forInArray {S : String → Prop} {f : α → β → TranscriptM (ForInStep β)}
    {I : β → Prop} (as : Array α) {init : β} (h0 : I init)
    (hf : ∀ x b, x ∈ as.toList → I b → Safe S (f x b) fun r => I r.value) :
    Safe S (ForIn.forIn as init f) I := by
  rw [← Array.forIn_toList]
  exact Safe.forIn as.toList h0 hf

/-! ### The primitives: no transcript operation panics -/

/-- `Transcript.read` fails only with an ordinary error. -/
theorem read_safe {T : Type} (h : Halo2.Hashable T) (t : Transcript) (S : String → Prop) :
    SafeE S (fun _ => True) (t.read h) := by
  unfold Transcript.read
  split
  · trivial
  · split
    · trivial
    · trivial

/-- `Transcript.readN` fails only with an ordinary error, and returns its accumulator with `n`
    more entries. -/
theorem readN_safe {T : Type} (h : Halo2.Hashable T) (S : String → Prop) :
    ∀ (n : Nat) (t : Transcript) (acc : Array T),
      SafeE S (fun r => r.1.size = acc.size + n) (Transcript.readN.go h t acc n) := by
  intro n
  induction n with
  | zero => intro t acc; simp only [Transcript.readN.go]; exact SafeE.ok rfl
  | succ n ih =>
      intro t acc
      simp only [Transcript.readN.go]
      refine SafeE.bind (read_safe h t S) fun q _ => ?_
      refine (ih q.2 (acc.push q.1)).imp (fun _ h => h) fun r hr => ?_
      rw [hr, Array.size_push]; omega

/-- **Reading one value** never panics. -/
theorem Safe.read {S : String → Prop} {T : Type} (h : Halo2.Hashable T) :
    Safe S (tmRead h) (fun _ => True) := by
  intro t
  cases t with
  | mk st buf pos hash log =>
      rw [Midfall.Halo2.tmRead_run_fields]
      exact (read_safe h _ S).imp (fun _ h => h) fun _ _ => trivial

/-- **Reading `n` values** never panics, and the result has `n` entries. -/
theorem Safe.readN {S : String → Prop} {T : Type} (h : Halo2.Hashable T) (n : Nat) :
    Safe S (tmReadN h n) (fun vs => vs.size = n) := by
  intro t
  cases t with
  | mk st buf pos hash log =>
      rw [Midfall.Halo2.tmReadN_run_fields]
      exact (readN_safe h S n _ #[]).imp (fun _ h => h) fun r hr => by simpa using hr

/-- **Absorbing a value** never fails. -/
theorem Safe.common {S : String → Prop} {T : Type} (h : Halo2.Hashable T) (v : T) :
    Safe S (tmCommon h v) (fun _ => True) := by
  intro t
  cases t with
  | mk st buf pos hash log =>
      rw [Midfall.Halo2.tmCommon_run_fields]
      trivial

/-- **Squeezing a challenge** never fails. -/
theorem Safe.squeeze {S : String → Prop} {p : ℕ} [Fact (Nat.Prime p)] :
    Safe S (tmSqueezeChallenge (p := p)) (fun _ => True) := by
  intro t
  cases t with
  | mk st buf pos hash log =>
      rw [Midfall.Halo2.tmSqueeze_run_fields]
      trivial

end Midfall.Security.Code
