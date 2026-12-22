import Midfall.Proofs.Algebra.Local
import Midfall.Proofs.Algebra.Stages.Quotient.GatesWords
import Midfall.Proofs.Algebra.Stages.TranscriptVPoints

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.LookupEval: expressions inside a body

## Purpose
The bodies of the lookups and of the trash arguments compute expressions of the circuit by lines
`let var3 := addmod(…)`, whose names the generator invents (`Midfall/Ir/Blocks/Quotient/Emit.lean`).
This file says what such lines do inside a body that has variables of its own: what they leave in
their names, and that they hide no variable of the body. Layer: algebra (SPEC §10).

## Main definitions
* `isOuter`: the names that no such line declares: those of the bodies.
* `HelpersIn`: the helpers that some code calls are in the table of functions.
* `compN`: the value of lowered expressions compressed by a challenge.
* `QueriesOk`: every query of an expression has its name and its word.

## Main statements
* `naming_outer`, `scope_dst`, `look_outer`, `live_ne`: the two kinds of names are kept apart.
* `lines_sem`: **the lines of a scope run**, and every name then has the value that the scope says.
* `emit_val`, `compress_val`: **the name of an expression, or of a compressed list, has its value.**
* `lowered_val`, `lowerAll_val`: the value of a lowered expression is `exprT`, of a lowered list
  `compT`, when the store has the block's inputs.

## Proof strategy
The generator's own theorems (`emit_spec`, `compress_spec`, `Midfall/Proofs/Quotient/Names.lean`)
ask that the names of the evaluations be apart from the names outside. A line declares `varN` or
the variable of a column (`a_3`, `f_1`, `i_2`, `c_0`), so the first letter of a name decides
(`isOuter`). From there the values are composed: line by line in a scope, expression by expression
in a list, and `lower_correct` compares with the Reference's evaluation.

## Assumptions
None.

## Not covered
The code around the lines: the other files of this folder. The file uses that `==` on `CommitSlot`
is equality, which `Stages/TranscriptVPoints.lean` derives.

## References
`Midfall/Proofs/Quotient/{Names,Values,Lower}.lean`; Rust
`src/lowering/quotient_numerator/yul_emit.rs` of `proofs/solidity-verifier`; SPEC §7, §10.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientBlock)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

/-! ### Names -/

/-- **A name that no line of an expression binds.** The lines bind `var0`, `a_3`, `f_1`, `i_2`,
    `c_0`; a name with another first letter is not one of them. All names of the bodies around the
    lines are of this kind (`q_lookup_theta`, `r`, `y`). -/
def isOuter (x : String) : Bool :=
  match x.toList with
  | [] => false
  | c :: _ => c ∉ ['a', 'f', 'i', 'c', 'v']

/-- A `varN` is bound by lines. -/
theorem isOuter_qVar (n : Nat) : isOuter (qVar n) = false := by
  simp [isOuter, qVar, idxName, String.toList_append]

/-- So is the variable of a column. -/
theorem isOuter_colVar (k : ColKind) (i : Nat) (rot : Int) : isOuter (colVar k i rot) = false := by
  rw [isOuter, colVar_toList]
  cases k <;> rfl

variable {cs : ConstraintSystem (Fr r)} {L : QLayout}

/-- **The names of the evaluations are apart from outer names**, for any list `O` of them. This is
    the hypothesis `Naming` of the generator's theorems. -/
theorem naming_outer {O : List String} (hO : ∀ x ∈ O, isOuter x = true) :
    Naming (EvalName cs L) O where
  one := evalNaming.one
  var := evalNaming.var
  out := by
    rintro _ w ⟨k, i, rot, rfl, _⟩ h
    exact absurd (hO _ h) (by simp [isOuter_colVar])
  outVar := fun k h => absurd (hO _ h) (by simp [isOuter_qVar])

/-- Lines bind no outer name. -/
theorem scope_dst {O : List String} {m : Nat → U256} {E0 : String → U256} {n : Names}
    (h : Scope (EvalName cs L) O m E0 n) : ∀ s ∈ n.lines, isOuter s.dst = false := by
  intro s hs
  rcases h.dst s hs with ⟨k, -, e⟩ | ⟨w, ⟨k, i, rot, e, -⟩, -⟩ <;> rw [e]
  · exact isOuter_qVar k
  · exact isOuter_colVar k i rot

/-- A name that no step binds keeps its value. -/
theorem stepsDen_other (m : Nat → U256) {x : String} : ∀ (ls : List QStep) (E : String → U256),
    (∀ s ∈ ls, s.dst ≠ x) → stepsDen m ls E x = E x
  | [], _, _ => rfl
  | s :: ls, E, h => by
      rw [stepsDen, stepsDen_other m ls _ fun t ht => h t (by simp [ht]),
        ite_eq_right (h s (by simp))]

/-- An outer name is read past the variables of the lines. -/
theorem look_outer {W V : Vars} {x : String} (hW : ∀ e ∈ W, isOuter e.1 = false)
    (hx : isOuter x = true := by decide) : look (W ++ V) x = look V x :=
  look_append_of_not_mem fun h => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    exact absurd hx (by simp [hW e he])

/-! ### Helpers -/

/-- **The helpers that the lines `c` call are in the table of functions**, as printed. -/
def HelpersIn (C : Ctx) (c : List PCode) : Prop :=
  ∀ f ∈ helpersOf c, C.F.lookup f.name = some (PFn.sig f).2

/-- Code that calls no more needs no more helpers. -/
theorem HelpersIn.mono {C : Ctx} {c c' : List PCode} (h : HelpersIn C c)
    (hs : ∀ x ∈ callsL c', x ∈ callsL c) : HelpersIn C c' := by
  intro f hf
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
  exact h f (List.mem_filter.2 ⟨h1, by simpa using hs _ (by simpa using h2)⟩)

/-- The helpers of the first part of the code. -/
theorem HelpersIn.left {C : Ctx} {a b : List PCode} (h : HelpersIn C (a ++ b)) : HelpersIn C a :=
  h.mono fun _ hx => by rw [callsL_append]; exact List.mem_append_left _ hx

/-- The helpers of the second part. -/
theorem HelpersIn.right {C : Ctx} {a b : List PCode} (h : HelpersIn C (a ++ b)) : HelpersIn C b :=
  h.mono fun _ hx => by rw [callsL_append]; exact List.mem_append_right _ hx

/-- The helpers of one statement of the code. -/
theorem HelpersIn.single {C : Ctx} {c : PCode} {cs : List PCode} (h : HelpersIn C cs)
    (hc : c ∈ cs) : HelpersIn C [c] :=
  h.mono fun _ hx => callsL_mem hc (by simpa [callsL] using hx)

/-- The helpers of the lines in braces. -/
theorem HelpersIn.block {C : Ctx} {l : List PCode} (h : HelpersIn C [.block l]) : HelpersIn C l :=
  h.mono fun _ hx => by simpa [callsL, callsP] using hx

/-- The helper of a line of the code is in the table. -/
theorem HelpersIn.step {C : Ctx} {D : Nat} {ls : List QStep}
    (h : HelpersIn C (ls.map (QStep.toPCode D))) {s : QStep} (hs : s ∈ ls) {f : PFn}
    (hf : s.helper = some f) : C.F.lookup f.name = some (PFn.sig f).2 := by
  have h1 : callsP (s.toPCode D) = [f.name] ∧
      f ∈ [qPow5PF, qLimb7PF false, qLimb7PF true] := by
    cases s with
    | pow5 x a => cases hf; exact ⟨rfl, by simp⟩
    | limb7 w x a0 a1 a2 a3 a4 a5 a6 =>
      cases hf
      exact ⟨rfl, by cases w <;> simp⟩
    | _ => cases hf
  refine h f (List.mem_filter.2 ⟨h1.2, ?_⟩)
  simpa using callsL_mem (List.mem_map_of_mem hs) (h1.1 ▸ List.mem_singleton_self _)

/-! ### The lines of a scope -/

section Lines
variable (C : Ctx) (env : ExecEnv) (ω : Oracle)

/-- **The lines of a scope run.**

    In words: let `n'` be the lines `n` followed by `ls`, and let the variables `V` be those after
    `n`. Then the code of `ls` ends normally in the same store; it declares variables `W`, none with
    an outer name; and every name has the value that the scope `n'` gives it.

    Hypotheses: `h`: the invariant of all the lines; `hr`: `r` is the modulus; `hh`: the helpers
    that the lines call are declared.

    Used wherever a body computes expressions: the inputs and the table of a lookup, a trash
    argument. -/
theorem lines_sem {O : List String} {D : Nat} {E0 : String → U256} {n n' : Names} {ls : List QStep}
    (hl : n'.lines = n.lines ++ ls) {V : Vars} {σ : Store}
    (h : Scope (EvalName cs L) O (dataMem D σ) E0 n') (hr : look V "r" = some rW)
    (hV : ∀ x, valOf V x = valAfter (dataMem D σ) E0 n x)
    (hh : HelpersIn C (ls.map (QStep.toPCode D))) :
    ∃ W, semL C env ω (toACodeL (ls.map (QStep.toPCode D))) V σ = .next (W ++ V) σ ∧
      (∀ e ∈ W, isOuter e.1 = false) ∧
      ∀ x, valOf (W ++ V) x = valAfter (dataMem D σ) E0 n' x := by
  have hd : ∀ s ∈ ls, isOuter s.dst = false := fun s hs => scope_dst h s (by simp [hl, hs])
  obtain ⟨W, h1, h2, h3⟩ := semL_steps C env ω D ls V σ hr fun s hs =>
    ⟨fun e => absurd (hd s hs) (by rw [e]; decide), fun f hf => hh.step hs hf⟩
  refine ⟨W, h1, fun e he => ?_, fun x => ?_⟩
  · have h4 : e.1 ∈ (ls.map QStep.dst).reverse := h2 ▸ List.mem_map_of_mem he
    obtain ⟨s, hs, e1⟩ := List.mem_map.1 (List.mem_reverse.1 h4)
    exact e1 ▸ hd s hs
  · rw [h3, valAfter, hl, stepsDen_append]
    congr 1
    exact funext hV

end Lines

/-! ### The value of lowered expressions -/

/-- **The value of lowered expressions compressed by `c`**: what `compT` is for the expressions of
    the circuit. `m` gives the word at an address. -/
def compN (m : Nat → U256) (c : Fr r) (ns : List NExpr) : Fr r :=
  ns.foldl (fun s n => s * c + n.den r m) 0

/-- **Every query of the expression has its name and its word**: the hypothesis on an expression in
    the generator's theorems. -/
abbrev QueriesOk (cs : ConstraintSystem (Fr r)) (L : QLayout) (m : Nat → U256) (n : NExpr) : Prop :=
  n.All (Query (EvalName cs L) m)

section Emit
variable {O : List String} {m : Nat → U256} {E0 : String → U256}

/-- **The name of an expression has its value.**

    In words: after the lines `n`, print the lines of the expression `e`. The name that comes back
    can be read, has the word of `e`'s value, and all earlier names keep theirs.

    `hO`: the names of the body around the lines are outer names. `h5`: whether fifth powers are
    calls of `q_pow5`; the value is the same. -/
theorem emit_val (hO : ∀ x ∈ O, isOuter x = true) (h5 : Bool) {n : Names} {e : NExpr}
    (h : Scope (EvalName cs L) O m E0 n) (he : QueriesOk cs L m e) :
    Gives (EvalName cs L) O m E0 n ((e.eval h5).emit n) (wd (e.den r m)) := by
  have hc := eval_comp r_frMod h5 he
  have := emit_spec (naming_outer hO) (e.eval h5) h hc.words
  rwa [hc.val] at this

/-- **The name of a compressed list has the compressed value.**

    In words: after the lines `n`, print the lines that compress the list `es` by the challenge `c`,
    which is in the variable `ch` of the body. The name that comes back can be read and has the word
    of `compN m c es`; all earlier names keep their words. The list may be empty: the value is 0.

    Hypotheses: `hc`, `hv`: the body has declared `ch`, with the word of `c`; `h`: the invariant of
    the lines before; `he`: the queries of all expressions have their names and words.

    What it does not say: anything about the code that the lines become; that is `lines_sem`.

    Used by `inputList_sem`, `sharedPrefix_sem`, `lkChunk_adds`, `lkAccLines_sem` and
    `trashTerm_adds`. -/
theorem compress_val (hO : ∀ x ∈ O, isOuter x = true) (h5 : Bool) {ch : String} (hc : ch ∈ O)
    {c : Fr r} (hv : E0 ch = wd c) {n : Names} (h : Scope (EvalName cs L) O m E0 n)
    {es : List NExpr} (he : ∀ e ∈ es, QueriesOk cs L m e) :
    Gives (EvalName cs L) O m E0 n (compress h5 ch es none n) (wd (compN m c es)) := by
  -- Strategy: `compress_spec` gives the value as a fold over words; every step of it is a step of
  -- `compN`, because the words are canonical. First: the challenge still has its word.
  have h1 : valAfter m E0 n ch = wd c := by
    rw [← hv]
    exact stepsDen_other m _ _ fun s hs e => absurd (hO ch hc) (by simp [← e, scope_dst h s hs])
  have := compress_spec (naming_outer hO) h5 ch es (acc := none) (a := 0) h (.inl hc) (by simp)
    (fun _ => rfl) fun e hm => (eval_comp r_frMod h5 (he e hm)).words
  rw [h1] at this
  convert this using 1
  have go : ∀ (l : List NExpr) (s : Fr r), (∀ e ∈ l, QueriesOk cs L m e) →
      wd (l.foldl (fun s n => s * c + n.den r m) s) =
        l.foldl (fun z e => addR (mulR z (wd c)) ((e.eval h5).den m)) (wd s) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons e l ih =>
      intro s hl
      obtain ⟨h2, h3⟩ := List.forall_mem_cons.1 hl
      rw [List.foldl_cons, List.foldl_cons, ih _ h3, (eval_comp r_frMod h5 h2).val]
      congr 1
      exact ((congrArg (addR · _) (wd_mul s c)).trans (wd_add _ _)).symm
  rw [compN, go es 0 he, show wd (0 : Fr r) = 0 by simp [wd]]

/-- **A name that can be read is none of the names that the bodies declare around the lines.** -/
theorem live_ne {n : Names} {x y : String} (hl : Live O n x) (h : Scope (EvalName cs L) O m E0 n)
    (hy : isOuter y = true) (hO : y ∉ O) : x ≠ y := by
  rintro rfl
  rcases hl with h1 | h1
  · exact hO h1
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h1
    simp [scope_dst h s hs] at hy

/-- One more expression at the end. -/
theorem compN_concat (c : Fr r) (es : List NExpr) (e : NExpr) :
    compN m c (es ++ [e]) = compN m c es * c + e.den r m := by simp [compN]

/-- The word of a query is that of its value. -/
theorem word_val {k : ColKind} {i : Nat} {rot : Int} {w : EvalWord}
    (h : QueriesOk cs L m (.col k i rot w)) : m w.addr = wd ((NExpr.col k i rot w).den r m) :=
  (visit_comp r_frMod h).val

end Emit

section Lowered
variable {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)} {σ : Store}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The words of the region `data`, by address. -/
local notation "mem" => dataMem p.quotientMap.dataBase

/-- **An expression that was lowered for generated code has the value `exprT`**, when the inputs are
    in the store.

    In words: let the planner lower the expression `e` of the circuit to `n`. Then the value of `n`,
    with the words of the store, is the Reference's value of `e` with the proof's evaluations; and
    every query of `n` has its name and its word. By `lower_correct` and `evalWords_of_quotIn`. -/
theorem lowered_val (S : QPlanned p vk Q D) (hi : QuotIn p (rd, lg) σ) {e : Expression (Fr r)}
    {n : NExpr} (h : liftQ (lowerN vk.cs p.qWords.toQLayout e) = .ok n) :
    exprT vals e = n.den r (mem σ) ∧ QueriesOk vk.cs p.qWords.toQLayout (mem σ) n := by
  have h : lowerN vk.cs p.qWords.toQLayout e = .ok n := by
    unfold liftQ Except.mapError at h
    split at h <;> cases h
    assumption
  obtain ⟨h1, h2⟩ := lowerN_lower r_frMod h
  obtain ⟨h3, h4⟩ := lower_correct (lt_word r_frMod) (evalWords_of_quotIn S hi) h1
  obtain ⟨h5, h6⟩ := toQ_den r_frMod (m := mem σ)
    (fun a => by rw [← (quotFacts S).base]; rfl) h2 h4
  exact ⟨by rw [exprT, h3]; exact h5, h6⟩

/-- **A list that was lowered has the compressed value `compT`**, for any challenge `c`. As
    `lowered_val`, for the constraints of a trash argument, one input of a lookup, or its table. -/
theorem lowerAll_val (S : QPlanned p vk Q D) (hi : QuotIn p (rd, lg) σ)
    {es : Array (Expression (Fr r))} {ns : List NExpr} (h : lowerAll vk.cs p.qWords es = .ok ns)
    (c : Fr r) :
    compT vals c es = compN (mem σ) c ns ∧
      ∀ n ∈ ns, QueriesOk vk.cs p.qWords.toQLayout (mem σ) n := by
  have h1 := mapM_ok h
  refine ⟨?_, fun n hn => ?_⟩
  · rw [compT, compN]
    generalize (0 : Fr r) = s
    generalize es.toList = l at h1 ⊢
    clear h
    induction h1 generalizing s with
    | nil => rfl
    | cons h2 _ ih => rw [List.foldl_cons, List.foldl_cons, (lowered_val S hi h2).1, ih]
  · obtain ⟨e, -, h2⟩ := forall₂_mem h1 n hn
    exact (lowered_val S hi h2).2

end Lowered

end Midfall.Proofs.Algebra.Stages
