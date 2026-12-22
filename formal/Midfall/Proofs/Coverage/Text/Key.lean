import Midfall.Proofs.Coverage.Text.Lines

/-!
# Midfall.Proofs.Coverage.Text.Key: the text of the key contract passes the text test

## Purpose
The key contract can be printed and read back, for every payload. With the direct quotient
the constants have comments that name the monomials; they are a hypothesis here. Layer: coverage
(SPEC §3).

## Main definitions
* `NotesOk`: the comments of the quotient's constants can be printed.

## Main statements
* `keyPlan_of`: what the success of `KeyPlan.of` says.
* `printable_key`: the contract passes the test, if its name is a name and `NotesOk` holds.

## Proof strategy
The contract has no constant. Its comments are literals, or have a number in them; the words are
printed with 64 digits. The number of the words and their bound are tests of `KeyPlan.of`.

## Assumptions
None beyond the hypotheses.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`;
`Midfall/Gen/KeyContract.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Spec.Text

/-- What `KeyPlan.of` tests. -/
theorem keyPlan_of {name : String} {words : Array Nat} {a b c d : Nat}
    {notes : List (List String × String)} {K : KeyPlan}
    (h : KeyPlan.of name words a b c d notes = .ok K) :
    K.name = name ∧ solIdent name = true ∧ K.size = K.words.size ∧
      K.words.toList.all (· < 2 ^ 256) = true ∧ K.constNotes = notes := by
  unfold KeyPlan.of at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2 h3
  cases h
  refine ⟨rfl, by simpa using h2, not_not.1 h1, ?_, rfl⟩
  rw [List.all_eq_true]
  intro w hw
  rw [Bool.not_eq_true, Array.any_eq_false'] at h3
  have := h3 w (Array.mem_toList_iff.1 hw)
  simpa using this

/-! ### The words -/

/-- One word of the payload. -/
theorem cstOk_word (K : KeyPlan) (i : Nat) {label : String} (h : noteOk label = true) :
    cstOk (asmTable []) true (K.wordC i label) = true := by
  simp only [KeyPlan.wordC, padded, cstOk, exprOk, argsOk, fmtOk, text_ok, h]
  simp

/-- **The comments of the quotient's constants can be printed**: each is a single line that tells
    solc nothing. The interpreter's key has no such comments. -/
def NotesOk (ns : List (List String × String)) : Prop :=
  ∀ n ∈ ns, n.1.all noteOk = true ∧ noteOk n.2 = true

/-- No comments. -/
theorem NotesOk.nil : NotesOk [] := fun _ h => absurd h List.not_mem_nil

/-- The comments of the header's words and of the quotient's words, if those of the constants are
    good. -/
theorem all_labels {K : KeyPlan} (hK : NotesOk K.constNotes) : NotesOk K.labels := by
  have h : ∀ s ∈ headerLabels, noteOk s = true := by
    simp only [headerLabels, g1Parts, g2Labels, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.forall_mem_cons, text_ok, noteOk_append, noteLit, plainLit, List.not_mem_nil,
      false_implies, implies_true]
  intro n hn
  simp only [KeyPlan.labels, List.mem_append, List.mem_replicate, List.mem_map,
    List.mem_range] at hn
  rcases hn with (⟨s, hs, rfl⟩ | ⟨i, -, rfl⟩) | ⟨-, rfl⟩
  · exact ⟨rfl, h s hs⟩
  · rw [List.getD_eq_getElem?_getD]
    cases hi : K.constNotes[i]? with
    | none => exact ⟨rfl, by simp only [Option.getD_none, noteLit]⟩
    | some n => exact hK n (List.mem_of_getElem? hi)
  · exact ⟨rfl, by simp only [noteLit]⟩

/-- A list of trees is good if each tree is. -/
theorem cstsOk_iff {T : Table} {cm : Bool} {l : List Cst} :
    cstsOk T cm l = true ↔ ∀ c ∈ l, cstOk T cm c = true := by
  induction l with
  | nil => simp [cstsOk]
  | cons c l ih => simp [cstsOk, ih]

/-- A list of comments. -/
theorem cstsOk_remark {T : Table} (ls : List String) :
    cstsOk T true (ls.map fun s => .trivia (.comment s)) = ls.all noteOk := by
  induction ls with
  | nil => rfl
  | cons s ls ih => rw [List.map_cons, cstsOk, ih, cstOk, triviaOk, Bool.true_and, List.all_cons]

/-- The commitments of a vector. -/
theorem cstsOk_comms (K : KeyPlan) (first count : Nat) {vec : String} (hv : plain vec = true)
    {comment : Nat → List String} (hc : ∀ j, (comment j).all noteOk = true) :
    cstsOk (asmTable []) true (K.commsC first count vec comment) = true := by
  rw [cstsOk_iff]
  intro c h
  obtain ⟨j, -, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 h with h | h
  · exact cstsOk_iff.1 ((cstsOk_remark _).trans (hc j)) c h
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
    refine cstOk_word K _ (noteOk_plain ?_)
    have : ∀ s ∈ g1Parts, plain s = true := by
      simp only [g1Parts, List.forall_mem_cons, plainLit, List.not_mem_nil, false_implies,
        implies_true, and_self]
    simp only [text_ok, hv, plainLit, this _ (List.getElem_mem hi)]

/-- **The assembly of the key contract's constructor**, if the comments of the constants can be
    printed. -/
theorem cstsOk_key {K : KeyPlan} (hK : NotesOk K.constNotes) :
    cstsOk (asmTable []) true (keyCode K) = true := by
  have h1 : cstsOk (asmTable []) true (K.labels.mapIdx K.labelC).flatten = true := by
    rw [cstsOk_iff]
    intro c h
    obtain ⟨l, hl, h⟩ := List.mem_flatten.1 h
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hl
    obtain ⟨n1, n2⟩ := all_labels hK _ (List.getElem_mem hi)
    rcases List.mem_append.1 h with h | h
    · exact cstsOk_iff.1 ((cstsOk_remark _).trans n1) c h
    · rw [List.mem_singleton.1 h]; exact cstOk_word K i n2
  have h2 := cstsOk_comms K (vkHeaderWords + K.quotientConsts + K.quotientProgram) K.fixedComms
    (vec := "fixed_comms") (by simp only [plainLit]) (comment := fun j =>
      [s!"Fixed-column commitment {j}, stored as one", "EIP-2537 padded uncompressed G1 slot."])
    fun j => by simp only [text_ok]
  have h3 := cstsOk_comms K (vkHeaderWords + K.quotientConsts + K.quotientProgram +
    4 * K.fixedComms) K.permutationComms (vec := "permutation_comms") (by simp only [plainLit])
    (comment := fun j => [s!"Permutation commitment {j}, also a 4-word",
      "EIP-2537 padded uncompressed G1 slot."]) fun j => by simp only [text_ok]
  simp only [keyCode, cstsOk_append, h1, cstsOk, cstOk, exprOk, argsOk, fmtOk, text_ok]
  exact ⟨h2, h3⟩

/-- **The key contract can be read back**, if its name is a name and the comments of its constants
    can be printed. -/
theorem printable_key {K : KeyPlan} (h : solIdent K.name = true) (hK : NotesOk K.constNotes) :
    printable (keyLines K) = true := by
  have ht : constTable (keyLines K) = [] := rfl
  have hn : (namesInScope []).Nodup := by decide +kernel
  rw [printable_eq, ht, decide_eq_true hn, Bool.true_and, readTable, ht]
  simp only [keyLines, keyBanner, List.all_append, text_ok, h, cstsOk_key hK]
end Midfall.Proofs.Coverage.Text
