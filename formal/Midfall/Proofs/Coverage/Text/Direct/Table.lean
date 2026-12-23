import Midfall.Proofs.Coverage.Text.Code
import Midfall.Proofs.Coverage.Text.Direct.Names
import Midfall.Proofs.Quotient.Direct.Program
import Midfall.Proofs.Text.Lines

/-!
# Midfall.Proofs.Coverage.Text.Direct.Table: the constants of the direct quotient can be declared

## Purpose
The direct quotient adds a list of constants to the verifier's own: `named D`, printed as
`constants D`. This file proves that Solidity accepts them: no name occurs twice, none is a name of
the other sections, each is an identifier, and each line reads back as its name and its value.
Layer: coverage (SPEC §3).

## Main definitions
* `Entries D T`: the table `T` gives every name of the direct quotient its value.

## Main statements
* `named_nodup`: **no name occurs twice.**
* `nameParts_cap`: each name starts with a capital letter and is an identifier.
* `nameParts_kind`: each name is of a kind of the direct quotient, so it is no name of another
  section.
* `constOk_constants`: each declaration reads back.
* `mem_*`: what is in the list.

## Proof strategy
The list has nine parts, one for each kind of names. The first letters of a name tell its kind
(`kindOf`), so names from two parts differ. Inside a part the names differ because each belongs to
one thing (`Names.lean`) and the things are different: the lists of the program are made with
`eraseDups`, and the vectors are different by `Clean`.

## Assumptions
The program is clean (`Midfall.Gen.Direct.Clean`), which `clean_program` proves of every program.

## Not covered
The code that reads the constants: `Midfall.Proofs.Coverage.Text.Direct.Tree`.

## References
PLAN §3, decision 107; ADR 0009; SPEC §9 ("Text").
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text.Direct
open Midfall.Ir Midfall.Halo2 Midfall.Gen Midfall.Gen.Direct Midfall.Gen.Quotient
open Midfall.Spec.Text Midfall.Proofs

/-! ### Lists without repetitions -/

/-- **Names of different kinds**: a list in parts has no name twice, if no part has one twice, and
    the kinds of the parts are different. A part is its kind with its names and values. -/
theorem nodup_parts : ∀ (ls : List (Nat × List (String × Nat))),
    (ls.map (·.1)).Nodup → (∀ l ∈ ls, (l.2.map (·.1)).Nodup) →
    (∀ l ∈ ls, ∀ a ∈ l.2, kindOf a.1.toList = l.1) → ((ls.flatMap (·.2)).map (·.1)).Nodup
  | [], _, _, _ => by simp
  | l :: ls, hk, hn, hc => by
      simp only [List.map_cons, List.nodup_cons] at hk
      rw [List.flatMap_cons, List.map_append, List.nodup_append']
      refine ⟨hn l (by simp), nodup_parts ls hk.2 (fun l' h => hn l' (by simp [h]))
        (fun l' h => hc l' (by simp [h])), ?_⟩
      intro x h1 h2
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
      obtain ⟨b, hb, he⟩ := List.mem_map.1 h2
      obtain ⟨l', hl', hb⟩ := List.mem_flatMap.1 hb
      have e1 := hc l (by simp) a ha
      have e2 := hc l' (by simp [hl']) b hb
      rw [he, e1] at e2
      exact hk.1 (e2 ▸ List.mem_map_of_mem hl')

/-- Names of a list are different, if a name belongs to one element. -/
theorem nodup_names {α : Type} {f : α → String} {l : List α} (hl : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup :=
  List.Nodup.map_on h hl

/-! ### The parts of the list -/

section
variable {p : ℕ} (D : Placed p)

/-- **The names and their values in nine parts**, each with the number of its kind. -/
def nameParts : List (Nat × List (String × Nat)) :=
  [(1, D.P.cols.zipIdx.map fun c => (targetName (.sel c.2), D.A.sel + 32 * c.2)),
   (2, [("Q_MAIN_ACC", D.A.numer), ("Q_R_MPTR", D.msmAddr 1), ("Y_POW_MPTR", D.A.spow)]),
   (3, (List.range D.P.m).map fun k => (idxName "YP_" k, D.A.spow + 32 * k)),
   (4, (usedReads D).map fun s => (s.name, D.addr s)),
   (5, D.P.vectors.map fun v => (D.P.vecName v, D.vecAddr v)),
   (6, D.P.tables.map fun t => (tableName t, D.tableAddr t)),
   (7, D.P.runs.map fun c => (D.P.runName c, D.runAddr c)),
   (8, D.P.pool.map fun c => (D.P.constName c, D.poolAddr c)),
   (9, D.P.smalls.map fun c => (D.P.constName c, c.val))]

/-- The parts are the list, without the comments. -/
theorem nameParts_flat :
    (nameParts D).flatMap (·.2) = (named D).map fun n => (n.name, n.val) := by
  simp only [nameParts, named, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc, List.map_append, List.map_map, List.map_cons, List.map_nil]
  rfl

/-! ### What the lists of a clean program are -/

variable {D}

/-- **The vectors**: different from each other, each with a column, the shifted ones in their own
    list. -/
theorem vectors_ok (h : Clean D.P) : D.P.vectors.Nodup ∧
    ∀ v ∈ D.P.vectors, 0 < v.len ∧ (v.shift.isSome = true → v ∈ D.P.shifted) := by
  have hs : ∀ v ∈ D.P.shifted, v.shift.isSome = true ∧ v.base ∈ D.P.bases := by
    intro v hv
    simp only [DProgram.shifted, List.mem_eraseDups, List.mem_filter, List.mem_flatMap] at hv
    obtain ⟨⟨g, hg, hv⟩, h'⟩ := hv
    exact ⟨h', (h.vecs g hg).1 v hv⟩
  refine ⟨List.nodup_append'.2 ⟨h.nodup.filter _, nodup_eraseDups _, ?_⟩, ?_⟩
  · intro v h1 h2
    have := (h.base v (List.mem_filter.1 h1).1).1
    have := (hs v h2).1
    simp_all
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨h1, h2⟩ := h.base v (List.mem_filter.1 hv).1
      exact ⟨by omega, by simp [h1]⟩
    · exact ⟨by have := (h.base _ (hs v hv).2).2; simp only [Limbs.base] at this; omega,
        fun _ => hv⟩

/-- **The tables**: their vectors have columns and no shift. -/
theorem tables_ok (h : Clean D.P) : ∀ t ∈ D.P.tables,
    0 < t.2.1.len ∧ 0 < t.2.2.len ∧ t.2.1.shift = none ∧ t.2.2.shift = none := by
  intro t ht
  simp only [DProgram.tables, List.mem_eraseDups, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨g, hg, u, hu, rfl⟩ := ht
  obtain ⟨h1, h2⟩ := (h.vecs g hg).2 u hu
  have := h.base _ h1
  have := h.base _ h2
  exact ⟨by simp only; omega, by simp only; omega, by simp_all, by simp_all⟩

/-- A constant of the key's table is a large one, a small one is not. -/
theorem pool_pooled {c : Fr p} (h : c ∈ D.P.pool) : DProgram.pooled c = true := by
  simp only [DProgram.pool, List.mem_eraseDups, List.mem_filter] at h; exact h.2
@[inherit_doc pool_pooled]
theorem smalls_pooled {c : Fr p} (h : c ∈ D.P.smalls) : DProgram.pooled c = false := by
  simp only [DProgram.smalls, List.mem_eraseDups, List.mem_filter] at h; simpa using h.2

/-- **The kind of each name is the number of its part.** -/
theorem nameParts_kind : ∀ l ∈ nameParts D, ∀ a ∈ l.2, kindOf a.1.toList = l.1 := by
  simp only [nameParts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, List.forall_mem_map]
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c _; simp [targetName, String.toList_append, toString_string, kindOf]
  · intro k _; simp [idxName, String.toList_append, kindOf]
  · intro s _; cases s <;> simp [Read.name, String.toList_append, toString_string, kindOf]
  · intro v _
    simp only [DProgram.vecName]
    split
    · simp [String.toList_append, toString_string, kindOf]
    · split <;> simp [String.toList_append, toString_string, kindOf]
  · intro t _; simp [tableName, String.toList_append, toString_string, kindOf]
  · rintro ⟨k, c⟩ _
    cases k <;> simp [DProgram.runName, String.toList_append, toString_string, kindOf]
  · intro c hc
    simp [DProgram.constName, pool_pooled hc, String.toList_append, toString_string, kindOf]
  · intro c hc
    simp [DProgram.constName, smalls_pooled hc, String.toList_append, kindOf]

/-- **No name of the direct quotient occurs twice.** -/
theorem named_nodup [NeZero p] (h : Clean D.P) : ((named D).map (·.name)).Nodup := by
  have e : (named D).map (·.name) = ((nameParts D).flatMap (·.2)).map (·.1) := by
    rw [nameParts_flat, List.map_map]; rfl
  rw [e]
  refine nodup_parts _ (show [1, 2, 3, 4, 5, 6, 7, 8, 9].Nodup by decide) ?_ nameParts_kind
  simp only [nameParts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, List.map_map]
  have hv := vectors_ok h
  have ht := tables_ok h
  refine ⟨?_, show ["Q_MAIN_ACC", "Q_R_MPTR", "Y_POW_MPTR"].Nodup by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (Prod.fst ∘ fun c : Nat × Nat => (targetName (.sel c.2), D.A.sel + 32 * c.2)) =
        (fun s => targetName (.sel s)) ∘ Prod.snd := rfl
    rw [this, ← List.map_map]
    refine nodup_names ?_ fun a _ b _ => bucketName_inj
    simpa [List.zipIdx_map_snd] using List.nodup_range'
  · exact nodup_names List.nodup_range fun a _ b _ => idxName_inj
  · exact nodup_names ((List.mergeSort_perm _ _).nodup_iff.2 (nodup_eraseDups _))
      fun a _ b _ => readName_inj
  · exact nodup_names hv.1 fun a ha b hb =>
      vecName_inj D.P (hv.2 a ha).1 (hv.2 b hb).1 (hv.2 a ha).2 (hv.2 b hb).2
  · exact nodup_names (nodup_eraseDups _) fun a ha b hb => tableName_inj (ht a ha) (ht b hb)
  · exact nodup_names (nodup_eraseDups _) fun a ha b hb => runName_inj D.P ha hb
  · exact nodup_names (nodup_eraseDups _) fun a ha b _ => constName_inj D.P fun _ => ha
  · exact nodup_names (nodup_eraseDups _) fun a ha b _ => constName_inj D.P fun h' => by
      rw [smalls_pooled ha] at h'; cases h'

/-! ### Each name can name a constant -/

/-- A name goes on with a piece of a name. -/
theorem capOk_append {a b : String} (ha : capOk a = true) (hb : wordOk b = true) :
    capOk (a ++ b) = true := by
  simp only [capOk, capWord, wordOk, String.toList_append, List.all_append, Bool.and_eq_true]
    at ha hb ⊢
  refine ⟨?_, ha.2, hb⟩
  cases h : a.toList with
  | nil => simp [h] at ha
  | cons c cs => simpa [h] using ha.1

/-- A rotation is a piece of a name. -/
theorem wordOk_rot (r : Int) : wordOk (rotSuffix r) = true := by
  unfold rotSuffix
  split <;> simp only [text_ok]

/-- The columns of a vector are a piece of a name. -/
theorem wordOk_cols {F : Type} (v : Limbs F) : wordOk (colsName v) = true := by
  simp only [colsName, text_ok, wordOk_rot]

/-- A number in hexadecimal is a piece of a name. -/
theorem wordOk_hexMin (n : Nat) : wordOk (NumFmt.show n .hexMin) = true := by
  have h : ∀ n, (Nat.toDigits 16 n).all (fun c => c.isAlphanum || c == '_') = true := by
    have hd : ∀ d < 16, (Nat.digitChar d).isAlphanum = true := by decide
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        rw [Nat.toDigits_eq_ite (by decide)]
        split
        · simp [hd n ‹_›]
        · rw [List.all_append, ih _ (by omega)]
          simp [hd (n % 16) (Nat.mod_lt _ (by decide))]
  rw [wordOk, hexMin_toList, List.all_cons, List.all_cons, h]; decide

/-- **Every name of the list can name a constant.** -/
theorem nameParts_cap : ∀ l ∈ nameParts D, ∀ a ∈ l.2, capOk a.1 = true := by
  have two : ∀ {a b : String}, capOk a = true → wordOk b = true → capOk (a ++ b) = true :=
    capOk_append
  simp only [nameParts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, List.forall_mem_map, capLit, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun c _ => two (by simp only [text_ok, capLit]) (by simp only [text_ok])
  · exact fun k _ => two (by simp only [capLit]) (by simp only [text_ok])
  · intro s _
    cases s <;> simp only [Read.name, toString_string, String.append_assoc] <;>
      exact two (by simp only [capLit]) (by simp only [text_ok, wordOk_rot])
  · intro v _
    simp only [DProgram.vecName]
    split
    · exact two (by simp only [toString_string, capLit]) (by simp only [text_ok, wordOk_cols])
    · split <;> simp only [toString_string, String.append_assoc] <;>
        exact two (by simp only [capLit]) (by simp only [text_ok, wordOk_cols])
  · intro t _
    simp only [tableName, toString_string, String.append_assoc]
    exact two (by simp only [capLit]) (by simp only [text_ok, wordOk_cols])
  · rintro ⟨k, c⟩ _
    cases k <;> simp only [DProgram.runName, toString_string] <;>
      exact two (by simp only [capLit]) (by simp only [text_ok])
  · intro c hc
    simp only [DProgram.constName, pool_pooled hc, ite_true, toString_string]
    exact two (by simp only [capLit]) (by simp only [text_ok])
  · intro c hc
    simp only [DProgram.constName, smalls_pooled hc, Bool.false_eq_true, ite_false]
    exact two (by simp only [capLit]) (wordOk_hexMin _)

/-! ### The declarations -/

/-- **Each declaration reads back**: its name is an identifier, its value is a number, and after the
    semicolon comes a comment on the same line. -/
theorem constOk_constants : ∀ c ∈ constants D, constOk c = true := by
  have digits : ∀ n ∈ named D, n.digits ≠ 0 := by
    simp only [named, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons]
    simp
  simp only [constants, List.forall_mem_map]
  intro n hn
  have hd := digits n hn
  have hc : (n.name, n.val) ∈ (nameParts D).flatMap (·.2) := by
    rw [nameParts_flat]; exact List.mem_map_of_mem hn
  obtain ⟨l, hl, ha⟩ := List.mem_flatMap.1 hc
  obtain ⟨h1, h2, -⟩ := capOk_iff (nameParts_cap l hl _ ha)
  have hi : isInert (note n.what).toList = true := by
    unfold note; split
    · next h => exact (Bool.and_eq_true _ _ ▸ h).1
    · decide
  have ht : (" // " ++ note n.what).toList =
      Midfall.Proofs.Text.noteTail 1 (note n.what).toList := by
    simp [Midfall.Proofs.Text.noteTail, String.toList_append]
  have hl' : '\n' ∉ (note n.what).toList := fun h => by
    simp only [isInert, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hi
    exact absurd (hi.1 _ h) (by decide)
  simp only [constOk, h1, h2, ht, Midfall.Proofs.Text.dropComment_noteTail hi, fmtOk]
  simp [Midfall.Proofs.Text.noteTail, hl', hd]

/-! ### The table -/

/-- **What the code of the direct quotient needs of the table `T`** that says what the words of the
    assembly stand for: the names of the direct quotient stand for their values, a small letter
    starts a variable, and the two addresses of the other sections that the code names are there. -/
structure Entries (T : Table) (D : Placed p) : Prop where
  /-- The names of the direct quotient. -/
  get : ∀ l ∈ nameParts D, ∀ a ∈ l.2, fmtOk T a.2 (.name a.1) = true
  /-- The variables. -/
  var : ∀ x, varOk x = true → nameOk T x = true
  /-- The address of `y`. -/
  y : fmtOk T D.A.y (.name "Y_MPTR") = true
  /-- The address of the result. -/
  quotEval : fmtOk T D.A.quotEval (.name "QUOTIENT_EVAL_MPTR") = true

namespace Entries
variable {T : Table} (hT : Entries T D)
include hT

/-- An entry of part `i` of the list. -/
theorem at' (i : Nat) {l : Nat × List (String × Nat)} (hl : (nameParts D)[i]? = some l)
    {x : String} {v : Nat} (h : (x, v) ∈ l.2) : fmtOk T v (.name x) = true :=
  hT.get l (List.mem_of_getElem? hl) (x, v) h

/-- The address of a bucket. -/
theorem bucket {s : Nat} (h : s < D.P.cols.length) :
    fmtOk T (D.A.sel + 32 * s) (.name (targetName (.sel s))) = true :=
  hT.at' 0 rfl (List.mem_map.2 ⟨(D.P.cols[s], s), by
    simp [List.mem_zipIdx_iff_getElem?], rfl⟩)

/-- The address of the main sum. -/
theorem main : fmtOk T D.A.numer (.name "Q_MAIN_ACC") = true := hT.at' 1 rfl (by simp)

/-- The address of the modulus. -/
theorem modulus : fmtOk T (D.msmAddr 1) (.name "Q_R_MPTR") = true := hT.at' 1 rfl (by simp)

/-- The address of the powers of `y`. -/
theorem powers : fmtOk T D.A.spow (.name "Y_POW_MPTR") = true := hT.at' 1 rfl (by simp)

/-- The address of a power of `y`. -/
theorem power {k : Nat} (h : k < D.P.m) :
    fmtOk T (D.A.spow + 32 * k) (.name (idxName "YP_" k)) = true :=
  hT.at' 2 rfl (List.mem_map.2 ⟨k, List.mem_range.2 h, rfl⟩)

/-- The address of an evaluation. -/
theorem read {s : Read} (h : s ∈ usedReads D) : fmtOk T (D.addr s) (.name s.name) = true :=
  hT.at' 3 rfl (List.mem_map.2 ⟨s, h, rfl⟩)

/-- The address of a vector. -/
theorem vec {v : Limbs (Fr p)} (h : v ∈ D.P.vectors) :
    fmtOk T (D.vecAddr v) (.name (D.P.vecName v)) = true :=
  hT.at' 4 rfl (List.mem_map.2 ⟨v, h, rfl⟩)

/-- The address of a table of products. -/
theorem table {t : Nat × Limbs (Fr p) × Limbs (Fr p)} (h : t ∈ D.P.tables) :
    fmtOk T (D.tableAddr t) (.name (tableName t)) = true :=
  hT.at' 5 rfl (List.mem_map.2 ⟨t, h, rfl⟩)

/-- The address of a coefficient list. -/
theorem run {c : RunKind × List (Fr p)} (h : c ∈ D.P.runs) :
    fmtOk T (D.runAddr c) (.name (D.P.runName c)) = true :=
  hT.at' 6 rfl (List.mem_map.2 ⟨c, h, rfl⟩)

/-- The address of a scalar in the key's table. -/
theorem pool {c : Fr p} (h : c ∈ D.P.pool) :
    fmtOk T (D.poolAddr c) (.name (D.P.constName c)) = true :=
  hT.at' 7 rfl (List.mem_map.2 ⟨c, h, rfl⟩)

/-- A small scalar. -/
theorem small {c : Fr p} (h : c ∈ D.P.smalls) :
    fmtOk T c.val (.name (D.P.constName c)) = true :=
  hT.at' 8 rfl (List.mem_map.2 ⟨c, h, rfl⟩)

end Entries

end

end Midfall.Proofs.Coverage.Text.Direct
