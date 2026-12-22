import Midfall.Proofs.Coverage.Sections.Direct.Reads
import Midfall.Proofs.Coverage.Sections.Opening.Names
import Midfall.Proofs.QuotientPart

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Names: the functions of the direct quotient by name

## Purpose
The check looks up each called function by its name in the table of functions. This file proves that
all functions of the direct quotient have different names, none of them a name that the contract
uses for other functions, and that the gates' functions are therefore found. Layer: coverage (SPEC
§3, §11).

## Main definitions
None.

## Main statements
* `nodup_sized`: the names of one helper for different sizes are different.
* `names_free`: **all names are different and none is reserved.**
* `ids_fns`, `helpers_fns`: two of the groups of the section's functions.
* `helpers_in`: **the functions that the gates call are in the table.**

## Proof strategy
There are five kinds of names: `q_identity_j`; for each of the three helpers its name, alone or with
a size at the end; and four fixed names. In one kind the number at the end tells them apart: a
helper has a size in its name when the contract has more than one. Two kinds are told apart by a
fixed character: the names with numbers by `idxName_ne` and `idxName_apart`, the names of
`pair_wise_prod_by_degree` by the first letter, which no other name has.

## Assumptions
None.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Direct/Comment.lean` (`sized`), `Midfall/Gen/Plan/Direct/Functions.lean`; PLAN §3,
decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct
open Midfall.Ir.Qvm hiding copyRunPC
open Midfall.Proofs.Coverage.Open (idxName_apart)

/-! ### Lists -/

/-- **The names of one helper for the sizes of a list are different**, if the list has no
    repetitions and `size` writes different sizes differently. -/
theorem nodup_sized {α : Type} (base : String) {sizes : List α} (h : sizes.Nodup)
    {size : α → String} (hs : ∀ a b, size a = size b → a = b) :
    (sizes.map fun a => sized base sizes (size a)).Nodup := by
  by_cases e : sizes.length ≤ 1
  · match sizes, e with
    | [], _ => simp
    | [a], _ => simp
  · refine h.map_on fun a _ b _ hab => hs a b ?_
    simpa [sized, e, String.append_right_inj] using hab

/-- The end of a name with two sizes tells them: the digits before the `x` and those after it. -/
theorem pair_inj {a b : Nat × Nat} (h : s!"{a.1}x{a.2}" = s!"{b.1}x{b.2}") : a = b := by
  -- Strategy: on the characters; the first part is all digits before the first other character.
  have dig : ∀ n : Nat, ∀ c ∈ (toString n).toList, c.isDigit = true := fun n c hc => by
    rw [toList_toString] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have h1 : (toString a.1).toList ++ 'x' :: (toString a.2).toList =
      (toString b.1).toList ++ 'x' :: (toString b.2).toList := by
    have h0 : (toString "x").toList = ['x'] := rfl
    simpa only [String.toList_append, h0, List.append_assoc, List.singleton_append]
      using congrArg String.toList h
  have key : ∀ (l l' u u' : List Char), (∀ c ∈ l, c.isDigit = true) → (∀ c ∈ l', c.isDigit = true) →
      l ++ 'x' :: u = l' ++ 'x' :: u' → l = l' ∧ u = u' := by
    intro l
    induction l with
    | nil =>
        intro l' u u' _ h' e
        cases l' with
        | nil => simpa using e
        | cons c l' =>
            have : c = 'x' := by simpa using (congrArg List.head? e).symm
            have := h' c (by simp)
            simp_all
    | cons c l ih =>
        intro l' u u' h h' e
        cases l' with
        | nil =>
            have : c = 'x' := by simpa using congrArg List.head? e
            have := h c (by simp)
            simp_all
        | cons c' l' =>
            simp only [List.cons_append, List.cons.injEq] at e
            obtain ⟨r1, r2⟩ := ih l' u u' (fun d hd => h d (by simp [hd]))
              (fun d hd => h' d (by simp [hd])) e.2
            exact ⟨by rw [e.1, r1], r2⟩
  obtain ⟨e1, e2⟩ := key _ _ _ _ (dig _) (dig _) h1
  have num : ∀ m n : Nat, (toString m).toList = (toString n).toList → m = n := fun m n e =>
    Nat.repr_inj.mp (String.toList_inj.mp e)
  exact Prod.ext (num _ _ e1) (num _ _ e2)

/-! ### The kinds of names -/

section
variable {p : ℕ} (D : Placed p)

/-- The name of a helper with a number for its size. -/
theorem sized_cases {α : Type} (base : String) (sizes : List α) (n : Nat) :
    sized base sizes (toString n) = base ∨
      sized base sizes (toString n) = idxName (base ++ "_") n := by
  unfold sized
  split
  · exact .inl rfl
  · exact .inr rfl

/-- `pair_wise_prod_by_degree`, with or without sizes, starts with `p`. -/
theorem product_head (nx ny : Nat) : (productName D nx ny).toList.head? = some 'p' := by
  unfold productName sized
  split
  · decide
  · simp only [String.toList_append]
    rfl

/-- No name of `sum_exprs` is a fixed one or one of the other kinds. -/
theorem sum_ne (n : Nat) {s : String} (h1 : "sum_exprs" ≠ s) (h2 : idxFree "sum_exprs_" s = true) :
    sumName D n ≠ s := by
  rcases sized_cases "sum_exprs" (sumSizes D) n with h | h
  · rw [sumName, h]; exact h1
  · rw [sumName, h]; exact idxName_ne h2 n

/-- No name of `sum_exprs_by_degree` is a fixed one or one of the other kinds. -/
theorem degree_ne (n : Nat) {s : String} (h1 : "sum_exprs_by_degree" ≠ s)
    (h2 : idxFree "sum_exprs_by_degree_" s = true) : degreeName D n ≠ s := by
  rcases sized_cases "sum_exprs_by_degree" (degreeSizes D) n with h | h
  · rw [degreeName, h]; exact h1
  · rw [degreeName, h]; exact idxName_ne h2 n

/-- The two sums have different names. -/
theorem sum_degree (m n : Nat) : sumName D m ≠ degreeName D n := by
  rcases sized_cases "sum_exprs_by_degree" (degreeSizes D) n with h | h
  · rw [degreeName, h]; exact sum_ne D m (by decide) (by decide)
  · rw [degreeName, h]
    rcases sized_cases "sum_exprs" (sumSizes D) m with h' | h'
    · rw [sumName, h']; exact Ne.symm (idxName_ne (by decide) n)
    · rw [sumName, h']; exact idxName_apart (by decide) m n

/-- The names of the identities are not those of the sums. -/
theorem identity_sums (j n : Nat) :
    identityName j ≠ sumName D n ∧ identityName j ≠ degreeName D n := by
  constructor
  · rcases sized_cases "sum_exprs" (sumSizes D) n with h | h
    · rw [sumName, h]; exact idxName_ne (by decide) j
    · rw [sumName, h]; exact idxName_apart (by decide) j n
  · rcases sized_cases "sum_exprs_by_degree" (degreeSizes D) n with h | h
    · rw [degreeName, h]; exact idxName_ne (by decide) j
    · rw [degreeName, h]; exact idxName_apart (by decide) j n

/-! ### All names -/

/-- The names of a list of functions do not change with a comment before the first one. -/
theorem headed_names (t : List String) : ∀ l : List PFn, (headed t l).map (·.name) = l.map (·.name)
  | [] => rfl
  | _ :: _ => rfl

/-- The fixed names. -/
def fixedNames : List String := ["q_pow5", "q_permutation", "q_lookups", "q_trash"]

/-- The names of the functions of the other identities, in this order, without repetition. -/
theorem fam_names (perm : PermPlan) (ls : List LookupPlan) (ts : List QTrash) :
    ((families D perm ls ts).map (·.name)).Sublist ["q_permutation", "q_lookups", "q_trash"] := by
  have one : ∀ (c : Prop) [Decidable c] (f : PFn),
      ((if c then [] else [f]).map (·.name)).Sublist [f.name] := fun c _ f => by
    split <;> simp
  simp only [families, List.map_append]
  exact ((one _ _).append (one _ _)).append (one _ _)

/-- **The names of all functions**, in five groups. -/
theorem all_names (perm : PermPlan) (ls : List LookupPlan) (ts : List QTrash) :
    ∃ q5 : List String, q5.Sublist ["q_pow5"] ∧
      (directBlock D perm ls ts).section.fns.map (·.name) =
        (List.range D.P.gates.length).map identityName ++
        ((sumSizes D).map (sumName D) ++ (degreeSizes D).map (degreeName D) ++
          (productSizes D).map (fun n => productName D n.1 n.2) ++ q5) ++
        (families D perm ls ts).map (·.name) := by
  refine ⟨(if (Gen.Quotient.callsL ((families D perm ls ts).flatMap (·.body))).contains
    ((Folding.weighted D.P.m).pow5PF D.A.toMainMap).name then
      [(Folding.weighted D.P.m).pow5PF D.A.toMainMap] else []).map (·.name), ?_, ?_⟩
  · split
    · exact List.Sublist.refl _
    · simp
  · have hid : D.P.gates.zipIdx.map (fun g => identityName g.2) =
        (List.range D.P.gates.length).map identityName := by
      rw [List.range_eq_range', ← List.zipIdx_map_snd 0 D.P.gates, List.map_map]; rfl
    simp only [QuotientSection.fns, DirectBlock.section, directBlock, List.flatMap_append,
      List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.map_append, List.map_flatMap, List.flatMap_map, List.map_cons, List.map_nil, helperPFs,
      headed_names, List.map_map, List.singleton_append]
    rw [← hid]
    simp only [List.append_assoc, List.map_eq_flatMap]
    rfl

/-- **No name with a number or a size is a fixed or a reserved one.** -/
theorem names_apart : ∀ s ∈ fixedNames ++ reservedFns, (∀ j, identityName j ≠ s) ∧
    (∀ n, sumName D n ≠ s) ∧ (∀ n, degreeName D n ≠ s) ∧ ∀ a b, productName D a b ≠ s := by
  -- Strategy: one test for each name of the list, by evaluation.
  have test : (fixedNames ++ reservedFns).all (fun s => idxFree "q_identity_" s &&
      idxFree "sum_exprs_" s && idxFree "sum_exprs_by_degree_" s && "sum_exprs" != s &&
      "sum_exprs_by_degree" != s && s.toList.head? != some 'p') = true := by decide
  intro s hs
  have h := List.all_eq_true.mp test s hs
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨fun j => idxName_ne h1 j, fun n => sum_ne D n h4 h2, fun n => degree_ne D n h5 h3,
    fun a b e => h6 (e ▸ product_head D a b)⟩

/-- `pair_wise_prod_by_degree` is none of the other kinds: they start with `q` or `s`. -/
theorem product_ne (a b : Nat) : (∀ j, identityName j ≠ productName D a b) ∧
    (∀ n, sumName D n ≠ productName D a b) ∧ ∀ n, degreeName D n ≠ productName D a b := by
  -- Strategy: the first characters differ.
  have hp := product_head D a b
  have head : ∀ (b : String) (c : Char) (u : List Char) (n : Nat), b.toList = c :: u →
      (idxName b n).toList.head? = some c := fun b c u n h => by
    simp [idxName, String.toList_append, h]
  refine ⟨fun j e => ?_, fun n e => ?_, fun n e => ?_⟩
  · have := head "q_identity_" 'q' _ j rfl
    rw [← e, identityName, this] at hp
    cases hp
  · rw [← e, sumName] at hp
    rcases sized_cases "sum_exprs" (sumSizes D) n with h | h
    · rw [h] at hp; revert hp; decide
    · rw [h, head _ 's' _ n rfl] at hp; cases hp
  · rw [← e, degreeName] at hp
    rcases sized_cases "sum_exprs_by_degree" (degreeSizes D) n with h | h
    · rw [h] at hp; revert hp; decide
    · rw [h, head _ 's' _ n rfl] at hp; cases hp

/-- **All functions of the direct quotient have different names, and none is a reserved one.** -/
theorem names_free (perm : PermPlan) (ls : List LookupPlan) (ts : List QTrash) :
    NamesFree (directBlock D perm ls ts).section := by
  -- Strategy: the names are five lists. Each list has no repetition; two lists have no common name.
  obtain ⟨q5, hq, hn⟩ := all_names D perm ls ts
  have hfix : (q5 ++ (families D perm ls ts).map (·.name)).Sublist fixedNames :=
    hq.append (fam_names D perm ls ts)
  have srt : ∀ {α : Type} [DecidableEq α] (l : List α) (le : α → α → Bool),
      (l.eraseDups.mergeSort le).Nodup := fun l le =>
    (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups l)
  have num : ∀ a b : Nat, toString a = toString b → a = b := fun a b h => Nat.repr_inj.mp h
  have ap := fun s hs => names_apart D s (List.mem_append_left reservedFns (hfix.subset hs))
  constructor
  · rw [hn]
    simp only [List.append_assoc]
    refine List.nodup_append.mpr ⟨?_, List.nodup_append.mpr ⟨nodup_sized _ (srt _ _) num,
      List.nodup_append.mpr ⟨nodup_sized _ (srt _ _) num, List.nodup_append.mpr
        ⟨nodup_sized _ (srt _ _) (fun a b h => pair_inj h),
          hfix.nodup (by decide), ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact List.nodup_range.map_on fun i _ j _ h => idxName_inj h
    · intro a ha b hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact (ap b hb).2.2.2 _ _
    · intro a ha b hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
        exact (product_ne D _ _).2.2 _
      · exact (ap b hb).2.2.1 _
    · intro a ha b hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
        exact sum_degree D _ _
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
        exact (product_ne D _ _).2.1 _
      · exact (ap b hb).2.1 _
    · intro a ha b hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
        exact (identity_sums D _ _).1
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
        exact (identity_sums D _ _).2
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
        exact (product_ne D _ _).1 _
      · exact (ap b hb).1 _
  · intro f hf hr
    have hm : f.name ∈ (directBlock D perm ls ts).section.fns.map (·.name) := List.mem_map_of_mem hf
    have rs := names_apart D f.name (List.mem_append_right fixedNames hr)
    rw [hn] at hm
    simp only [List.append_assoc] at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨x, -, e⟩ := List.mem_map.mp hm; exact rs.1 _ e
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨x, -, e⟩ := List.mem_map.mp hm; exact rs.2.1 _ e
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨x, -, e⟩ := List.mem_map.mp hm; exact rs.2.2.1 _ e
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨x, -, e⟩ := List.mem_map.mp hm; exact rs.2.2.2 _ _ e
    · have : ∀ x ∈ fixedNames, x ∉ reservedFns := by decide
      exact this _ (hfix.subset hm) hr

/-! ### The table -/

/-- A function of a list is, up to its comment, in the list with a comment before it. -/
theorem headed_mem (t : List String) {l : List PFn} {f : PFn} (h : f ∈ l) :
    ∃ g ∈ headed t l, g.sig = f.sig := by
  cases l with
  | nil => cases h
  | cons a l =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨f, List.mem_cons_of_mem _ h, rfl⟩

/-- The functions of the gates' identities are functions of the section. -/
theorem ids_fns {B : DirectBlock} {f : PFn} (h : f ∈ B.ids) : f ∈ B.section.fns := by
  simp only [QuotientSection.fns, DirectBlock.section, List.flatMap_append, List.append_assoc]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨([], [f]), List.mem_flatMap.mpr ⟨f, h, by simp⟩, by simp⟩))

/-- The helpers are functions of the section. -/
theorem helpers_fns {B : DirectBlock} {f : PFn} (h : f ∈ B.helpers) : f ∈ B.section.fns := by
  simp only [QuotientSection.fns, DirectBlock.section, List.flatMap_append, List.append_assoc,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))

/-- **The functions that the gates call are in the table**, if the table has all functions of the
    direct quotient. -/
theorem helpers_in {C : Ctx} {perm : PermPlan} {ls : List LookupPlan} {ts : List QTrash}
    (h : InTable C.F (directBlock D perm ls ts).section.fns) : HelpersIn C D := by
  -- Strategy: each called function is in one of the groups; the table has it under its name.
  have at' : ∀ f g : PFn, g ∈ (directBlock D perm ls ts).section.fns → g.sig = f.sig →
      C.F.lookup f.name = some f.sig.2 := fun f g hg e => by
    have h1 := h g hg
    have h2 : g.name = f.name := congrArg Prod.fst e
    rwa [e, h2] at h1
  have hel : ∀ f ∈ helperPFs D, f ∈ (directBlock D perm ls ts).section.fns := fun f hf =>
    helpers_fns (B := directBlock D perm ls ts) (List.mem_append_left _ hf)
  have srt : ∀ {α : Type} [DecidableEq α] {l : List α} {le : α → α → Bool} {a : α}, a ∈ l →
      a ∈ l.eraseDups.mergeSort le := fun ha => List.mem_mergeSort.mpr (List.mem_eraseDups.mpr ha)
  have run : ∀ {q : RunKind} {c : RunKind × List (Fr p)}, c ∈ D.P.runs → c.1 = q →
      c.2.length ∈ (((D.P.runs.filter (·.1 = q)).map (·.2.length)).eraseDups).mergeSort :=
    fun {q c} hc e => srt (List.mem_map_of_mem (f := fun c : RunKind × List (Fr p) => c.2.length)
      (List.mem_filter.mpr ⟨hc, by simpa using e⟩))
  constructor
  · intro g hg
    have hm : identityPF D g.2 g.1 ∈ (directBlock D perm ls ts).ids := by
      simp only [directBlock]
      exact List.mem_map.mpr ⟨g, hg, rfl⟩
    exact at' (identityPF D g.2 g.1) _ (ids_fns hm) rfl
  · intro c hc e
    obtain ⟨g, hg, e'⟩ := headed_mem _ (List.mem_map_of_mem (f := sumPF D) (run hc e))
    exact at' _ g (hel _ (List.mem_append_left _ (List.mem_append_left _ hg))) e'
  · intro c hc e
    obtain ⟨g, hg, e'⟩ := headed_mem _ (List.mem_map_of_mem (f := degreePF D) (run hc e))
    exact at' _ g (hel _ (List.mem_append_left _ (List.mem_append_right _ hg))) e'
  · intro t ht
    obtain ⟨g, hg, e'⟩ := headed_mem _ (List.mem_map_of_mem (f := productPF D)
      (srt (List.mem_map_of_mem (f := fun t => (t.2.1.len, t.2.2.len)) ht)))
    exact at' _ g (hel _ (List.mem_append_right _ hg)) e'

end

end Midfall.Proofs.Coverage.Direct
