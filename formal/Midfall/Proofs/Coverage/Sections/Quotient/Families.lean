import Midfall.Gen.Plan.Direct.Parts
import Midfall.Proofs.Coverage.Sections.Quotient.Lookup
import Midfall.Proofs.Coverage.Sections.Quotient.Perm
import Midfall.Proofs.Coverage.Sections.Quotient.PlanGates

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Families: the families of the direct quotient

## Purpose
In the direct quotient the permutation argument, the lookups and the trash arguments are Yul
functions (`Direct.families`). The body of each is the code that the interpreter's contract has in
its block, with the weighted sum instead of Horner's rule, after one line that returns if `r` is 0.
This file proves that the check accepts these bodies in the scope of a function, where only `r` is
declared. Layer: coverage (SPEC §3).

## Main definitions
* `CountsFit c pp ls ts`: the numbers of identities `c` are those of the three records.
* `FamiliesWf R D pp ls ts`: **the records of the three families are well formed.**
* `famPerm`, `famLookup`, `famTrash`: the lines of the three functions after the first.

## Main statements
* `mem_numberLookups`, `mem_numberTrash`: what the numbering of the identities changes.
* `family_cases`: a function of `families` is one of three, and its body starts with `leavePC`.
* `family_body_ok`: **after its first line the body of a family's function is accepted**, from the
  scope with `r` only, and keeps the state.
* `family_mem`: the functions of the families are functions of the section.
* `family_pow5`: when the functions of the section are in the table, so is `q_pow5` for a family
  that calls it.

## Proof strategy
The bodies are accepted for both ways to add up the identities (`perm_ok`, `lookup_ok`, `trash_ok`).
What is left is that the numbers of the identities are below `m`: the first number of a family is
the number of gates and of the identities of the families before it, and each record has as many
identities as the program counted (`CountsFit`).

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
The call of the functions: `FamilyCalls.lean`. That a plan has these facts: `FamiliesPlan.lean`.
What the bodies compute.

## References
`Midfall/Gen/Plan/Direct/Parts.lean` (`families`), `Functions.lean` (`familyPF`); PLAN §3, decision
107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Direct

/-! ### The numbers of the identities -/

/-- The number of identities of a lookup: two, and one for each chunk with a helper. -/
def lookupIdents (l : LookupPlan) : Nat := 2 + (l.chunks.zip l.hs).length

/-- **The numbers `c` of identities are those of the records**: `2 m + 1` for a permutation argument
    with `m > 0` sets, `lookupIdents` for a lookup, one for a trash argument. -/
structure CountsFit (c : Quotient.Counts) (pp : PermPlan) (ls : List LookupPlan)
    (ts : List QTrash) : Prop where
  /-- The permutation argument. -/
  perm : c.perm = if pp.m = 0 then 0 else 1 + 2 * pp.m
  /-- The lookups. -/
  lookup : c.lookup = (ls.map lookupIdents).sum
  /-- The trash arguments. -/
  trash : c.trash = ts.length

/-- **A numbered lookup is a lookup of the list with another first number**, and all its identities
    have numbers below the end of the list's. -/
theorem mem_numberLookups : ∀ {ls : List LookupPlan} {n : Nat}, ∀ l ∈ numberLookups n ls,
    (∃ l₀ ∈ ls, ∃ k, l = { l₀ with first := k }) ∧
      l.first + lookupIdents l ≤ n + (ls.map lookupIdents).sum
  | [], _, l, h => by simp [numberLookups] at h
  | l₀ :: ls, n, l, h => by
      rw [numberLookups, List.mem_cons] at h
      simp only [List.map_cons, List.sum_cons]
      rcases h with rfl | h
      · refine ⟨⟨l₀, List.mem_cons_self, n, rfl⟩, ?_⟩
        simp only [lookupIdents]; omega
      · obtain ⟨⟨l₁, h1, k, e⟩, h2⟩ := mem_numberLookups l h
        refine ⟨⟨l₁, List.mem_cons_of_mem _ h1, k, e⟩, ?_⟩
        simp only [lookupIdents] at h2 ⊢; omega

/-- The numbering does not change the size of the largest chunk. -/
theorem maxParallel_number (n : Nat) (ls : List LookupPlan) :
    maxParallel (numberLookups n ls) = maxParallel ls := by
  have h : ∀ (ls : List LookupPlan) (n : Nat), ((numberLookups n ls).flatMap fun l =>
      l.chunks.map List.length) = ls.flatMap fun l => l.chunks.map List.length := by
    intro ls
    induction ls with
    | nil => intro n; rfl
    | cons l ls ih => intro n; simp only [numberLookups, List.flatMap_cons, ih]
  rw [maxParallel, maxParallel, h]

/-- **A numbered trash argument is one of the list with another number**, which is below the end of
    the list's. -/
theorem mem_numberTrash {ts : List QTrash} {n : Nat} {t : QTrash} (h : t ∈ numberTrash n ts) :
    (∃ t₀ ∈ ts, ∃ k, t = { t₀ with first := k }) ∧ t.first + 1 ≤ n + ts.length := by
  obtain ⟨⟨t₀, i⟩, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨h1, h2⟩ := List.mem_zipIdx' hx
  exact ⟨⟨t₀, h2 ▸ List.getElem_mem h1, _, rfl⟩, by simp only; omega⟩

/-! ### The records -/

/-- **The records of the three families are well formed**, in the memory `R`, for the placed program
    `D`. -/
structure FamiliesWf {p : ℕ} (R : Room) (D : Placed p) (pp : PermPlan) (ls : List LookupPlan)
    (ts : List QTrash) : Prop where
  /-- The words that the bodies read by name are data words. -/
  named : NamedWf R D.A.toNativePlan
  /-- The permutation argument, if there is one. -/
  perm : pp.vals ≠ [] → PermWf R pp
  /-- The lookups, if there are any. -/
  lookups : ls ≠ [] → LookupsWf R ls
  /-- The trash challenge is a data word. -/
  tau : DataAt R D.A.tau
  /-- The trash arguments; the only helper that their lines call is `q_pow5`. -/
  trash : ∀ t ∈ ts, TrashWf R [qPow5PF] t
  /-- There is a set only if there is a column. -/
  sets : pp.vals = [] → pp.m = 0
  /-- The numbers of identities. -/
  counts : CountsFit D.P.counts pp ls ts

/-- The numbered lookups are well formed. -/
theorem LookupsWf.number {R : Room} {ls : List LookupPlan} (h : LookupsWf R ls) (n : Nat) :
    LookupsWf R (numberLookups n ls) := by
  obtain ⟨N, H, he⟩ := h.exprs
  refine ⟨fun l hl => ?_, ⟨N, H, fun l hl => ?_⟩, ?_⟩
  · obtain ⟨⟨l₀, h0, k, rfl⟩, -⟩ := mem_numberLookups l hl
    exact h.evals l₀ h0
  · obtain ⟨⟨l₀, h0, k, rfl⟩, -⟩ := mem_numberLookups l hl
    exact he l₀ h0
  · rw [lookupScratchWords, maxParallel_number]
    exact h.room

/-- The numbered permutation argument is well formed. -/
theorem PermWf.number {R : Room} {p : PermPlan} (h : PermWf R p) (n : Nat) :
    PermWf R { p with first := n } :=
  ⟨h.chunk, h.sets, h.sigmas, h.last, h.valsAt, h.sigmasAt, h.zsAt, h.room⟩

/-- The numbered trash arguments are well formed. -/
theorem trashWf_number {R : Room} {hs : List PFn} {ts : List QTrash}
    (h : ∀ t ∈ ts, TrashWf R hs t) (n : Nat) : ∀ t ∈ numberTrash n ts, TrashWf R hs t := by
  intro t ht
  obtain ⟨⟨t₀, h0, k, rfl⟩, -⟩ := mem_numberTrash ht
  obtain ⟨h1, h2, h3, h4⟩ := h t₀ h0
  exact ⟨h1, h2, h3, h4⟩

/-! ### The functions -/

section
variable {p : ℕ} (D : Placed p) (perm : PermPlan) (ls : List LookupPlan) (ts : List QTrash)

/-- The addresses for the native bodies, with the weighted sum of the program's identities. -/
abbrev famPlan : NativePlan := { D.A.toNativePlan with fold := .weighted D.P.m }

/-- The lines of the permutation argument's function after the first. -/
abbrev famPerm : List PCode := permBodyPC (famPlan D) { perm with first := D.P.gates.length }

/-- The lines of the lookups' function after the first. -/
abbrev famLookup : List PCode :=
  lookupBodyPC (famPlan D) (numberLookups (D.P.gates.length + D.P.counts.perm) ls)

/-- The lines of the trash arguments' function after the first. -/
abbrev famTrash : List PCode :=
  [trashPC D.A.toMainMap (.weighted D.P.m) D.A.tau
    (numberTrash (D.P.gates.length + D.P.counts.perm + D.P.counts.lookup) ts)]

variable {D perm ls ts}

/-- **A function of the families is one of three**: its name, its parameter `r` and its body, which
    starts with the line that returns if `r` is 0. The family has at least one identity. -/
theorem family_cases {f : PFn} (hf : f ∈ families D perm ls ts) :
    ∃ body, f.params = ["r"] ∧ f.rets = [] ∧ f.body = leavePC "family" :: body ∧
      ((f.name = "q_permutation" ∧ body = famPerm D perm ∧ D.P.counts.perm ≠ 0) ∨
       (f.name = "q_lookups" ∧ body = famLookup D ls ∧ D.P.counts.lookup ≠ 0) ∨
       (f.name = "q_trash" ∧ body = famTrash D ts ∧ D.P.counts.trash ≠ 0)) := by
  simp only [families, List.mem_append] at hf
  rcases hf with (hf | hf) | hf <;> split at hf
  · simp at hf
  · next h => obtain rfl := List.mem_singleton.1 hf; exact ⟨_, rfl, rfl, rfl, .inl ⟨rfl, rfl, h⟩⟩
  · simp at hf
  · next h =>
    obtain rfl := List.mem_singleton.1 hf
    exact ⟨_, rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl, h⟩)⟩
  · simp at hf
  · next h =>
    obtain rfl := List.mem_singleton.1 hf
    exact ⟨_, rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl, h⟩)⟩

/-- **After its first line the body of a family's function is accepted**, and keeps the state.

    In words: take a state of the check in which only `r` is in scope, nothing is known of its
    value, and the meaningful slots are at least `Dg L R X 0`: the slots `X`, with
    `numer[0]` and without the scratch. Then the check accepts the lines of the function `f` after
    `if iszero(r) { leave }`, and the state after them is above the same bound:
    `numer[0]` is written, and no slot of `X` is lost but those of the scratch.

    Hypotheses:
    * `E`: the regions `data`, `numer`, `stack`, `spow` and `msm` are where the memory map `D.A` has
      them, and in `X` the data words, the `m` powers of `y` and the word `msm[1]` with the modulus
      are written (`Env.of_main` gives this for a main block).
    * `hW`: the records are well formed.
    * `h5`: if the body calls `q_pow5`, the table of functions has it (`family_pow5`).

    Used for the calls of the functions by `family_call_ok` (`FamilyCalls.lean`). -/
theorem family_body_ok {L : Layout} {R : Room} {X : DSet} {F : Fns} {fs : Option (List String)}
    (E : Env L D.A.toMainMap R X (.weighted D.P.m)) (hW : FamiliesWf R D perm ls ts) {f : PFn}
    (hf : f ∈ families D perm ls ts) {body : List PCode} (hb : f.body = leavePC "family" :: body)
    (h5 : Calls5 F D.A.toMainMap (.weighted D.P.m) body) :
    Acc (qC L F) fs (lb ["r"] [] (Dg L R X 0)) (toACodeL body) (lb ["r"] [] (Dg L R X 0)) := by
  -- Strategy: one of the three acceptance theorems; the numbers of the identities are below `m` by
  -- the counts.
  have hS : Around (.weighted D.P.m) ["r"] [] :=
    ⟨List.mem_cons_self, fun h => (by cases h), fun _ h => (by cases h)⟩
  have hN : NamedWf R (famPlan D) := ⟨hW.named.theta, hW.named.beta, hW.named.gamma, hW.named.x,
    hW.named.l0, hW.named.lLast, hW.named.lBlind⟩
  have hm : D.P.m = D.P.gates.length + (D.P.counts.perm + D.P.counts.lookup + D.P.counts.trash) :=
    rfl
  obtain ⟨c1, c2, c3⟩ := hW.counts
  obtain ⟨body', -, -, hb', hc⟩ := family_cases hf
  obtain rfl : body = body' := List.tail_eq_of_cons_eq (hb.symm.trans hb')
  rcases hc with ⟨-, rfl, h0⟩ | ⟨-, rfl, h0⟩ | ⟨-, rfl, h0⟩
  · have hs : perm.m ≠ 0 := fun h => by rw [h] at c1; exact h0 c1
    rw [ite_eq_right hs] at c1
    refine perm_ok (P := famPlan D) E hS (by decide) hN
      ((hW.perm fun h => hs (hW.sets h)).number _) fun n hn => ?_
    cases hn
    change D.P.gates.length + 1 + 2 * perm.m ≤ _
    omega
  · refine lookup_ok (P := famPlan D) E hS (by decide) (by decide) hN
      ((hW.lookups fun h => h0 (by rw [c2, h]; rfl)).number _)
      (fun l hl n hn => ?_) h5
    cases hn
    have h1 := (mem_numberLookups l hl).2
    simp only [lookupIdents] at h1 c2
    omega
  · obtain ⟨hs, H, hT⟩ : ∃ hs, Helps F D.A.toMainMap (.weighted D.P.m) hs ∧
        ∀ t ∈ numberTrash (D.P.gates.length + D.P.counts.perm + D.P.counts.lookup) ts,
          TrashWf R hs t := by
      have h2 := trashWf_number hW.trash (D.P.gates.length + D.P.counts.perm + D.P.counts.lookup)
      by_cases h : "q_pow5" ∈ Quotient.callsL (famTrash D ts)
      · refine ⟨_, ⟨fun _ => h5 h, fun w hw => ?_⟩, h2⟩
        cases w <;> simp [qLimb7PF, qPow5PF] at hw
      · exact ⟨[], ⟨fun h => (by cases h), fun _ h => (by cases h)⟩,
          TrashWf.of_calls h2 (absurd · h)⟩
    refine Acc.cons (trash_ok E hS H (by decide) (Nat.zero_le _) (by decide) hW.tau hT
      fun t ht n hn => ?_) (Acc.nil (SLe.refl _ _))
    cases hn
    have h1 := (mem_numberTrash ht).2
    omega

/-- **The functions of the families are functions of the section.** -/
theorem family_mem {f : PFn} (hf : f ∈ families D perm ls ts) :
    f ∈ (directBlock D perm ls ts).section.fns := by
  simp only [DirectBlock.section, QuotientSection.fns, List.mem_append, List.flatMap_append,
    List.mem_flatMap, List.mem_map]
  exact .inl (.inr ⟨_, ⟨f, hf, rfl⟩, List.mem_cons_self⟩)

/-- **A family that calls `q_pow5` has it in the table of functions**, when the table has the
    functions of the section: the planner adds `q_pow5` to the helpers if a family calls it. -/
theorem family_pow5 {F : Fns}
    (hF : ∀ f ∈ (directBlock D perm ls ts).section.fns, F.lookup f.name = some (PFn.sig f).2)
    {f : PFn} (hf : f ∈ families D perm ls ts) {body : List PCode}
    (hb : f.body = leavePC "family" :: body) :
    Calls5 F D.A.toMainMap (.weighted D.P.m) body := by
  intro h
  have h1 : "q_pow5" ∈ Quotient.callsL ((families D perm ls ts).flatMap (·.body)) := by
    refine callsL_sub (l := f.body) (fun c hc => List.mem_flatMap.2 ⟨f, hf, hc⟩) ?_
    rw [hb, Quotient.callsL]
    exact List.mem_append_right _ h
  have h2 : ((Folding.weighted D.P.m).pow5PF D.A.toMainMap).name = "q_pow5" := rfl
  rw [← h2]
  refine hF _ ?_
  simp only [DirectBlock.section, directBlock, QuotientSection.fns, List.mem_append,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
  refine .inl (.inl (.inr (.inl (.inr ?_))))
  rw [ite_eq_left (by rw [h2]; simpa using h1)]
  exact List.mem_singleton_self _

end

end Midfall.Proofs.Coverage.Qvm
