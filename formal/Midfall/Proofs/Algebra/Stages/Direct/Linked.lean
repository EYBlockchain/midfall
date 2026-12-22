import Midfall.Proofs.Algebra.Stages.Direct.Values

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Linked: a planned direct quotient has what its code needs

## Purpose
The theorems on the direct quotient's code speak of any clean program whose addresses fit and whose
functions are in the table of functions (`Linked`). This file proves this for the program and the
addresses of a plan. Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `mem_fns_ids`, `mem_fns_helpers`, `mem_fns_fams`: the functions of the identities, the
  helpers and the arguments' functions are among the functions of the direct quotient.
* `plan_room`: **the constants, the powers and the areas end below `2^256`**.
* `plan_linked`: **a planned program is `Linked`.**

## Proof strategy
The plan has the sizes of the program (`DirectOf.sizes`), so the memory map has room for the powers
and the areas above `numer`, and its end is below `2^32`. The key's payload has room for the table
of constants, below the region `data`. The functions are those of the printed section.

## Assumptions
`traceMptr < 2^32` for the plan.

## Not covered
That the functions are in the table: `InTable`, a hypothesis (it follows from the names).

## References
`Midfall/Gen/MemoryMap.lean` (`traceMptr`); `Midfall/Gen/Plan/Direct/{Block,Parts}.lean`; PLAN §3,
decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Ir Midfall.Ir.Qvm Midfall.Gen.Direct
open Midfall.Gen (Plan DirectPlan)
open Midfall.Proofs Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages Midfall.Proofs.Quotient
open Midfall.Proofs.Quotient.Direct
open Midfall.Assumptions (r)

/-! ### The functions -/

section
variable {D : Placed r} {perm : PermPlan} {ls : List LookupPlan} {ts : List QTrash} {f : PFn}

/-- The function of an identity is one of the section's. -/
theorem mem_fns_ids (h : f ∈ (directBlock D perm ls ts).ids) :
    f ∈ (directBlock D perm ls ts).section.fns := by
  simp only [Midfall.Gen.QuotientSection.fns, DirectBlock.section, List.mem_append,
    List.flatMap_append, List.mem_flatMap, List.append_nil]
  exact .inl (.inl (.inr ⟨_, ⟨f, h, List.mem_cons_self ..⟩, List.mem_singleton.2 rfl⟩))

/-- So is each helper. -/
theorem mem_fns_helpers (h : f ∈ (directBlock D perm ls ts).helpers) :
    f ∈ (directBlock D perm ls ts).section.fns := by
  simp only [Midfall.Gen.QuotientSection.fns, DirectBlock.section, List.mem_append,
    List.flatMap_append, List.mem_flatMap, List.append_nil]
  exact .inl (.inr ⟨_, List.mem_singleton.2 rfl, h⟩)

/-- And the function of each argument. -/
theorem mem_fns_fams (h : f ∈ families D perm ls ts) :
    f ∈ (directBlock D perm ls ts).section.fns := by
  simp only [Midfall.Gen.QuotientSection.fns, DirectBlock.section, List.mem_append,
    List.flatMap_append, List.mem_flatMap, List.append_nil]
  exact .inr ⟨_, List.mem_map.2 ⟨f, h, rfl⟩, List.mem_singleton.2 rfl⟩

/-- **A comment before the first function changes no entry of the table.** -/
theorem lookup_headed {F : Fns} {t : List String} {fs : List PFn}
    (h : ∀ f ∈ headed t fs, F.lookup f.name = some f.sig.2) :
    ∀ f ∈ fs, F.lookup f.name = some f.sig.2 := by
  cases fs with
  | nil => simp
  | cons g gs => exact List.forall_mem_cons.2 (List.forall_mem_cons.1 h)

/-- **The helpers are in the table**, if the section's functions are. -/
theorem helpersIn_of {F : Fns} (hF : InTable F (directBlock D perm ls ts).section.fns) :
    HelpersIn F D := by
  have h : ∀ f ∈ helperPFs D, F.lookup f.name = some f.sig.2 := fun f hf =>
    hF f (mem_fns_helpers (List.mem_append_left _ hf))
  simp only [helperPFs, List.mem_append, or_imp, forall_and] at h
  exact ⟨fun n hn => lookup_headed h.1.1 _ (List.mem_map.2 ⟨n, hn, rfl⟩),
    fun n hn => lookup_headed h.1.2 _ (List.mem_map.2 ⟨n, hn, rfl⟩),
    fun n hn => lookup_headed h.2 _ (List.mem_map.2 ⟨n, hn, rfl⟩)⟩

end

/-! ### The addresses -/

section
variable {p : Plan} {d : DirectPlan}

/-- **The constants, the powers and the areas end below `2^256`.** -/
theorem plan_room (hd : DirectOf p d) (htop : p.layout.traceMptr < 2 ^ 32) :
    Room (p.placed d) := by
  -- Strategy: the end of memory is above the interpreter's state and stack, which have room for the
  -- powers and the areas; and above the region `data`, which starts where the payload ends.
  have hs := hd.sizes
  have h1 : p.layout.quotientStateWords = 2 + p.quotient.powers := rfl
  have h2 : p.layout.quotientStackWords = p.quotient.stack := rfl
  have h3 : p.layout.payloadWords = Midfall.Gen.vkHeaderWords + p.quotient.consts +
    p.quotient.programWords + 4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns := rfl
  have h4 : Midfall.Gen.vkHeaderWords = 32 := rfl
  have h5 : p.layout.challengeMptr = p.layout.vkMptr + 32 * p.layout.payloadWords := rfl
  have h6 : p.quotient.powers = (p.placed d).P.m := by rw [hs]; rfl
  have h7 : p.quotient.stack = (p.placed d).areaWords +
      Midfall.Gen.Quotient.scratchWords d.perm d.lookups := by
    rw [hs]; rfl
  have h8 : p.quotient.consts = (p.placed d).P.tableWords.length := by rw [hs]; rfl
  have ht : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ (l.foldl max 0 + 31) / 32 * 32 := by
    intro l x h
    have := (le_foldl_max l 0).2 x h
    omega
  have h9 : p.layout.challengeMptr ≤ p.layout.traceMptr :=
    ht (by iterate 7 apply List.mem_cons_of_mem
           exact List.mem_cons_self)
  have h10 : p.layout.quotientTmp + 32 * p.layout.quotientStateWords +
      max (32 * p.layout.quotientStackWords) Midfall.Gen.modexpBytes ≤ p.layout.traceMptr :=
    ht (by iterate 15 apply List.mem_cons_of_mem
           exact List.mem_cons_self)
  have h11 : (p.placed d).A.vk = p.layout.vkMptr := rfl
  have h12 : (p.placed d).A.numer = p.layout.quotientTmp := rfl
  refine ⟨?_, ?_⟩
  · rw [h11]; omega
  · rw [h12]
    have := le_max_left (32 * p.layout.quotientStackWords) Midfall.Gen.modexpBytes
    omega

/-- **A planned program is `Linked`**: it is clean, it fits, and its functions are in the table. -/
theorem plan_linked {F : Fns} (hd : DirectOf p d) (htop : p.layout.traceMptr < 2 ^ 32)
    (hF : InTable F (blockOf p d).section.fns) : Linked F (p.placed d) where
  toHelpersIn := helpersIn_of hF
  clean := clean_program (directPlan_inv hd.plan).1
  fitted := program_fitted (directPlan_inv hd.plan).1
  room := plan_room hd htop
  addr := plan_addrOk
  ids := fun j g h => hF _ (mem_fns_ids (List.mem_map.2 ⟨(g, j),
    List.mem_zipIdx_iff_getElem?.2 h, rfl⟩))

end

end Midfall.Proofs.Algebra.Stages.Direct
