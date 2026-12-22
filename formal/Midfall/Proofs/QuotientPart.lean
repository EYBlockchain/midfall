import Midfall.Gen.Plan.Build
import Midfall.Gen.Shell
import Midfall.Proofs.Lists

/-!
# Midfall.Proofs.QuotientPart: the quotient of a contract, for both options

## Purpose
The generator has two ways to compute the quotient's identities: a program with an interpreter
(`quotientLowering = vm`), and Solidity code without one (`direct`). The rest of the contract sees
only a record of code, `QuotientSection`, and its part of the key contract, `QuotientCode`. This
file says where the two come from, once for both options, so that the proofs on the chain of
sections, on coverage and on the text take one hypothesis. Layer: all three halves (SPEC §5).

## Main definitions
* `blockOf`: the direct quotient of a plan, for the steps to it.
* `DirectOf`: these steps are the planner's, and the plan has the sizes of their result.
* `QuotientOf`: **a pair of a key part and a verifier part is what the planner makes for a plan**,
  by one of the two options.
* `InTable`: a list of functions is in the table of functions.
* `reservedFns`, `NamesFree`: the quotient's functions have names of their own.

## Main statements
* `directPlan_inv`: when the planner of the direct quotient succeeds, each of its steps did.

## Proof strategy
Each step of the planner is a bind; its success is the success of all steps.

## Assumptions
None.

## Not covered
That a successful `Plan.build` gives a `QuotientOf`: `build_inv` in
`Coverage/Sections/OfBuild.lean`. What each option proves of its section, each time for both options
in one theorem: `QuotientOf.map_ok` (memory), `QuotientOf.names` (functions), `QuotientOf.sites`
(precompile calls), `QuotientOf.accepted` (the check) and `QuotientOf.text` (the text) in
`Midfall/Proofs/Coverage/`, `QuotientOf.good` (the meaning) in `Midfall/Proofs/Algebra/Stages/`.

## References
`Midfall/Gen/Plan/Build.lean`; `Midfall/Gen/Shell.lean` (`QuotientSection`); PLAN §3, decision 107;
ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Assumptions

/-- **The direct quotient of a plan**, for the steps `d` to it. -/
abbrev blockOf (p : Plan) (d : DirectPlan) : Direct.DirectBlock :=
  Direct.directBlock (p.placed d) d.perm d.lookups d.trash

/-- **`d` are the steps of the direct quotient's planner for `p`**, and `p` has the sizes of the
    result. -/
structure DirectOf (p : Plan) (d : DirectPlan) : Prop where
  /-- The planner's steps at the final addresses. -/
  plan : p.directPlan = .ok d
  /-- The sizes that the memory map was made for. -/
  sizes : p.quotient = Direct.directSizes (p.placed d) d.perm d.lookups

/-- **`c` and `Q` are what the planner makes for the plan `p`**, by the option of its input: `c`
    goes into the key contract and `Q` into the verifier. `p` is the final plan, which has the sizes
    of the quotient. -/
inductive QuotientOf (H : Hash) (p : Plan) : QuotientCode → QuotientSection → Prop
  /-- The interpreter: the sizes come from a plan `p₀` that differs from `p` in the sizes only; the
      program is compiled again at the addresses of `p`. -/
  | vm {p₀ : Plan} {q : CompiledQuotient} {b : QuotientBlock} (sizes : p₀.withSizes = .ok p)
      (compiled : p.compile H = .ok q) (block : q.block = .ok b)
      (option : p.input.render.quotientLowering = .vm) : QuotientOf H p q.code b.section
  /-- The direct quotient. -/
  | direct {d : DirectPlan} (of : DirectOf p d)
      (option : p.input.render.quotientLowering = .direct) :
      QuotientOf H p (blockOf p d).code (blockOf p d).section

/-- **The functions `fs` are in the table of functions `F`**, as they are printed. -/
def InTable (F : Fns) (fs : List PFn) : Prop := ∀ f ∈ fs, F.lookup f.name = some (PFn.sig f).2

/-- The names of the functions that every contract may have besides the quotient's. -/
def reservedFns : List String :=
  ["scalar_inv", "transcript_init", "common_word", "common_uncompressed_g1", "squeeze_to",
   "batch_invert", "ec_pairing", "load_acc_coord_shifted", "is_bls_p_minus_one",
   "check_acc_coord_packing", "load_acc_coord", "load_acc_point", "validate_public_accumulator"]

/-- **The names of the quotient's functions are different**, and none is reserved. So each of them
    is found in the table of functions of the contract (`fns_inTable`). -/
structure NamesFree (Q : QuotientSection) : Prop where
  /-- No name occurs twice. -/
  nodup : (Q.fns.map (·.name)).Nodup
  /-- None is one of the other functions. -/
  free : ∀ f ∈ Q.fns, f.name ∉ reservedFns

/-- **When the planner of the direct quotient succeeds, each of its steps did.** -/
theorem directPlan_inv {p : Plan} {d : DirectPlan} (h : p.directPlan = .ok d) :
    Direct.program p.input.vk.cs p.qLayout p.input.vk.csDegree = .ok d.program ∧
      Quotient.permPlan p.input.vk.cs p.input.vk.csDegree p.qWords = .ok d.perm ∧
      Quotient.lookupPlans p.input.vk.cs p.input.vk.csDegree p.qWords = .ok d.lookups ∧
      Quotient.trashTerms p.input.vk.cs p.qWords = .ok d.trash := by
  obtain ⟨P, h1, h⟩ := bind_ok h
  obtain ⟨pp, h2, h⟩ := bind_ok h
  obtain ⟨ls, h3, h⟩ := bind_ok h
  obtain ⟨ts, h4, h⟩ := bind_ok h
  cases h
  exact ⟨h1, h2, h3, h4⟩

end Midfall.Proofs
