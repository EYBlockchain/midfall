import Midfall.Proofs.Coverage.Helpers
import Midfall.Proofs.Coverage.Sections.Direct.Rules
import Midfall.Proofs.Coverage.Sections.Quotient.Families

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.FamilyCalls: the calls of the families' functions

## Purpose
The section of the direct quotient calls the functions of the permutation argument, the lookups and
the trash arguments, each once, with the modulus as argument. This file proves that the check
accepts such a call. Layer: coverage (SPEC §3).

## Main definitions
None.

## Main statements
* `family_call_ok`: **the call of a family's function is accepted**, and keeps the state.
* `family_call_from`: the same from any slots that include `numer[0]`.

## Proof strategy
`family_body_ok` accepts the lines after the first; the rule `leaveCall_ok` adds the first line and
the call. The function may return at its first line, so after the call a slot counts as meaningful
if it is at the start and at the end of the body: both are `Dg L R X 0`.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the functions compute.

## References
`Midfall/Gen/Plan/Direct/Section.lean` (`callPC`), `Midfall/Ir/Check.lean` (`ACode.check`); PLAN §3,
decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Direct

section
variable {p : ℕ} {D : Placed p} {perm : PermPlan} {ls : List LookupPlan} {ts : List QTrash}
  {L : Layout} {R : Room} {X : DSet} {F : Fns} {fs : Option (List String)} {ns : List String}
  {K : List (String × U256)}

/-- **The call of a family's function is accepted**, and keeps the state.

    In words: wherever `q_r` is in scope and the slots `Dg L R X 0` are meaningful, the check
    accepts the call `f(q_r)` of a function `f` of the families. After it the same names are
    in scope, the same values known and the same slots meaningful: `numer[0]` and all
    of `X` but the scratch.

    Hypotheses:
    * `E`: the regions are where the memory map has them, and in `X` the data words, the powers of
      `y` and the modulus's word are written (`Env.of_main`).
    * `hW`: the records of the families are well formed.
    * `hF`: the functions of the section are in the table of functions, as they are printed. -/
theorem family_call_ok (E : Env L D.A.toMainMap R X (.weighted D.P.m))
    (hW : FamiliesWf R D perm ls ts)
    (hF : ∀ f ∈ (directBlock D perm ls ts).section.fns, F.lookup f.name = some (PFn.sig f).2)
    {f : PFn} (hf : f ∈ families D perm ls ts) (hq : "q_r" ∈ ns) :
    Acc1 (qC L F) fs (lb ns K (Dg L R X 0)) (callPC f).toACode (lb ns K (Dg L R X 0)) := by
  obtain ⟨body, h1, h2, h3, -⟩ := family_cases hf
  have hb := family_body_ok (F := F) (fs := some ["r"]) E hW hf h3 (family_pow5 hF hf h3)
  have he : toACodeL f.body = .ifNZ (.op1 .iszero (.var "r")) [.leave] :: toACodeL body := by
    rw [h3]; rfl
  have := Direct.leaveCall_ok (C := qC L F) (fs := fs) (ns := ns) (K := K) (f := f.name)
    (q := "q_r") (sig := (PFn.sig f).2) [] (hF f (family_mem hf))
    (by rw [← he]; exact stmtsBeq_refl _) hq h1 h2 (E.free (by decide)) hb
  rw [← he] at this
  exact this.weaken ⟨rfl, fun _ _ h => h, fun r i h => (DSet.has_join_iff ..).mpr ⟨h, h⟩,
    .of_bot rfl rfl⟩

/-- **The call from any slots `X` with `numer[0]`**: the check accepts it, and afterwards the slots
    are `Dg L R X 0`, that is `X` with `numer[0]` and without the scratch. -/
theorem family_call_from (E : Env L D.A.toMainMap R X (.weighted D.P.m))
    (hW : FamiliesWf R D perm ls ts)
    (hF : ∀ f ∈ (directBlock D perm ls ts).section.fns, F.lookup f.name = some (PFn.sig f).2)
    {f : PFn} (hf : f ∈ families D perm ls ts) (hq : "q_r" ∈ ns)
    (hX : X.has L "numer" 0 = true) :
    Acc1 (qC L F) fs (lb ns K X) (callPC f).toACode (lb ns K (Dg L R X 0)) :=
  (family_call_ok E hW hF hf hq).strengthen
    ⟨rfl, fun _ _ h => h, Scratch.sub hX, .of_bot rfl rfl⟩

end

end Midfall.Proofs.Coverage.Qvm
