import Midfall.Proofs.Coverage.Sections.Direct.OfPlan
import Midfall.Proofs.Coverage.Sections.Direct.Quiet
import Midfall.Proofs.Coverage.Sections.Direct.Section
import Midfall.Proofs.Coverage.Sections.Quotient.FamiliesPlan
import Midfall.Proofs.Coverage.Sections.Quotient.FamilyCalls

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Accepted: the check accepts the direct quotient

## Purpose
The final theorems on the direct quotient in the coverage proof: for every plan of the generator,
the check accepts the section between the two cuts of the main block; the count of the precompile
calls goes through it; and the names of its functions are free. Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `families_ok`: **the calls of the other identities' functions are accepted** in the section.
* `Midfall.Proofs.Coverage.direct_accepted`: **the check accepts the section.**
* `Midfall.Proofs.Coverage.direct_sites`: **the section makes no precompile call.**
* `Midfall.Proofs.Coverage.direct_names`: **the names of its functions are free.**

## Proof strategy
`section_ok` accepts the section of every program that fits the memory (`Fits`), is sound (`Sound`)
and has its functions in the table (`HelpersIn`), if the calls of the other identities are accepted.
`OfPlan.lean` and `Names.lean` give the first three for a plan. The calls are accepted by
`Qvm.family_call_from`: they write the main sum and the scratch, which no slot of the section
overlaps. The cuts also have the value of `r` and a clean flag state, which the section keeps
(`Acc1.keep_r_of`).

## Assumptions
None beyond the hypotheses of the theorems.

## Not covered
What the section computes, and that the planner succeeds.

## References
`Midfall/Proofs/Coverage/Sections/Cuts.lean` (`cutS`), `Midfall/Proofs/QuotientPart.lean`
(`blockOf`, `DirectOf`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics.EVM (U256)
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct
open Midfall.Ir.Qvm hiding copyRunPC
open Midfall.Proofs.Coverage.Qvm (Dg mainRoom Env FamiliesWf Scratch)

section
variable {p : ℕ} {C : Ctx} {D : Placed p}

/-- **After the call of a family's function the section goes on as before**: the slots of the
    section are neither in the scratch of the families, nor lost by the store into the main sum. -/
theorem ready_scratch {L : Layout} (h : Fits L D) {S : DSet} (hS : Ready L D [] S)
    (hR : Scratch L (mainRoom D.A.toMainMap)) :
    Ready L D [] (Dg L (mainRoom D.A.toMainMap) S 0) := by
  -- Strategy: slot by slot with `Scratch.has_keep`; the main sum by `Scratch.has_numer`.
  have o := h.order
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.addrs
  have hn := a4 0
  have hst : (mainRoom D.A.toMainMap).stack = D.A.stack := rfl
  have hnst : (mainRoom D.A.toMainMap).nst = (D.A.top - D.A.stack) / 32 := rfl
  simp only [Layout.addr] at a1 a2 a3 a5 a6 hn
  have keep : ∀ {r i}, S.has L r i = true →
      ((L.region r).base + 32 * i + 32 ≤ D.A.numer ∨
        D.A.numer + 32 ≤ (L.region r).base + 32 * i ∧
          (L.region r).base + 32 * i + 32 ≤ D.A.stack ∨
        D.A.top ≤ (L.region r).base + 32 * i) →
      (Dg L (mainRoom D.A.toMainMap) S 0).has L r i = true := fun hs hr =>
    hR.has_keep hs (by omega) (by omega) 0 (Nat.zero_le _)
  constructor
  · exact fun i hi => keep (hS.dat i hi) (by rw [a1]; omega)
  · exact fun i hi => keep (hS.vk i hi) (by rw [a2]; omega)
  · exact fun r i hi => keep (hS.far r i hi) (by simp only [Layout.addr] at hi; omega)
  · exact keep hS.r (by rw [a6]; omega)
  · exact fun i hi hz => keep (hS.sel i hi hz) (by rw [a3]; omega)
  · exact fun _ => hR.has_numer 0
  · exact fun i hi => keep (hS.spow i hi) (by rw [a5]; omega)
  · exact hS.sub
  · exact fun _ ha => absurd ha List.not_mem_nil

/-- **The calls of the other identities' functions are accepted in the section.** Hypotheses: `h`:
    the memory map fits the program. `htop`: memory ends below `2^32`. `hW`: the records of the
    arguments are well formed. `hF`: the table has the functions of the section. -/
theorem families_ok {perm : PermPlan} {ls : List LookupPlan} {ts : List QTrash}
    (h : Fits C.L D) (htop : D.A.top < 2 ^ 32)
    (hW : FamiliesWf (mainRoom D.A.toMainMap) D perm ls ts)
    (hF : InTable C.F (directBlock D perm ls ts).section.fns) :
    FamiliesOk C D (families D perm ls ts) := by
  intro f hf ns hq S hS
  have hE : Env C.L D.A.toMainMap (mainRoom D.A.toMainMap) S (.weighted D.P.m) :=
    Env.of_main h.main h.ok htop (fun i hi => hS.dat i (by rw [h.order.1]; exact hi))
      fun n hn => by
        cases hn
        exact ⟨h.spow.ge, h.npow.ge, hS.spow, hS.r⟩
  exact ⟨_, Acc.cons (Qvm.family_call_from (F := C.F) hE hW hF hf hq
    (hS.numer (Nat.lt_succ_self _))) (Acc.nil (SLe.refl _ _)), ready_scratch h hS hE.scratch⟩

end

end Midfall.Proofs.Coverage.Direct

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Assumptions Midfall.Spec

/-- **The check accepts the section of the direct quotient**, for every plan.

    In words: let `p` be a plan of the generator and `d` its direct quotient, at the addresses of
    `p` (`DirectOf`). Before the section the check knows what holds at the cut after the Lagrange
    evaluations: the names of the transcript are in scope, `r` has the value of the modulus, the
    words of `data` and the key's payload are written, no flag is open. Then the check accepts the
    section, with all functions that it calls, and after it the same holds, and the selector buckets
    are written: the cut before the linearization.

    Reading guide:
    * `htop`, `hm`: memory ends below `2^32`, and the regions of the memory map are in order.
    * `hL`: `C.L` is a layout of a main block with this memory map.
    * `hK`, `hrom`: its read-only region is the payload of the key contract that the planner makes
      for this direct quotient.
    * `hF`: the check's table of functions has the functions of the section.

    What it does not say: what the section computes, or that the planner succeeds. The condition
    `DirectOk` is not needed: a successful run of the planner is enough. -/
theorem direct_accepted {I : GenInput} {z : QuotientSizes} {p : Plan} {d : DirectPlan}
    (hp : Plan.of I z = .ok p) (hd : DirectOf p d) (htop : p.layout.traceMptr < 2 ^ 32)
    (hm : p.layout.mainMap.ok = true) {C : Ctx} (hL : IsMain C.L p.layout.mainMap) {K : KeyPlan}
    (hK : p.keyPlan (blockOf p d).code = .ok K)
    (hrom : C.L.rom = some ⟨"vk", "vk", (K.runtime.drop 1).toArray⟩)
    (hF : InTable C.F (blockOf p d).section.fns) :
    Acc C none (cutS C.L (tNames p.transcript) false true)
      [(blockOf p d).section.code.toACode] (cutS C.L (tNames p.transcript) true true) := by
  -- Strategy: the facts of the plan, the triple of the section, then `r` and the flags.
  have h := Direct.Fits.of_plan hp hd hm hL hK hrom
  have hr : "r" ∈ tNames p.transcript := by simp [tNames, baseNames]
  have hn : ∀ x ∈ Direct.ownNames, x ∉ tNames p.transcript := by
    have : ∀ x ∈ Direct.ownNames, x ∉ allNames := by decide
    exact fun x hx hx' => this x hx (mem_allNames hx')
  have hW := Qvm.familiesWf_plan (checked_of_plan hp) hd.plan hd.sizes hm htop
  have hs := Direct.section_ok h (Direct.Sound.of_plan hp hd hm) (Direct.helpers_in _ hF)
    (Direct.families_ok h htop hW hF) hr hn
  exact Acc.cons (Acc1.keep_r_of
    (Direct.quiet_noFlag (Direct.section_quiet _ (families_quiet _ _ _ _)))
    (Direct.section_keeps _ _) hr hs) (Acc.nil (SLe.refl _ _))

/-- **The section of the direct quotient makes no precompile call**: the count of the calls is the
    same after it as before, for any `n`. The hypotheses are not used; they fix which block is
    meant. -/
theorem direct_sites {I : GenInput} {z : QuotientSizes} {p : Plan} {d : DirectPlan}
    (_hp : Plan.of I z = .ok p) (_hd : DirectOf p d) (n : Nat) :
    sitesL [(blockOf p d).section.code.toACode] n = some n :=
  Direct.block_sites _ _ _ _ n

/-- **The functions of the direct quotient have different names, and none has a name that the
    contract uses for another function.** So the check's table has each of them under its name. -/
theorem direct_names {I : GenInput} {z : QuotientSizes} {p : Plan} {d : DirectPlan}
    (_hp : Plan.of I z = .ok p) (_hd : DirectOf p d) : NamesFree (blockOf p d).section :=
  Direct.names_free _ _ _ _

end Midfall.Proofs.Coverage
