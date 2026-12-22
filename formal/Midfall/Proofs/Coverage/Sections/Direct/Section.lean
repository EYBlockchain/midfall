import Midfall.Proofs.Coverage.Sections.Direct.Copies
import Midfall.Proofs.Coverage.Sections.Direct.Gates

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Section: the section of the direct quotient

## Purpose
The section of the direct quotient is one block in the main block. This file puts its parts
together: the check accepts the block, from the words that are there after the Lagrange section, and
the sums of the selectors are there afterwards. Layer: coverage (SPEC §3, §11).

## Main definitions
* `FamiliesOk C D fams`: the calls of the functions of the permutation argument, the lookups and the
  trash arguments are accepted.
* `ownNames`: the names that the section declares.

## Main statements
* `result_ok`: the last line.
* `section_ok`: **the check accepts the section.**

## Proof strategy
The parts in order, each from the property of the slots that the one before ends with: the first
three lines (`y`, the word with `r`, the sums), the copies, `q_r`, the powers, the gates, the other
functions, the result. Every part keeps the sums that it does not need, so the selectors' sums are
there at the end.

## Assumptions
None beyond `Fits`, `Sound`, `HelpersIn` and `FamiliesOk`.

## Not covered
The value of `r` and the flags: `Sections/Direct/Accepted.lean`. The other functions:
`Sections/Quotient/Families.lean`.

## References
`Midfall/Gen/Plan/Direct/Section.lean` (`sectionPC`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Ir.Qvm
open Midfall.Proofs.Quotient.Direct

variable {C : Ctx} {fs : Option (List String)} {ns : List String} {p : ℕ} {D : Placed p}

/-- **The calls of the other functions are accepted**, wherever `q_r` is declared: each keeps the
    sums and the powers of `y`. -/
def FamiliesOk (C : Ctx) (D : Placed p) (fams : List PFn) : Prop :=
  ∀ f ∈ fams, ∀ ns, "q_r" ∈ ns →
    AccM C none ns [] [(callPC f).toACode] ns [] (Ready C.L D []) (Ready C.L D [])

/-- The names that the section declares. -/
def ownNames : List String := ["y", "q_r", "q_o", "q_y_pow", "q_p", "q_i"]

/-- **The result**: minus the main sum, into its word of `data`. -/
theorem result_ok (h : Fits C.L D) (hq : "q_r" ∈ ns) :
    AccM C fs ns [] [(resultPC D).toACode] ns [] (Ready C.L D []) (Ready C.L D []) := by
  refine AccM.one fun S hS => ?_
  have hr := hS.read_numer h (Nat.lt_succ_self _)
  have ha := hS.read_data h h.quotEval
  exact ⟨_, Acc1.storeS rfl (ok_op3 rfl (ok_op2 (ok_var hq) (hr.ok rfl rfl)) (ok_var hq))
    (congrArg (fun a => some (BitVec.ofNat 256 a)) ha.addr) ha.room (h.isRom (by decide))
    (DLe.refl _ _), hS.write_data h h.quotEval⟩

/-- **The check accepts the section of the direct quotient**, without what is known of flags and of
    the value of `r`. It starts with the words of the key's payload and of `data`; at the end the
    selectors' sums are there too. `ns` are the names in scope: `r` is one of them, and none is a
    name of the section. -/
theorem section_ok {fams : List PFn} (h : Fits C.L D) (hD : Sound D) (hH : HelpersIn C D)
    (hf : FamiliesOk C D fams) (hr : "r" ∈ ns) (hn : ∀ x ∈ ownNames, x ∉ ns) :
    Acc1 C none (lb ns [] (persD C.L false)) (sectionPC D fams).toACode
      (lb ns [] (persD C.L true)) := by
  -- Strategy: (1) the first two lines, one by one, up to the first `Mem`; (2) the other parts as
  -- `AccM`s in a row; (3) the block is closed, and the last slots have the next cut's
  -- (`Mem.finish`).
  simp only [ownNames, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hn
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn
  have o := h.order
  have ad := h.addrs
  -- (1)
  have l1 : Acc1 C none (lb ns [] (persD C.L false))
      (.letE "y" (.load (.lit D.A.y) "data" (dataIx D.A.dataBase D.A.y)))
      (lb ("y" :: ns) [] (persD C.L false)) := by
    obtain ⟨y1, y2, y3⟩ := h.y
    have hw : dataIx D.A.dataBase D.A.y < (C.L.region "data").words := by rw [o.1, dataIx]; omega
    exact Acc1.letE_low (ok_load rfl (by
      rw [ad.1, dataIx, AExpr.stat]; congr 2; omega) hw (persD_data h.main h.ok false hw)) n1
      (h.free (by decide)) fun _ _ h => by cases h
  have l2 : Acc1 C none (lb ("y" :: ns) [] (persD C.L false))
      (.store (.lit (D.msmAddr 1)) "msm" 1 (.var "r"))
      (lb ("y" :: ns) [] ((persD C.L false).write C.L "msm" 1 1)) :=
    Acc1.storeS rfl (ok_var (by simp [hr])) (by rw [ad.2.2.2.2.2]; rfl)
      (by rw [o.2.2.2.2.2.1]; omega) (h.isRom (by decide)) (DLe.refl _ _)
  -- (2)
  have p1 : AccM C none ("y" :: ns) [] ((zeroPC D).toACode :: toACodeL (copiesPC D))
      ("y" :: ns) [] (Mem C.L D 0 0 []) (Mem C.L D (D.A.nsel + 1) 0 (D.copied.map .vec)) :=
    (zero_ok h (by simp [n3])).append (copies_ok h hD (Nat.zero_le _))
  have p2 : AccM C none ("y" :: ns) [] [(loadR D "q_r").toACode, (powersPC D).toACode]
      ("q_r" :: "y" :: ns) [] (Mem C.L D (D.A.nsel + 1) 0 (D.copied.map .vec))
      (Ready C.L D (D.copied.map .vec)) :=
    AccM.cons (Q := Mem C.L D (D.A.nsel + 1) 0 (D.copied.map .vec))
      (fun S hS => ⟨S, Acc1.letE_low (loadR_ok (hS.read_r h)) (by simp [n2]) (h.free (by decide))
        fun _ _ h => (by cases h), hS⟩)
      (powers_ok h (by simp) (by simp) (by simp [n4]) (by simp [n5]))
  have p3 := gates_ok (fs := none) (ns := "q_r" :: "y" :: ns) h hD hH (by simp) (by simp [n6])
    D.P.gates [] none (D.copied.map .vec) rfl (fun v hv => List.mem_map_of_mem hv)
    (fun u hu => absurd hu List.not_mem_nil) fun _ e => by cases e
  have p4 : AccM C none ("q_r" :: "y" :: ns) [] (toACodeL (fams.map callPC)) ("q_r" :: "y" :: ns) []
      (Ready C.L D []) (Ready C.L D []) := by
    rw [toACodeL_map]
    exact AccM.map (fun f => (callPC f).toACode) (fun _ => Ready C.L D []) fams []
      fun f rest pre e => hf f (by rw [e]; simp) _ (by simp)
  have p5 := result_ok (fs := none) (ns := "q_r" :: "y" :: ns) h (by simp)
  obtain ⟨S', a, hS'⟩ := (((p1.append p2).append p3).append (p4.append p5)) _ (Mem.start h)
  -- (3)
  refine Coverage.Qvm.Acc1.block_to ["q_r", "y"] (T' := lb ("q_r" :: "y" :: ns) [] S')
    ((congrArg (fun cs => Acc C none _ cs _) ?_).mpr (Acc.cons l1 (Acc.cons l2 a)))
    rfl rfl rfl rfl (by simp) (hS'.finish h)
  simp [toACodeL_append, toACodeL_prePC, toACodeL, PCode.toACode, PExpr.toAExpr,
    List.append_assoc]

end Midfall.Proofs.Coverage.Direct
