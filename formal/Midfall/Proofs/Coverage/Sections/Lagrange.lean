import Midfall.Ir.Blocks.Lagrange
import Midfall.Gen.Plan.Blocks
import Midfall.Proofs.Coverage.Sections.LagrangeParts
import Midfall.Proofs.Lowering.Assemble

/-!
# Midfall.Proofs.Coverage.Sections.Lagrange: the Lagrange section is accepted

## Purpose
The section between the transcript and the quotient (`lagrangePC`): the Lagrange values at the
evaluation point and the evaluation of the public inputs. The check accepts it from the cut after
the transcript and it ends at the same cut, for every plan whose numbers satisfy `LagFacts`, and the
planner's numbers do. Layer: coverage (SPEC §3, §11).

## Main definitions
* `LagFacts`: what the section needs of its record and of the memory map.
* `curN`, `curS` (`LagrangeParts.lean`): scope and bound once the cursor `l_i_cptr` is set.

## Main statements
* `lag_ok`: **the section keeps the cut.**
* `LagFacts.of_plan`: the facts hold for the record of a plan with the size conditions.
* `LagFacts.at`: the facts, read in the layout.
* `blind_ok`, `instance_ok`, `results_ok`: the last three groups of statements.

## Proof strategy
The six groups of the block one after the other, each between two bounds that keep the known
cursors; then the scope exit and the test of `success`. A cursor's value in round `j` of a loop is
an explicit number, so every side condition is linear arithmetic on the regions' sizes.

## Assumptions
The names `r` and `success` are in scope (`hr`, `hs`); they are at every cut (`baseNames`).

## Not covered
The values computed. With fewer than two negative rotations the instance loop does not start at the
first public input's entry (`docs/contract-improvements.md`, F5). The words it reads are in `data`
and so are meaningful for the check: the proof needs no lower bound on their number.

## References
`Midfall/Ir/Blocks/Lagrange.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-- **What the Lagrange section needs** of its record `P` and the memory map `m`. -/
structure LagFacts (m : MainMap) (P : LagrangePlan) : Prop where
  /-- The addresses are the map's (`Plan.lagrange`, `rfl`). -/
  vk : P.vkMptr = m.vk
  /-- As `vk`. -/
  ch : P.challengeMptr = m.dataBase
  /-- `THETA_MPTR` is a word of `data`. -/
  theta : m.dataBase ≤ P.thetaMptr ∧ (P.thetaMptr - m.dataBase) % 32 = 0
  /-- The table (`den + 1` words) and the results are in `data`. -/
  tab : P.thetaMptr + 32 * 220 ≤ m.sel ∧ P.den + 1 ≤ 175
  /-- The scratch of `batch_invert` is `inv`, and has room for its `den - 1` products and the frame
      of the modular exponentiation (`LayoutPlan.batchInvertBytes`). -/
  inv : P.batchInvMptr = m.sel ∧ m.sel + 0xc0 + 32 * (P.den - 1) ≤ m.top
  /-- The exponent of `x^n` is a number of squarings below 256. -/
  k : P.k < 256
  /-- The payload has the header words the section reads, up to word 6. -/
  pay : m.vk + 32 * 7 ≤ m.dataBase
  /-- The calldata positions of the public inputs do not wrap. -/
  inst : P.instanceCptr + 32 * P.numInstances < 2 ^ 256

/-- **The facts hold for the record of a plan.** The addresses are the map's by definition; the
    table fits because the evaluations start 220 words after `THETA_MPTR`; the scratch is one of the
    regions below the end of memory. Hypotheses, the size conditions: `hl`, the table ends before
    the window word of the evaluations' positions; `hc`, the calldata is short; `hk`, the domain's
    logarithm is small (`domainOk_le`). -/
theorem LagFacts.of_plan (p : Plan) (codehash certHash : Nat) (b : QuotientSection)
    (hl : max p.ni 1 + p.protocol.rotationLast + 1 ≤ 175)
    (hc : 0x84 + p.layout.proofLen + 32 * p.ni < 2 ^ 64) (hk : p.protocol.k < 256) :
    LagFacts p.layout.mainMap (p.main codehash certHash b).lagrange := by
  have e : (p.main codehash certHash b).lagrange = p.lagrange := rfl
  have hni : p.layout.numInstances = p.ni := rfl
  have hrl : p.layout.rotationLast = p.protocol.rotationLast := rfl
  have hpw : 32 ≤ p.layout.payloadWords := by
    have : p.layout.payloadWords = vkHeaderWords + p.quotient.consts + p.quotient.programWords +
      4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns := rfl
    rw [this, vkHeaderWords]; omega
  have hden : p.lagrange.den = p.ni + p.protocol.rotationLast + (if p.ni = 0 then 1 else 0) := rfl
  have htop : p.layout.selectorAccMptr + p.layout.batchInvertBytes ≤ p.layout.traceMptr :=
    (Midfall.Proofs.Lowering.roundUp_max (by iterate 14 apply List.mem_cons_of_mem
                                             exact List.mem_cons_self)).1
  have hsel : p.layout.selectorAccMptr = p.layout.thetaMptr + 32 * 220 +
      32 * p.layout.numEvals + 128 * p.layout.commitmentG1s := rfl
  have hth : p.layout.thetaMptr = p.layout.challengeMptr + 32 * p.layout.userChallenges := rfl
  have hch : p.layout.challengeMptr = p.layout.vkMptr + 32 * p.layout.payloadWords := rfl
  have hbi : p.layout.batchInvertBytes = 192 + 32 * ((if p.layout.numInstances = 0 then 1 else
      p.layout.numInstances) + p.layout.rotationLast + 1 - 2) := rfl
  have hic : p.layout.instanceCptr = 100 + p.layout.proofLen + 32 := rfl
  rw [e]
  rw [hni, hrl] at hbi
  refine ⟨rfl, rfl, ?_, ?_, ⟨rfl, ?_⟩, hk, ?_, ?_⟩
  · show p.layout.challengeMptr ≤ p.layout.thetaMptr ∧
      (p.layout.thetaMptr - p.layout.challengeMptr) % 32 = 0
    omega
  · show p.layout.thetaMptr + 32 * 220 ≤ p.layout.selectorAccMptr ∧ _
    rw [hden]
    split <;> omega
  · show p.layout.selectorAccMptr + 0xc0 + 32 * (p.lagrange.den - 1) ≤ p.layout.traceMptr
    rw [hden]
    split at hbi <;> split <;> omega
  · show p.layout.vkMptr + 32 * 7 ≤ p.layout.challengeMptr
    omega
  · show p.layout.instanceCptr + 32 * p.ni < 2 ^ 256
    omega

variable {C : Ctx} {m : MainMap}

/-- **The facts, read in the layout** of a main block: every address of the plan is a slot of a
    region, by the regions' bases and linear arithmetic. -/
theorem LagFacts.at (h : IsMain C.L m) (hm : m.ok = true) {P : LagrangePlan} (hP : LagFacts m P) :
    LagAt C.L P ((P.thetaMptr - m.dataBase) / 32 + 26) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hm
  obtain ⟨h1, h2, ⟨h3, h3'⟩, ⟨h4, h4'⟩, ⟨h5, h5'⟩, h6, h7, h8⟩ := hP
  constructor <;> (try intro e) <;> (try simp only [LagrangePlan.xN, LagrangePlan.at',
    LagrangePlan.tab, dataIx, Layout.addr, h.dat, h.vk, h.inv, h1, h2, h5]) <;> omega

/-- **The sum `l_blind`** is accepted: the entries `1 … l-1`, for `l` negative rotations. The cursor
    ends at entry `2 + (l - 2)`, also if `l < 2`. -/
theorem blind_ok (h : IsMain C.L m) (hm : m.ok = true) {P : LagrangePlan} {t : Nat}
    (hP : LagAt C.L P t) {ns : List String} (hn : ∀ x ∈ lagNames, x ∉ ns)
    (hr : "r" ∈ ns) (hs : "success" ∈ ns) :
    Acc C none (tabS C.L P t ("l_i_common" :: "x_n_minus_1" :: tabN ns) P.den false)
      (toACodeL (lBlindPC P)) (curS C.L P t (curN ns) (2 + (P.numNegLagranges - 2))) := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := invZone h hm
  have b1 := C.L.bounded .data
  have hl : P.numNegLagranges ≤ P.den := by unfold LagrangePlan.den; omega
  obtain ⟨a1, a2, -, -, -, -, ⟨a7, a8⟩, -, -⟩ := hP
  simp only [lagNames, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hn
  simp only [lBlindPC, toACodeL, PCode.toACode, PExpr.toAExpr, LagrangePlan.entryE,
    LagrangePlan.xNE, a1, a2]
  unfold tabS curS curN tabN tabK
  sletU
  slet (C.L.addr .data (t + 2))
  refine Acc.cons (Acc1.loopS ["l_i_cptr_end"] (fun j =>
    [("l_i_cptr", BitVec.ofNat 256 (C.L.addr .data (t + (2 + j)))),
     ("l_i_cptr_end", BitVec.ofNat 256 (C.L.addr .data (t + P.numNegLagranges))),
     ("mptr_end", BitVec.ofNat 256 (C.L.addr .data (t + P.den))), ("r", BitVec.ofNat 256 frMod)])
    (fun _ => persD C.L false)
    (fun j =>
      { ns := "l_i_cptr_end" :: curN ns,
        K := [("l_i_cptr", BitVec.ofNat 256 (C.L.addr .data (t + (2 + j)))),
          ("l_i_cptr_end", BitVec.ofNat 256 (C.L.addr .data (t + P.numNegLagranges))),
          ("mptr_end", BitVec.ofNat 256 (C.L.addr .data (t + P.den))),
          ("r", BitVec.ofNat 256 frMod)],
        D := persD C.L false, clean := false, flags := ["success"] })
    (fun j => ?_) ?_ (fun j hj => ⟨?_, ?_⟩) (fun j hj => ?_) (fun j hj => ?_) ?_ (by simp [hs]))
    (Acc.nil (SLe.refl _ _))
  · simp [emitL, ACode.emit, AExpr.toYul, stmtsBeq_refl]
  · slet (C.L.addr .data (t + P.numNegLagranges))
    exact Acc.nil ⟨rfl, by kle [], DLe.refl _ _, FLe.refl _⟩
  · aok
  · refine stat_lt_iff (x := C.L.addr .data (t + (2 + j)))
      (y := C.L.addr .data (t + P.numNegLagranges)) ?_ ?_ ?_ ?_ ?_
    · ev
    · ev
    all_goals simp only [Layout.addr]; omega
  · unfold curN tabN
    apply Acc1.blockS []
    · ssetU
      exact Acc.nil (SLe.refl _ _)
    · kle [hr]
    · simp [hs]
  · unfold curN tabN
    apply Acc1.blockS []
    · sset (C.L.addr .data (t + (2 + (j + 1))))
      exact Acc.nil (SLe.refl _ _)
    · kle [hr]
    · simp [hs]
  · kle [hr]

/-- **The evaluation of the public inputs** is accepted: one Lagrange value and one calldata word
    per round, from where the previous loop left the cursor. -/
theorem instance_ok (h : IsMain C.L m) (hm : m.ok = true) {P : LagrangePlan} {t : Nat}
    (hP : LagAt C.L P t) {ns : List String} (hn : ∀ x ∈ lagNames, x ∉ ns)
    (hr : "r" ∈ ns) (hs : "success" ∈ ns) :
    Acc C none (curS C.L P t (curN ns) (2 + (P.numNegLagranges - 2)))
      (toACodeL (instanceEvalPC P))
      (curS C.L P t ("instance_eval" :: curN ns)
        (2 + (P.numNegLagranges - 2) + P.numInstances)) := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := invZone h hm
  have b1 := C.L.bounded .data
  have hl : P.numInstances + P.numNegLagranges ≤ P.den := by unfold LagrangePlan.den; omega
  obtain ⟨-, a2, -, -, -, -, ⟨a7, a8⟩, -, a9⟩ := hP
  simp only [lagNames, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hn
  simp only [instanceEvalPC, toACodeL, PCode.toACode, PExpr.toAExpr, a2]
  unfold curS curN tabN
  sletU
  have hl2 : 2 + (P.numNegLagranges - 2) + P.numInstances ≤ 176 := by omega
  generalize P.numNegLagranges - 2 = l at *
  refine Acc.cons (Acc1.loopS ["instance_cptr_end", "instance_cptr"] (fun j =>
    [("l_i_cptr", BitVec.ofNat 256 (C.L.addr .data (t + (2 + l + j)))),
     ("instance_cptr", BitVec.ofNat 256 (P.instanceCptr + 32 * j)),
     ("instance_cptr_end", BitVec.ofNat 256 (P.instanceCptr + 32 * P.numInstances)),
     ("mptr_end", BitVec.ofNat 256 (C.L.addr .data (t + P.den))), ("r", BitVec.ofNat 256 frMod)])
    (fun _ => persD C.L false)
    (fun j =>
      { ns := "instance_cptr_end" :: "instance_cptr" :: "instance_eval" :: curN ns,
        K := [("l_i_cptr", BitVec.ofNat 256 (C.L.addr .data (t + (2 + l + j)))),
          ("instance_cptr", BitVec.ofNat 256 (P.instanceCptr + 32 * j)),
          ("instance_cptr_end", BitVec.ofNat 256 (P.instanceCptr + 32 * P.numInstances)),
          ("mptr_end", BitVec.ofNat 256 (C.L.addr .data (t + P.den))),
          ("r", BitVec.ofNat 256 frMod)],
        D := persD C.L false, clean := false, flags := ["success"] })
    (fun j => ?_) ?_ (fun j hj => ⟨?_, ?_⟩) (fun j hj => ?_) (fun j hj => ?_) ?_ (by simp [hs]))
    (Acc.nil (SLe.refl _ _))
  · simp [emitL, ACode.emit, AExpr.toYul, stmtsBeq_refl]
  · slet P.instanceCptr
    slet (P.instanceCptr + 32 * P.numInstances)
    exact Acc.nil ⟨rfl, by kle [], DLe.refl _ _, FLe.refl _⟩
  · aok
  · refine stat_lt_iff (x := P.instanceCptr + 32 * j)
      (y := P.instanceCptr + 32 * P.numInstances) ?_ ?_ (by omega) (by omega) (by omega)
    · ev
    · ev
  · unfold curN tabN
    apply Acc1.blockS []
    · ssetU
      exact Acc.nil (SLe.refl _ _)
    · kle [hr]
    · simp [hs]
  · unfold curN tabN
    apply Acc1.blockS []
    · sset (P.instanceCptr + 32 * (j + 1))
      sset (C.L.addr .data (t + (2 + l + (j + 1))))
      exact Acc.nil (SLe.refl _ _)
    · kle [hr]
    · simp [hs]
  · kle [hr]

/-- **The six results** are accepted: three reads of the table, then six stores over its first
    entries. -/
theorem results_ok (h : IsMain C.L m) (hm : m.ok = true) {P : LagrangePlan} {t e : Nat}
    (hP : LagAt C.L P t) {ns : List String} (hn : ∀ x ∈ lagNames, x ∉ ns) :
    Acc C none (curS C.L P t ("instance_eval" :: curN ns) e) (toACodeL (lagrangeResultsPC P))
      (curS C.L P t ("l_0" :: "l_last" :: "x_n_minus_1_inv" :: "instance_eval" :: curN ns) e) := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := invZone h hm
  have b1 := C.L.bounded .data
  have hl : P.numNegLagranges ≤ P.den := by unfold LagrangePlan.den; omega
  obtain ⟨a1, a2, a3, -, -, -, ⟨a7, a8⟩, -, -⟩ := hP
  simp only [lagNames, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hn
  simp only [lagrangeResultsPC, toACodeL, PCode.toACode, PExpr.toAExpr, LagrangePlan.entryE,
    LagrangePlan.xNE, a1, a2, a3]
  unfold curS curN tabN
  sletU
  sletU
  sletU
  sstore (persD_write_data h hm (by omega))
  sstore (persD_write_data h hm (by omega))
  sstore (persD_write_data h hm (by omega))
  sstore (persD_write_data h hm (by omega))
  sstore (persD_write_data h hm (by omega))
  sstore (persD_write_data h hm (by omega))
  exact Acc.nil (SLe.refl _ _)

/-- **S6: the Lagrange section keeps the cut after the transcript.** For every layout of a main
    block, every plan with `LagFacts`, every call number `site` and every scope `ns` of a cut, the
    check accepts the section and ends clean, with the same scope and slots.

    Hypotheses: `hns` the names in scope are those of a cut, so the block's own names are new;
    `hr`, `hs` the section reads `r` and assigns `success`; `hb` the helper is in the table.

    What it does not say: that the values stored are the Lagrange values. -/
theorem lag_ok (h : IsMain C.L m) (hm : m.ok = true) (P : LagrangePlan) (hP : LagFacts m P)
    (site : Nat) (ns : List String) (hns : ∀ x ∈ ns, x ∈ allNames) (hr : "r" ∈ ns)
    (hs : "success" ∈ ns)
    (hb : C.F.lookup "batch_invert" = some (batchInvertPF (P.batchAt 0)).sig.2) :
    Acc C none (cutS C.L ns false true) (toACodeL (lagrangePC P site))
      (cutS C.L ns false true) := by
  have hat := hP.at h hm
  have hn : ∀ x ∈ lagNames, x ∉ ns := fun x hx hx' =>
    absurd (hns x hx') ((by decide : ∀ x ∈ lagNames, x ∉ allNames) x hx)
  simp only [lagrangePC, lagrangeBlockPC, requireSuccess, toACodeL, PCode.toACode, PExpr.toAExpr,
    toACodeL_append]
  refine Acc.cons
    (T1 :=
      { ns := ns, K := [("r", BitVec.ofNat 256 frMod)], D := persD C.L false, clean := false,
        flags := ["success"] })
    (Acc1.blockS ["l_0", "l_last", "x_n_minus_1_inv", "instance_eval", "l_i_cptr",
      "l_blind", "l_i_common", "x_n_minus_1", "mptr_end", "mptr", "omega", "x_n", "x", "k"]
    ((((((xPow_ok h hm hat (by omega) hn hr).append (den_ok h hm hat hn hr hs site hb)).append
      (values_ok h hm hat hn hr hs)).append (blind_ok h hm hat hn hr hs)).append
      (instance_ok h hm hat hn hr hs)).append (results_ok h hm hat hn)) ?_ ?_) ?_
  · kle [hr]
  · simp [hs]
  · exact Acc.cons (Acc1.guardS hs (Or.inr (by simp)) (by simp [look_cons]))
      (Acc.nil (SLe.refl _ _))

end Midfall.Proofs.Coverage
