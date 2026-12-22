import Midfall.Proofs.Algebra.Rules
import Midfall.Proofs.Quotient

/-!
# Midfall.Proofs.Algebra.Meaning.Quotient.Ma7Sem: what `modarith7` computes

## Purpose
The meaning of the `modarith7` arm (template 888–1045) for every instruction `Qvm.wf` admits: it
ends normally with the accumulator of the reference sum `ma7Val` (the seed, the terms of the
`LIN7`, `BILIN7_ROW`, extra linear and extra product groups in order, the optional condition
factor) as the new top, the live top spilled first.

The meaning never reads the payload: a read-only read means its annotation, so the counts and the
term bytes do not enter; only `q_pc`'s arithmetic and the accumulator do. A counted loop runs its
annotated number of iterations (`ACode.sem` of `forN`), which the check tied to the counts.

## Main definitions
* `Vq`, `spillS`: the register file at an abstract state, the spill.
* `accN`: an accumulator taken through `n` steps.
* `linTerm`, `rowTerm`, `prodTerm`, `groupsAcc`, `ma7Val`: the reference sum.

## Main statements
* `cloop_sem`: the meaning of a counted loop, from the meaning of each iteration.
* `grp_sem`: the meaning of a group's loop, from one record's.
* `lin_sem`, `row_sem`, `mem_sem`, `prod_sem`: the groups; `groups_sem`: the five in sequence.
* `ma7_sem`: the meaning of the arm.

## Proof strategy
A record is evaluated once (`m7sem`); `grp_sem` turns it into the loop's `accN`. The outer names of
a nested loop are the prefix `P` of the registers.

## Assumptions
The pairwise group is empty (`MA7.proved`); the other groups have any number of records.

## References
`Midfall/Ir/Blocks/Quotient/Modarith7.lean` (`modarith7PC`), `Rules.lean` (`forIter_exact`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-! ### Counted loops -/

/-- **The meaning of a counted loop**: if iteration `j` (the counter `i` at `j` innermost) takes
    `(FV j, Fσ j)` to `(FV (j + 1), Fσ (j + 1))`, the loop takes `(FV 0, Fσ 0)` to `(FV n, Fσ n)`.
    The `FV j` all have one length (the body only changes values). -/
theorem cloop_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (n : Nat)
    (i : String) (bound : PExpr) (body : Nat → List PCode) (FV : Nat → Vars) (Fσ : Nat → Store)
    (hlen : ∀ j, (FV j).length = (FV 0).length)
    (hb : ∀ j, j < n → blockRes ((i, BitVec.ofNat 256 j) :: FV j)
      (semL C env ω (toACodeL (body j)) ((i, BitVec.ofNat 256 j) :: FV j) (Fσ j)) =
        .next ((i, BitVec.ofNat 256 j) :: FV (j + 1)) (Fσ (j + 1))) :
    (cloopPC n i bound body).toACode.sem C env ω (FV 0) (Fσ 0) = .next (FV n) (Fσ n) := by
  -- Strategy: `forIter_exact` with the counter on top of `FV j`; the post block `i := i + 1`
  -- moves the counter (`Yul.bv_add`); the loop's block drops the counter.
  have hst := forIter_exact
    (iterStep (fun j W τ => blockRes W (semL C env ω (toACodeL (body j)) W τ))
      (fun j W τ => blockRes W (semL C env ω [.assign i (.op2 .add (av i) (al 1))] W τ)))
    (fun j => (i, BitVec.ofNat 256 j) :: FV j) Fσ (fun _ => True) n 0 (fun j _ hj => by
      simp only [Nat.zero_add] at hj
      rw [iterStep, hb j hj]
      simp only [semL, ACode.sem, AExpr.eval, look_cons, ite_true,
        Option.getD_some, ev_add, Yul.bv_add, vset, blockRes, restoreV, List.length_cons,
        Nat.sub_self, List.drop_zero])
  rw [cloopPC_toACode, ACode.sem, show semL C env ω [.letE i (al 0)] (FV 0) (Fσ 0) =
    .next ((i, BitVec.ofNat 256 0) :: FV 0) (Fσ 0) from rfl]
  dsimp only
  rw [hst]
  simp only [Nat.zero_add, implies_true, ite_true, blockRes]
  rw [restoreV_cons _ _ _ (hlen n)]

/-! ### The register file -/

section
variable (cfg : QCfg) (len : Nat)

/-- **The register file at abstract state `a`**, top value `top`, `y`, above `V0` (in the order the
    code before the loop declares them, innermost first). -/
def Vq (a : QAbs) (top y : U256) (V0 : Vars) : Vars :=
  [("q_has_top", BitVec.ofNat 256 a.top.toNat), ("q_top", top),
   ("q_sp", BitVec.ofNat 256 (cfg.stackAddr len + 32 * a.depth)),
   ("q_end", BitVec.ofNat 256 (cfg.progAddr + len)),
   ("q_pc", BitVec.ofNat 256 (cfg.progAddr + a.off)),
   ("q_program_mptr", BitVec.ofNat 256 cfg.progAddr),
   ("q_const_mptr", BitVec.ofNat 256 cfg.constAddr), ("y", y)] ++ V0

/-- A live top is spilled to stack word `depth`. -/
def spillS (a : QAbs) (top : U256) (σ : Store) : Store :=
  if a.top then σ.set (.mem "stack" a.depth) top else σ

/-! ### The reference sum of `modarith7` -/

/-- **An accumulator taken through `n` steps**: step `i` is `f i`. -/
def accN (f : Nat → U256 → U256) (n : Nat) (acc : U256) : U256 :=
  (List.range n).foldl (fun acc i => f i acc) acc

/-- One more step. -/
theorem accN_succ (f : Nat → U256 → U256) (n : Nat) (acc : U256) :
    accN f (n + 1) acc = f n (accN f n acc) := by
  simp only [accN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- One linear term `acc + c·data[p]`. -/
def linTerm (r : U256) (σ : Store) (t : Nat × Nat) (acc : U256) : U256 :=
  Op3.addmod.eval acc (Op3.mulmod.eval (BitVec.ofNat 256 (cAt cfg t.1))
    (σ (.mem "data" (dIdx cfg len t.2))) r) r

/-- One term of a row with left value `x`: `acc + (x·data[p])·c`. -/
def rowTerm (r : U256) (σ : Store) (x : U256) (t : Nat × Nat) (acc : U256) : U256 :=
  Op3.addmod.eval acc (Op3.mulmod.eval (Op3.mulmod.eval x (σ (.mem "data" (dIdx cfg len t.2))) r)
    (BitVec.ofNat 256 (cAt cfg t.1)) r) r

/-- One extra product: `acc + (data[p]·data[q])·c`. -/
def prodTerm (r : U256) (σ : Store) (t : Nat × Nat × Nat) (acc : U256) : U256 :=
  Op3.addmod.eval acc (Op3.mulmod.eval (Op3.mulmod.eval (σ (.mem "data" (dIdx cfg len t.2.1)))
    (σ (.mem "data" (dIdx cfg len t.2.2))) r) (BitVec.ofNat 256 (cAt cfg t.1)) r) r

/-- A `LIN7` block: its seven terms in order. -/
def linBlock (r : U256) (σ : Store) (b : List (Nat × Nat)) (acc : U256) : U256 :=
  accN (fun i => linTerm cfg len r σ (b.getD i (0, 0))) 7 acc

/-- A `BILIN7_ROW` block: its seven terms in order. -/
def rowBlock (r : U256) (σ : Store) (b : Nat × List (Nat × Nat)) (acc : U256) : U256 :=
  accN (fun i => rowTerm cfg len r σ (σ (.mem "data" (dIdx cfg len b.1))) (b.2.getD i (0, 0))) 7 acc

/-- **The terms of the groups, in the template's order**, added to `acc`: `LIN7`, `BILIN7_ROW`,
    extra linear terms, extra products (the pairwise group is empty in a well-formed program). -/
def groupsAcc (r : U256) (σ : Store) (m : MA7) (acc : U256) : U256 :=
  accN (fun b => prodTerm cfg len r σ (m.prods.getD b (0, 0, 0))) m.prods.length
    (accN (fun b => linTerm cfg len r σ (m.mems.getD b (0, 0))) m.mems.length
      (accN (fun b => rowBlock cfg len r σ (m.rows.getD b (0, []))) m.rows.length
        (accN (fun b => linBlock cfg len r σ (m.lin.getD b [])) m.lin.length acc)))

/-- The seed: the constant, or 0. -/
def MA7.seedVal (m : MA7) : U256 :=
  match m.seed with | some c => BitVec.ofNat 256 (cAt cfg c) | none => 0

/-- The condition factor of `ma7Val`. -/
def condMul (r : U256) (σ : Store) (m : MA7) (acc : U256) : U256 :=
  match m.cond with
  | some p => Op3.mulmod.eval (σ (.mem "data" (dIdx cfg len p))) acc r
  | none => acc

/-- **The reference sum of `modarith7`** on the store `σ` (after the spill): the seed, plus the
    groups' terms in order, times the condition word when present, all mod `r`. -/
def ma7Val (r : U256) (σ : Store) (m : MA7) : U256 :=
  condMul cfg len r σ m (groupsAcc cfg len r σ m (MA7.seedVal cfg m))

/-- **The registers in the middle of `modarith7`**: the arm's nine names (counts from the word
    `cw`, the accumulator, the condition pointer `cp`, the flags), the opcode, the register file at
    `a'`. -/
def MV (m : MA7) (cw cp acc : U256) (a' : QAbs) (top y : U256) (V0 : Vars) : Vars :=
  [("q_product_count", Op2.byte.eval (BitVec.ofNat 256 4) cw),
   ("q_mem_count", Op2.byte.eval (BitVec.ofNat 256 3) cw),
   ("q_pairwise_count", Op2.byte.eval (BitVec.ofNat 256 2) cw),
   ("q_row_count", Op2.byte.eval (BitVec.ofNat 256 1) cw),
   ("q_lin_count", Op2.byte.eval (BitVec.ofNat 256 0) cw),
   ("q_counts_word", cw), ("q_acc", acc), ("q_cond_ptr", cp),
   ("q_flags", BitVec.ofNat 256 m.flags), ("q_op", BitVec.ofNat 256 33)] ++
    Vq cfg len a' top y V0

end

/-! ### The arm -/

section
variable (C : Ctx) (env : ExecEnv) (ω : Oracle) (cfg : QCfg) (len : Nat)
  (ro : Rom)

/-- **Evaluating a part of `modarith7`'s meaning**: unfold the code and the registers and compute,
    with `Op2.eval` folded except for `add` and the flag bits. -/
macro "m7sem" : tactic => `(tactic| simp [semL, ACode.sem, AExpr.eval, av, al, look_cons, ev_add,
  Yul.bv_add, vset, blockRes, restoreV, MV, Vq, spillS, MA7.seedVal, toACodeL, toACodeL_append,
  constReadPX_toAExpr, accAddPC_toACode, linTermPX_toAExpr, prodTermPX_toAExpr, PExpr.toAExpr,
  term3PC_toACode, rowHeadPC_toACode, prodReadPC_toACode, ma7PrePC_toACode, spillPC_toACode,
  MA7.kLin, MA7.kCounts, QAbs.pushD, Nat.add_assoc, Nat.mul_add, Store.set, *])

/-- **The header's meaning** (template 908–941): the flags, the condition pointer, the seed, the
    counts word, the spill; `q_pc` ends at the `LIN7` group. -/
theorem pre_sem (a : QAbs) (m : MA7) (top y : U256) (V0 : Vars) (σ : Store) :
    semL C env ω (toACodeL (ma7PrePC cfg ro a.off a.depth m))
      (("q_op", BitVec.ofNat 256 33) :: Vq cfg len ⟨a.off + 1, a.depth, a.top⟩ top y V0) σ =
    .next (MV cfg len m (BitVec.ofNat 256 (wAt cfg ro (m.kCounts a.off)))
      (BitVec.ofNat 256 (m.cond.getD 0)) (MA7.seedVal cfg m) ⟨m.kLin a.off, a.pushD, a.top⟩ top y
        V0) (spillS a top σ) := by
  -- Strategy: split on the two flags and the live top; in each case compute.
  obtain ⟨hb1, hb2⟩ := flags_bits m
  rcases hcq : m.cond with _ | p <;> rcases hsq : m.seed with _ | c <;> cases htop : a.top <;>
    simp only [hcq, hsq, Option.isSome, ite_true, ite_false, Bool.false_eq_true] at hb1 hb2 <;>
    m7sem

/-- **The meaning of a group's loop** (outer or inner): `P` are the enclosing loop's names. If one
    record `j`, with the counter `i` at `j`, takes the accumulator through `f j` and `q_pc` from
    byte `k0 + w j` to `k0 + w (j + 1)`, whatever the accumulator, the loop takes it through the `n`
    steps and `q_pc` to `k0 + w n`. -/
theorem grp_sem (m : MA7) (cw cp : U256) (d : Nat) (t : Bool) (top y : U256) (V0 : Vars)
    (σ : Store) (P : Vars) (n w k0 : Nat) (i : String) (bound : PExpr) (body : Nat → List PCode)
    (f : Nat → U256 → U256)
    (hb : ∀ j, j < n → ∀ acc, blockRes ((i, BitVec.ofNat 256 j) ::
        (P ++ MV cfg len m cw cp acc ⟨k0 + w * j, d, t⟩ top y V0))
      (semL C env ω (toACodeL (body j)) ((i, BitVec.ofNat 256 j) ::
        (P ++ MV cfg len m cw cp acc ⟨k0 + w * j, d, t⟩ top y V0)) σ) =
      .next ((i, BitVec.ofNat 256 j) ::
        (P ++ MV cfg len m cw cp (f j acc) ⟨k0 + w * (j + 1), d, t⟩ top y V0)) σ) (acc : U256) :
    (cloopPC n i bound body).toACode.sem C env ω
        (P ++ MV cfg len m cw cp acc ⟨k0, d, t⟩ top y V0) σ =
      .next (P ++ MV cfg len m cw cp (accN f n acc) ⟨k0 + w * n, d, t⟩ top y V0) σ :=
  -- Strategy: `cloop_sem` with the accumulator after `j` steps at iteration `j`.
  cloop_sem C env ω n i bound body
    (fun j => P ++ MV cfg len m cw cp (accN f j acc) ⟨k0 + w * j, d, t⟩ top y V0) (fun _ => σ)
    (fun j => by simp [MV, Vq]) fun j hj => by rw [hb j hj, accN_succ]

section
variable (m : MA7) (cw cp : U256) (k0 d : Nat) (t : Bool) (top y : U256) (V0 : Vars) (σ : Store)
  (acc : U256)

/-- **The `LIN7` group's meaning** (template 943–956). -/
theorem lin_sem : (linGroupPC cfg len ro k0 m.lin).toACode.sem C env ω
      (MV cfg len m cw cp acc ⟨k0, d, t⟩ top y V0) σ =
    .next (MV cfg len m cw cp (accN (fun b => linBlock cfg len ((look V0 "r").getD 0) σ
      (m.lin.getD b [])) m.lin.length acc) ⟨k0 + 21 * m.lin.length, d, t⟩ top y V0) σ := by
  -- Strategy: `grp_sem` twice.
  refine grp_sem C env ω cfg len m cw cp d t top y V0 σ [] _ 21 k0 _ _ _ _ (fun b _ acc => ?_) acc
  have h := grp_sem C env ω cfg len m cw cp d t top y V0 σ [("q_lin_block", BitVec.ofNat 256 b)]
    7 3 (k0 + 21 * b) "q_i" (pd 7) (fun i =>
      term3PC cfg ro (k0 + 21 * b + 3 * i) "q_ptr" ++
      [accAddPC (linTermPX cfg len ((m.lin.getD b []).getD i (0, 0)))])
    (fun i => linTerm cfg len ((look V0 "r").getD 0) σ ((m.lin.getD b []).getD i (0, 0)))
    (fun i _ acc => by m7sem; simp [linTerm]) acc
  simp only [List.cons_append, List.nil_append] at h
  simp only [toACodeL, semL, List.nil_append]
  rw [h]
  simp [blockRes, restoreV, MV, Vq, linBlock, Nat.mul_succ, Nat.add_assoc]

/-- **The `BILIN7_ROW` group's meaning** (template 958–978). -/
theorem row_sem : (rowGroupPC cfg len ro k0 m.rows).toACode.sem C env ω
      (MV cfg len m cw cp acc ⟨k0, d, t⟩ top y V0) σ =
    .next (MV cfg len m cw cp (accN (fun b => rowBlock cfg len ((look V0 "r").getD 0) σ
      (m.rows.getD b (0, []))) m.rows.length acc) ⟨k0 + 23 * m.rows.length, d, t⟩ top y V0) σ := by
  -- Strategy: `grp_sem` twice; the row's head puts the left value above the outer counter.
  refine grp_sem C env ω cfg len m cw cp d t top y V0 σ [] _ 23 k0 _ _ _ _ (fun b _ acc => ?_) acc
  have h := grp_sem C env ω cfg len m cw cp d t top y V0 σ
    [("q_lhs_value", σ (.mem "data" (dIdx cfg len (m.rows.getD b (0, [])).1))),
      ("q_lhs", BitVec.ofNat 256 (m.rows.getD b (0, [])).1), ("q_row_block", BitVec.ofNat 256 b)]
    7 3 (k0 + 23 * b + 2) "q_i" (pd 7) (fun i =>
      let t := (m.rows.getD b (0, [])).2.getD i (0, 0)
      term3PC cfg ro (k0 + 23 * b + 2 + 3 * i) "q_rhs" ++
      [accAddPC (prodTermPX cfg (pv "q_lhs_value")
        (.load (pv "q_rhs") "data" (dIdx cfg len t.2)) t.1)])
    (fun i => rowTerm cfg len ((look V0 "r").getD 0) σ
          (σ (.mem "data" (dIdx cfg len (m.rows.getD b (0, [])).1)))
          ((m.rows.getD b (0, [])).2.getD i (0, 0)))
    (fun i _ acc => by m7sem; simp [rowTerm]) acc
  simp only [List.cons_append, List.nil_append] at h
  simp only [List.nil_append]
  have e : semL C env ω (toACodeL (rowHeadPC cfg len (m.rows.getD b (0, [])).1))
      (("q_row_block", BitVec.ofNat 256 b) ::
        MV cfg len m cw cp acc ⟨k0 + 23 * b, d, t⟩ top y V0) σ =
      .next (("q_lhs_value", σ (.mem "data" (dIdx cfg len (m.rows.getD b (0, [])).1))) ::
        ("q_lhs", BitVec.ofNat 256 (m.rows.getD b (0, [])).1) ::
        ("q_row_block", BitVec.ofNat 256 b) ::
        MV cfg len m cw cp acc ⟨k0 + 23 * b + 2, d, t⟩ top y V0) σ := by m7sem
  rw [toACodeL_append, semL_append, e]
  dsimp only
  simp only [toACodeL, semL]
  rw [h]
  simp [blockRes, restoreV, MV, Vq, rowBlock, Nat.mul_succ, Nat.add_assoc]

/-- **The extra linear terms' meaning** (template 1006–1017). -/
theorem mem_sem : (memGroupPC cfg len ro k0 m.mems).toACode.sem C env ω
      (MV cfg len m cw cp acc ⟨k0, d, t⟩ top y V0) σ =
    .next (MV cfg len m cw cp (accN (fun b => linTerm cfg len ((look V0 "r").getD 0) σ
      (m.mems.getD b (0, 0))) m.mems.length acc) ⟨k0 + 3 * m.mems.length, d, t⟩ top y V0) σ :=
  grp_sem C env ω cfg len m cw cp d t top y V0 σ [] _ 3 k0 _ _ _ _
    (fun b _ acc => by m7sem; simp [linTerm]) acc

/-- **The extra products' meaning** (template 1019–1035). -/
theorem prod_sem : (prodGroupPC cfg len ro k0 m.prods).toACode.sem C env ω
      (MV cfg len m cw cp acc ⟨k0, d, t⟩ top y V0) σ =
    .next (MV cfg len m cw cp (accN (fun b => prodTerm cfg len ((look V0 "r").getD 0) σ
      (m.prods.getD b (0, 0, 0))) m.prods.length acc) ⟨k0 + 5 * m.prods.length, d, t⟩ top y V0) σ :=
  grp_sem C env ω cfg len m cw cp d t top y V0 σ [] _ 5 k0 _ _ _ _
    (fun b _ acc => by m7sem; simp [prodTerm]) acc

/-- **The five groups' meaning** (template 943–1035): the accumulator gains every group's terms in
    order; `q_pc` ends past the last group. -/
theorem groups_sem (o : Nat) (hp : m.pairs = []) :
    semL C env ω (toACodeL (ma7GroupsPC cfg len ro o m))
      (MV cfg len m cw cp acc ⟨m.kLin o, d, t⟩ top y V0) σ =
    .next (MV cfg len m cw cp (groupsAcc cfg len ((look V0 "r").getD 0) σ m acc)
      ⟨m.kProd o + 5 * m.prods.length, d, t⟩ top y V0) σ := by
  have h0 : ∀ V, (pairGroupPC cfg len ro (m.kPair o) m.pairs).toACode.sem C env ω V σ =
      .next V σ := by
    intro V
    simp [hp, pairGroupPC, cloopPC_toACode, forIter, semL, ACode.sem, blockRes, restoreV]
  have e1 : m.kRow o = m.kLin o + 21 * m.lin.length := rfl
  have e2 : m.kPair o = m.kRow o + 23 * m.rows.length := rfl
  have e3 : m.kMem o = m.kPair o := by simp [MA7.kMem, hp]
  have e4 : m.kProd o = m.kMem o + 3 * m.mems.length := rfl
  simp only [ma7GroupsPC, toACodeL, PCode.toACode, semL]
  rw [lin_sem, ← e1]
  dsimp only
  rw [row_sem, ← e2]
  dsimp only
  rw [h0]
  dsimp only
  rw [← e3, mem_sem, ← e4]
  dsimp only
  rw [prod_sem]
  rfl

end

/-- **The tail's meaning** (template 1037–1044): the condition word multiplies the sum, the sum
    becomes the live top. -/
theorem post_sem (m : MA7) (cw acc : U256) (a' : QAbs) (top y : U256) (V0 : Vars) (σ : Store) :
    semL C env ω (toACodeL (ma7PostPC cfg len m))
      (MV cfg len m cw (BitVec.ofNat 256 (m.cond.getD 0)) acc a' top y V0) σ =
    .next (MV cfg len m cw (BitVec.ofNat 256 (m.cond.getD 0))
      (condMul cfg len ((look V0 "r").getD 0) σ m acc) ⟨a'.off, a'.depth, true⟩
      (condMul cfg len ((look V0 "r").getD 0) σ m acc) y V0) σ := by
  -- Strategy: split on the condition and compute.
  obtain ⟨hb1, -⟩ := flags_bits m
  rcases hcq : m.cond with _ | p <;>
    simp only [hcq, Option.isSome, ite_true, ite_false, Bool.false_eq_true] at hb1 <;>
    simp [ma7PostPC_toACode, condMul, hcq, semL, ACode.sem, AExpr.eval, av, al, look_cons, vset,
      blockRes, restoreV, MV, Vq, hb1]

/-- **The arm's meaning**: for every `modarith7` that `wfStep` admits, the arm ends normally with
    the reference sum `ma7Val` (on the store after the spill) as the live top, `q_pc` past the
    instruction, the spilled depth `pushD`. -/
theorem ma7_sem (a : QAbs) (m : MA7) (hw : wfStep cfg len a (.modarith7 m) = true)
    (top y : U256) (V0 : Vars) (σ : Store) :
    semL C env ω (toACodeL (modarith7PC cfg len ro a.off a.depth m))
      (("q_op", BitVec.ofNat 256 33) :: Vq cfg len ⟨a.off + 1, a.depth, a.top⟩ top y V0) σ =
    .next (MV cfg len m (BitVec.ofNat 256 (wAt cfg ro (m.kCounts a.off)))
      (BitVec.ofNat 256 (m.cond.getD 0)) (ma7Val cfg len ((look V0 "r").getD 0) (spillS a top σ) m)
      (stepAbs a (.modarith7 m)) (ma7Val cfg len ((look V0 "r").getD 0) (spillS a top σ) m) y V0)
      (spillS a top σ) := by
  -- Strategy: the three parts in sequence (`semL_append`); the groups end at the instruction's
  -- last byte (`kEnd_eq`).
  simp only [wfStep, MA7.proved, Bool.and_eq_true, List.isEmpty_iff] at hw
  obtain ⟨⟨hok, hp⟩, -⟩ := hw
  rw [modarith7PC, toACodeL_append, toACodeL_append, semL_append, semL_append, pre_sem]
  dsimp only
  rw [groups_sem C env ω cfg len ro m _ _ _ _ _ _ _ _ _ a.off hp]
  dsimp only
  rw [post_sem]
  simp only [ma7Val, stepAbs, kEnd_eq hok hp]

end

end Midfall.Proofs.Algebra.Qvm
