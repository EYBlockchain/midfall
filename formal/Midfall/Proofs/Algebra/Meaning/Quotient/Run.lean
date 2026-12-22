import Midfall.Proofs.Algebra.Meaning.Quotient.RecordsSem

/-!
# Midfall.Proofs.Algebra.Meaning.Quotient.Run: what the interpreter computes

## Purpose
The meaning half of decision 47. `Qvm.step` is the reference interpreter of one instruction on the
interpreter's live data (the top register, and the store's words: spill stack, data words), and
`Qvm.run` its fold along a program. The theorems say the annotated interpreter means exactly this:
one iteration from the register file of abstract state `a` ends normally in the register file of
`stepAbs a i` with `Qvm.step`'s result (`iter_sem`), the loop over a well-formed program ends
normally with `Qvm.run`'s result (`loop_sem`), and so does the block (`block_sem`).

The meaning never reads the payload: a read-only read means its annotation (`AExpr.eval`), which
the check verified against the payload (`romOk`) and soundness carries to the bytes in memory.

The native arms' bodies `nb n` are parameters; their meanings `nat n` are parameters too, under the
hypothesis `hnat`: from the register file after the arm's reset (at every program offset), `nb n`
ends normally, keeps every register (it only declares names of its own) and leaves the store
`nat n off τ`.

## Main definitions
* `foldS`: the store after a `fold_selector`.
* `Qvm.step`, `Qvm.run`: the reference interpreter (`modarith7`: `ma7Val`, `Ma7Sem.lean`; a run:
  `runAcc`, `RecordsSem.lean`).
* `NatSem`: the native body's meaning hypothesis.

## Main statements
* `iter_unfold`: an iteration is its arm, after the fetch.
* `iter_sem_on`, `iter_sem`: one iteration, any instruction `wfStep` accepts.
* `loop_sem_on`, `loop_sem`: the loop, for every well-formed program. In the forms `_on`, the
  meaning of a native body is asked only at the store from which it is called.
* `block_sem`: the block, when the code at the key's address has the expected length and hash.

## Proof strategy
`iter_sem_on`: per instruction, one evaluation of the arm's meaning (`modarith7`: `ma7_sem`;
`lin7`, a run: `RecordsSem.lean`; the native frames: `hnat`). `loop_sem_on`: `forIter_exact`
with the register file and `Qvm.run` at index `j`. `block_sem`: the key guard
passes, the registers build `Vq` at the start, `loop_sem`, the epilogue's
two guards are statically false at the end.

## Assumptions
`Qvm.wf`, and `NatSem` for the native bodies.

## References
SPEC §7.1, PLAN §3 decision 47; `Midfall/Ir/Blocks/Quotient/Dispatch.lean` (`iterPC`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-! ### The reference interpreter -/

section
variable (cfg : QCfg) (len : Nat)

/-- **The store after `fold_selector`** with bucket `x`, power `g`, consumed value `v`: the main
    accumulator times `y`; the bucket, times the power word `g` unless `g = 0`, plus `v`. -/
def foldS (r y : U256) (x g : Nat) (v : U256) (σ : Store) : Store :=
  let σ1 := σ.set (.mem "numer" 0) (Op3.mulmod.eval (σ (.mem "numer" 0)) y r)
  let acc := if g = 0 then σ1 (.mem "sel" x)
    else Op3.mulmod.eval (σ1 (.mem "sel" x)) (σ1 (.mem "spow" g)) r
  σ1.set (.mem "sel" x) (Op3.addmod.eval acc v r)

/-- **One instruction of the reference interpreter**, on the top value and the store, at abstract
    state `a`, modulus `r`, batching challenge `y`; `nat n off τ` is the store native body `n`
    leaves (parameter). Pushes spill a live top; `add` and `mul` combine the top with the spilled
    word below it; the in-place arms combine the top with a constant, a data word, a product or a
    run of products (`runAcc`); `lin7` and `modarith7` compute their sum (`linBlock`, `ma7Val`) on
    the store after the spill;
    `fold_selector` is `foldS` (the top's register keeps its value, no longer live); the native
    frames reset the top to 0 and run the body. -/
def Qvm.step (nat : NK → Nat → Store → Store) (r y : U256) (a : QAbs) (i : QInstr) (top : U256)
    (σ : Store) : U256 × Store :=
  match i with
  | .pushMem p => ((spillS a top σ) (.mem "data" (dIdx cfg len p)), spillS a top σ)
  | .pushConstU8 c => (BitVec.ofNat 256 (cAt cfg c), spillS a top σ)
  | .add => (Op3.addmod.eval (σ (.mem "stack" (a.depth - 1))) top r, σ)
  | .mul => (Op3.mulmod.eval (σ (.mem "stack" (a.depth - 1))) top r, σ)
  | .neg => (Op3.addmod.eval 0 (Op2.sub.eval r top) r, σ)
  | .addConstU8 c => (Op3.addmod.eval top (BitVec.ofNat 256 (cAt cfg c)) r, σ)
  | .mulConstU8 c => (Op3.mulmod.eval top (BitVec.ofNat 256 (cAt cfg c)) r, σ)
  | .addMemU16 p => (Op3.addmod.eval top (σ (.mem "data" (dIdx cfg len p))) r, σ)
  | .mulMemU16 p => (Op3.mulmod.eval top (σ (.mem "data" (dIdx cfg len p))) r, σ)
  | .addConstMem p c => (Op3.addmod.eval top (Op3.mulmod.eval (σ (.mem "data" (dIdx cfg len p)))
      (BitVec.ofNat 256 (cAt cfg c)) r) r, σ)
  | .addProd p q => (Op3.addmod.eval top (Op3.mulmod.eval (σ (.mem "data" (dIdx cfg len p)))
      (σ (.mem "data" (dIdx cfg len q))) r) r, σ)
  | .runProdConst ts => (runAcc cfg len r σ ts top, σ)
  | .lin7 ts => (linBlock cfg len r (spillS a top σ) ts 0, spillS a top σ)
  | .modarith7 m => (ma7Val cfg len r (spillS a top σ) m, spillS a top σ)
  | .foldSelector x g => (top, foldS r y x g top σ)
  | .native n => (0, nat n (a.off + (n.width + 1)) σ)

/-- **The reference interpreter along a program**: the top value and store before instruction
    `j`, from `top0` and `σ0`. -/
def Qvm.run (nat : NK → Nat → Store → Store) (r y : U256) (prog : List QInstr) (top0 : U256)
    (σ0 : Store) : Nat → U256 × Store
  | 0 => (top0, σ0)
  | j + 1 => let s := Qvm.run nat r y prog top0 σ0 j
      Qvm.step cfg len nat r y (absAt prog j) (prog.getD j .neg) s.1 s.2

end

/-! ### One iteration -/

section
variable (C : Ctx) (env : ExecEnv) (ω : Oracle) (cfg : QCfg) (len : Nat)
  (ro : Rom) (nb : NK → List PCode) (ops : List Nat)

/-- The variables a native arm has declared before its body: the opcode, the identity's index. -/
def natV : NK → Vars
  | .ident k => [("q_native_idx", BitVec.ofNat 256 k), ("q_op", BitVec.ofNat 256 27)]
  | n => [("q_op", BitVec.ofNat 256 n.op)]

/-- **The native bodies' meaning hypothesis**: from the register file after the arm's reset with
    `q_pc` at program byte `off` (the arm's own variables above it), `nb n` ends normally above
    that register file, unchanged, with the store `nat n off τ`. -/
def NatSem (nat : NK → Nat → Store → Store) (y : U256) (V0 : Vars) : Prop :=
  ∀ n off τ, ∃ W, semL C env ω (toACodeL (nb n)) (natV n ++ Vq cfg len ⟨off, 0, false⟩ 0 y V0)
    τ = .next (W ++ (natV n ++ Vq cfg len ⟨off, 0, false⟩ 0 y V0)) (nat n off τ)

/-- **An iteration is its arm**, when the arm is printed (`hi`): the fetch puts the opcode on top
    and advances `q_pc`; the switch runs the opcode's arm in a block. -/
theorem iter_unfold (hops : ∀ x ∈ ops, x < 256) (a : QAbs) (i : QInstr) (hi : i.op ∈ ops)
    (top y : U256) (V0 : Vars) (σ : Store) :
    semL C env ω (toACodeL (iterPC cfg len ro nb ops a i)) (Vq cfg len a top y V0) σ =
      blockRes (("q_op", BitVec.ofNat 256 i.op) :: Vq cfg len ⟨a.off + 1, a.depth, a.top⟩ top y V0)
        (semL C env ω (toACodeL (qArmPC cfg len ro nb a i i.op))
          (("q_op", BitVec.ofNat 256 i.op) :: Vq cfg len ⟨a.off + 1, a.depth, a.top⟩ top y V0)
          σ) := by
  have hs := selSw_op hops hi
  simp only [List.getD_eq_getElem?_getD] at hs
  simp [iterPC_toACode, semL, ACode.sem, AExpr.eval, al, av, look_cons, ev_add, Yul.bv_add, vset,
    Vq, Nat.add_assoc, hs]
  generalize blockRes _ _ = R
  cases R <;> rfl

/-- The layout's arithmetic facts the meaning needs (those `Qvm.wf` decides). -/
structure Fits : Prop where
  /-- The layout ends below `2^32`. -/
  fit : cfg.endAddr len < 2 ^ 32

/-- **Evaluating an arm's meaning**: unfold the arm and the register file and compute. -/
macro "qsem" : tactic => `(tactic| simp [semL, ACode.sem, qArmPC, negPC_toACode, popPC_toACode,
  pushMemU16PC_toACode, pushConstU8PC_toACode, constU8PC_toACode, memU16PC_toACode,
  addConstMemPC_toACode, addProdPC_toACode, constReadPX_toAExpr, foldArgs, foldS,
  AExpr.eval, av, al, look_cons, Op2.eval, Op1.eval, blockRes, restoreV, vset, stepAbs, Qvm.step,
  spillS, Vq, Yul.bv_add, b2w,
  QInstr.op, QInstr.size, QAbs.pushD, Nat.add_assoc, Nat.mul_add, Store.set, *])

/-- **One iteration means one step of the reference interpreter**: from the register file of
    abstract state `a`, the iteration of instruction `i` ends normally, in the register file of
    `stepAbs a i`, with the top value and store of `Qvm.step`. Hypotheses: the instruction's arm is
    printed (`hops`, `hi`: `ops` are its opcodes, one byte each), `wfStep`, the layout
    below `2^32`; and for a native call the meaning of its body,
    from this store only (`hnat`). -/
theorem iter_sem_on (hF : Fits cfg len) (nat : NK → Nat → Store → Store) (y : U256) (V0 : Vars)
    (a : QAbs) (i : QInstr) (hops : ∀ x ∈ ops, x < 256) (hi : i.op ∈ ops)
    (hw : wfStep cfg len a i = true) (top : U256) (σ : Store)
    (hnat : ∀ n, i = .native n →
      let V := natV n ++ Vq cfg len ⟨a.off + (n.width + 1), 0, false⟩ 0 y V0
      ∃ W, semL C env ω (toACodeL (nb n)) V σ = .next (W ++ V) (nat n (a.off + (n.width + 1)) σ)) :
    blockRes (Vq cfg len a top y V0)
      (semL C env ω (toACodeL (iterPC cfg len ro nb ops a i)) (Vq cfg len a top y V0) σ) =
    .next (Vq cfg len (stepAbs a i) (Qvm.step cfg len nat ((look V0 "r").getD 0) y a i top σ).1 y
        V0) (Qvm.step cfg len nat ((look V0 "r").getD 0) y a i top σ).2 := by
  -- Strategy: `iter_unfold`, then per instruction one evaluation of the arm (`qsem`); a push
  -- splits on whether the top is live (the spill); `modarith7` is `ma7_sem`, a native frame
  -- the reset then `hnat`; `fold_selector` splits on the power being 0.
  have hf := hF.fit
  have e1 : cfg.stackAddr len + 32 * cfg.nstack = cfg.endAddr len := rfl
  have hsub : 1 ≤ a.depth → BitVec.ofNat 256 (cfg.stackAddr len + 32 * a.depth) - 32#256 =
      BitVec.ofNat 256 (cfg.stackAddr len + 32 * (a.depth - 1)) := fun h1 => by
    rw [show (32#256) = BitVec.ofNat 256 32 from rfl, Yul.bv_sub (by omega)]
    congr 1; omega
  rw [iter_unfold _ _ _ _ _ _ _ _ hops _ _ hi]
  cases i with
  | neg => qsem
  | addConstU8 c => qsem
  | mulConstU8 c => qsem
  | addMemU16 p => qsem
  | mulMemU16 p => qsem
  | addConstMem p c => qsem
  | addProd p q => qsem
  | runProdConst ts =>
      have hl : (ts.flatMap prodItem).length = 5 * ts.length :=
        length_flatMap_const _ _ 5 fun _ _ => rfl
      simp only [qArmPC, QInstr.op]
      rw [run_sem]
      simp [blockRes, restoreV, Vq, stepAbs, Qvm.step, QInstr.size, hl, Nat.add_assoc,
        Nat.add_comm 3]
  | lin7 ts =>
      obtain ⟨⟨h7, -⟩, -⟩ : (ts.length = 7 ∧ _) ∧ _ := by simpa [wfStep] using hw
      simp only [qArmPC, QInstr.op]
      rw [lin7_sem]
      simp [blockRes, restoreV, Vq, stepAbs, Qvm.step, QInstr.size, linBytes_length ts h7]
  | add | mul =>
      have ⟨ht, h1⟩ : a.top = true ∧ 1 ≤ a.depth := by simpa [wfStep] using hw
      have hsub := hsub h1
      qsem
  | pushMem p => cases ht : a.top <;> qsem
  | pushConstU8 c => cases ht : a.top <;> qsem
  | modarith7 m =>
      simp only [qArmPC, QInstr.op]
      rw [ma7_sem C env ω cfg len ro a m hw]
      simp [blockRes, restoreV, MV, Vq, Qvm.step]
  | foldSelector x g =>
      simp only [wfStep, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨h16, h17⟩ := pay_fields x g hw.1.1.2 hw.2
      have g0 := bv_eq (a := g) (b := 0)
        (Nat.lt_trans hw.2 (by decide)) (by decide)
      -- The operand word is generalized: the kernel would unfold `x * 65536 + 0` in unary.
      simp only [qArmPC, QInstr.op, foldSelectorPC_toACode, foldArgs]
      generalize x * 65536 + g = W at h16 h17 ⊢
      by_cases hz : g = 0
      · subst hz
        qsem
      · have hz' : ¬ BitVec.ofNat 256 g = 0#256 := fun e => hz (g0.mp e)
        qsem
  | native n =>
      obtain ⟨W, hW⟩ := hnat n rfl
      cases n with
      | ident k =>
          simp only [wfStep, Bool.and_eq_true, decide_eq_true_eq] at hw
          simp only [qArmPC, nativeIdentPC_toACode, QInstr.op, NK.op]
          have hh : ∀ cs, semL C env ω (.letE "q_native_idx" (.rom (.top 2) (av "q_pc") k) ::
              .assign "q_pc" (aadd (av "q_pc") (al 2)) :: .assign "q_top" (al 0) ::
              .assign "q_has_top" (al 0) :: .assign "q_sp" (al (cfg.stackAddr len)) :: cs)
              (("q_op", BitVec.ofNat 256 27) :: Vq cfg len ⟨a.off + 1, a.depth, a.top⟩ top y V0) σ =
              semL C env ω cs (natV (.ident k) ++ Vq cfg len ⟨a.off + 3, 0, false⟩ 0 y V0) σ := by
            intro cs
            simp [semL, ACode.sem, AExpr.eval, vset, Vq, natV, look_cons, ev_add, Yul.bv_add,
              Nat.add_assoc]
          rw [hh]
          simp only [semL, ACode.sem, AExpr.eval, natV, List.cons_append, List.nil_append,
            look_cons, ite_true, Option.getD_some]
          rw [selSw_id hw.1 hw.2, ite_eq_left hw.1]
          simp only [natV, List.cons_append, List.nil_append, NK.width] at hW
          rw [hW]
          simp [blockRes, restoreV, Vq, Qvm.step, stepAbs, NK.width]
      | _ =>
          simp only [natV, List.cons_append, List.nil_append, NK.width, NK.op, Nat.zero_add] at hW
          have hr : ∀ op, semL C env ω [.assign "q_top" (al 0), .assign "q_has_top" (al 0),
              .assign "q_sp" (al (cfg.stackAddr len))]
              (("q_op", op) :: Vq cfg len ⟨a.off + 1, a.depth, a.top⟩ top y V0) σ =
              .next (("q_op", op) :: Vq cfg len ⟨a.off + 1, 0, false⟩ 0 y V0) σ := fun op => by
            simp [semL, ACode.sem, AExpr.eval, vset, Vq]
          simp only [qArmPC, nativePermPC_toACode, nativeLookupPC_toACode, QInstr.op, NK.op]
          rw [semL_append, hr]
          dsimp only
          rw [hW]
          simp [blockRes, restoreV, Vq, Qvm.step, stepAbs, NK.width]

/-- **One iteration**, when the native bodies' meaning is known from every store (`NatSem`). -/
theorem iter_sem (hF : Fits cfg len) (nat : NK → Nat → Store → Store) (y : U256) (V0 : Vars)
    (hnat : NatSem C env ω cfg len nb nat y V0) (a : QAbs) (i : QInstr)
    (hops : ∀ x ∈ ops, x < 256) (hi : i.op ∈ ops)
    (hw : wfStep cfg len a i = true) (top : U256) (σ : Store) :
    blockRes (Vq cfg len a top y V0)
      (semL C env ω (toACodeL (iterPC cfg len ro nb ops a i)) (Vq cfg len a top y V0) σ) =
    .next (Vq cfg len (stepAbs a i) (Qvm.step cfg len nat ((look V0 "r").getD 0) y a i top σ).1 y
        V0) (Qvm.step cfg len nat ((look V0 "r").getD 0) y a i top σ).2 :=
  iter_sem_on C env ω cfg len ro nb ops hF nat y V0 a i hops hi hw top σ fun n _ => hnat n _ σ

end

/-! ### The loop -/

section
variable (C : Ctx) (env : ExecEnv) (ω : Oracle)

/-- The register file has the same length whatever the abstract state and values. -/
theorem Vq_length (cfg : QCfg) (len : Nat) (a b : QAbs) (t t' y : U256) (V0 : Vars) :
    (Vq cfg len a t y V0).length = (Vq cfg len b t' y V0).length := by simp [Vq]

/-- **The loop means the reference interpreter's run**: for every well-formed program, from the
    register file at the program's start (top `top0`, store `σ0`), the interpreter loop ends
    normally in the register file at the program's end, with the top value and store of
    `Qvm.run` after the whole program.

    `hnat`: the meaning of a native body is asked only where the program calls it: at instruction
    `j`, from the store that the run has there. A body that reads memory words written before the
    loop needs this form, because it computes its value only from stores that have them. -/
theorem loop_sem_on {cfg : QCfg} {prog : List QInstr} (hwf : Qvm.wf cfg prog = true)
    (nb : NK → List PCode) (nat : NK → Nat → Store → Store) (top0 y : U256) (V0 : Vars)
    (σ0 : Store)
    (hnat : ∀ j n, prog[j]? = some (.native n) →
      let off := (absAt prog j).off + (n.width + 1)
      let σ := (Qvm.run cfg (encodeProg prog).length nat ((look V0 "r").getD 0) y prog top0 σ0 j).2
      let V := natV n ++ Vq cfg (encodeProg prog).length ⟨off, 0, false⟩ 0 y V0
      ∃ W, semL C env ω (toACodeL (nb n)) V σ = .next (W ++ V) (nat n off σ)) :
    (qLoopPC cfg prog nb).toACode.sem C env ω
        (Vq cfg (encodeProg prog).length QAbs.init top0 y V0) σ0 =
      .next (Vq cfg (encodeProg prog).length (absAt prog prog.length)
          (Qvm.run cfg (encodeProg prog).length nat ((look V0 "r").getD 0) y prog top0 σ0
            prog.length).1 y V0)
        (Qvm.run cfg (encodeProg prog).length nat ((look V0 "r").getD 0) y prog top0 σ0
          prog.length).2 := by
  -- Strategy: `forIter_exact` with the register file and the run at index `j`; each iteration is
  -- `iter_sem_on` (its side facts from `wf`), the empty post block changes nothing.
  simp only [Qvm.wf, Bool.and_eq_true, QCfg.ok, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨⟨h, -⟩, -⟩, -⟩, hw⟩ := hwf
  have hw' := ((wfFrom_iff cfg _ prog).mp hw).1
  let FV : Nat → Vars := fun j => Vq cfg (encodeProg prog).length (absAt prog j) (Qvm.run cfg
      (encodeProg prog).length nat ((look V0 "r").getD 0) y prog top0 σ0 j).1 y V0
  let Fσ : Nat → Store := fun j => (Qvm.run cfg (encodeProg prog).length nat
      ((look V0 "r").getD 0) y prog top0 σ0 j).2
  have hst := forIter_exact (iterStep
      (fun i W τ => blockRes W (semL C env ω (toACodeL (iterPC cfg (encodeProg prog).length
        (qRom cfg prog) nb (qOps prog) (absAt prog i) (prog.getD i .neg))) W τ))
      (fun i W τ => blockRes W (.next W τ))) FV Fσ (fun _ => True) prog.length 0
      (fun j _ hj => by
        simp only [Nat.zero_add] at hj
        have e : prog.getD j .neg = prog[j] := by simp [List.getD_eq_getElem?_getD, hj]
        simp only [iterStep, FV, Fσ, e]
        rw [iter_sem_on C env ω cfg _ _ nb _ ⟨h⟩ nat y V0 _ _ (qOps_lt prog)
          (op_mem (List.getElem_mem hj)) (hw' j hj) _ _
          fun n hn => hnat j n (by rw [List.getElem?_eq_getElem hj, hn])]
        simp only [blockRes, restoreV, Nat.sub_self, List.drop_zero, ite_true,
          absAt_succ prog j hj, Qvm.run, e])
  simp only [qLoopPC_toACode, ACode.sem, semL]
  rw [show Vq cfg (encodeProg prog).length QAbs.init top0 y V0 = FV 0 from rfl,
    show σ0 = Fσ 0 from rfl, hst]
  simp only [Nat.zero_add, ite_true, implies_true, blockRes, FV, Fσ]
  rw [restoreV_same _ _ (Vq_length ..)]
  rfl

/-- **The loop**, when the native bodies' meaning is known from every store (`NatSem`). -/
theorem loop_sem {cfg : QCfg} {prog : List QInstr} (hwf : Qvm.wf cfg prog = true)
    (nb : NK → List PCode) (nat : NK → Nat → Store → Store) (top0 y : U256) (V0 : Vars)
    (hnat : NatSem C env ω cfg (encodeProg prog).length nb nat y V0) (σ0 : Store) :
    (qLoopPC cfg prog nb).toACode.sem C env ω
        (Vq cfg (encodeProg prog).length QAbs.init top0 y V0) σ0 =
      .next (Vq cfg (encodeProg prog).length (absAt prog prog.length)
          (Qvm.run cfg (encodeProg prog).length nat ((look V0 "r").getD 0) y prog top0 σ0
            prog.length).1 y V0)
        (Qvm.run cfg (encodeProg prog).length nat ((look V0 "r").getD 0) y prog top0 σ0
          prog.length).2 :=
  loop_sem_on C env ω hwf nb nat top0 y V0 σ0 fun _ n _ => hnat n _ _

end

/-! ### The block -/

/-- The store after the key load and the accumulator's reset: the payload's words in the
    read-only region, the accumulator 0. -/
def σStart (cfg : QCfg) (prog : List QInstr) (σ : Store) : Store :=
  (Store.setCd σ "vk" 0 (cfg.nrom (encodeProg prog).length) 0 (cfg.romBytes prog)).set
    (.mem "numer" 0) 0

/-- **The block means the reference interpreter's run**: when the code at the address the
    variable `vk` holds (`A`) has the expected length and hash, the interpreter block ends normally
    with the registers at the end of the program above `V0` and the store of `Qvm.run` after the
    whole program, from top 0 and the store after the key load and the accumulator's reset; `y` is
    the data word `yIdx`. Hypotheses: `wf`, the layout's read-only region is the payload, the key
    (`hvk`, `hkey`), the native body's meaning (`hnat`). -/
theorem block_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) {cfg : QCfg}
    {prog : List QInstr} (hash : Nat) (hwf : Qvm.wf cfg prog = true)
    (nb : NK → List PCode)
    (nat : NK → Nat → Store → Store) (hC : C.L.rom = some (qRom cfg prog)) (V0 : Vars) (A : U256)
    (hvk : look V0 "vk" = some A)
    (hkey : ExtOp.size.eval env A = BitVec.ofNat 256 ((cfg.romBytes prog).length + 1) ∧
      ExtOp.hash.eval env A = BitVec.ofNat 256 hash) (σ : Store)
    (hnat : NatSem C env ω cfg (encodeProg prog).length nb nat (σ (.mem "data" cfg.yIdx)) V0) :
    semL C env ω (qBlock cfg prog hash nb) V0 σ =
      .next (Vq cfg (encodeProg prog).length (absAt prog prog.length)
          (Qvm.run cfg (encodeProg prog).length nat ((look V0 "r").getD 0)
            (σ (.mem "data" cfg.yIdx)) prog 0 (σStart cfg prog σ) prog.length).1
          (σ (.mem "data" cfg.yIdx)) V0)
        (Qvm.run cfg (encodeProg prog).length nat ((look V0 "r").getD 0)
          (σ (.mem "data" cfg.yIdx)) prog 0 (σStart cfg prog σ) prog.length).2 := by
  -- Strategy: the key guard passes (`hkey`), the load and the registers build `Vq` at the start,
  -- `loop_sem`, then the epilogue's guards are statically false at the end (`wfFrom`'s end
  -- condition and `off_end`).
  have hwf' := hwf
  simp only [Qvm.wf, Bool.and_eq_true, QCfg.ok, decide_eq_true_eq] at hwf'
  obtain ⟨⟨⟨⟨h, -⟩, -⟩, htl⟩, hw⟩ := hwf'
  rw [romBytes_length htl] at hkey
  have hend := ((wfFrom_iff cfg _ prog).mp hw).2
  simp only [Bool.not_eq_true'] at hend
  have ho := off_end (prog := prog)
  have hl := loop_sem C env ω hwf nb nat 0 (σ (.mem "data" cfg.yIdx)) V0 hnat (σStart cfg prog σ)
  have hy : σStart cfg prog σ (.mem "data" cfg.yIdx) = σ (.mem "data" cfg.yIdx) := by
    simp [σStart, Store.set, Store.setCd]
  have hpre : Vq cfg (encodeProg prog).length QAbs.init 0 (σ (.mem "data" cfg.yIdx)) V0 =
      [("q_has_top", 0#256), ("q_top", 0#256),
       ("q_sp", BitVec.ofNat 256 (cfg.stackAddr (encodeProg prog).length)),
       ("q_end", BitVec.ofNat 256 cfg.progAddr + BitVec.ofNat 256 (encodeProg prog).length),
       ("q_pc", BitVec.ofNat 256 cfg.progAddr),
       ("q_program_mptr", BitVec.ofNat 256 cfg.progAddr),
       ("q_const_mptr", BitVec.ofNat 256 cfg.constAddr),
       ("y", σ (.mem "data" cfg.yIdx))] ++ V0 := by
    simp [Vq, QAbs.init, Yul.bv_add]
  have hf : cfg.progAddr + (encodeProg prog).length < 2 ^ 32 := by
    simp only [QCfg.endAddr, QCfg.stackAddr, QCfg.numerAddr, QCfg.selAddr, QCfg.spowAddr,
      QCfg.dataAddr, QCfg.nrom, QCfg.progAddr] at h ⊢; omega
  rw [hpre, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
    List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append] at hl
  simp [qBlock_eq, toACodeL_append, vkKeyPC_toACode, qRegsPC_toACode, qVmRegsPC_toACode,
    semL, ACode.sem, AExpr.eval, hkey, hvk, hC, qRom_name, qRom_bytes, Op1.eval, Op2.eval,
    b2w, look_cons, av, al]
  have hy2 : Store.setCd σ "vk" 0 (cfg.nrom (encodeProg prog).length) 0 (cfg.romBytes prog)
      (.mem "data" cfg.yIdx) = σ (.mem "data" cfg.yIdx) := by simp [Store.setCd]
  rw [hy2, show (Store.setCd σ "vk" 0 (cfg.nrom (encodeProg prog).length) 0
      (cfg.romBytes prog)).set (.mem "numer" 0) 0#256 = σStart cfg prog σ from rfl, hl]
  have hfin : absAt prog prog.length =
      ⟨(encodeProg prog).length, (absAt prog prog.length).depth, false⟩ := by
    cases e : absAt prog prog.length; simp_all
  rw [hfin]
  simp [qEpiloguePC_toACode, semL, ACode.sem, AExpr.eval, Vq, look_cons, Op1.eval, Op2.eval,
    b2w, av]

end Midfall.Proofs.Algebra.Qvm
