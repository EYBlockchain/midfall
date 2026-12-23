import Midfall.Proofs.Coverage.Blocks.Quotient.Block
import Midfall.Proofs.Coverage.Blocks.Quotient.NativeCheck
import Midfall.Proofs.Coverage.Blocks.Quotient.Sites
import Midfall.Proofs.Algebra.Meaning.Quotient.Run

/-!
# Midfall.Examples.Qvm: the quotient interpreter, end to end

## Purpose
Where the two halves about the quotient interpreter meet (PLAN §3 decision 47: it is ordinary
checked code). For **every** program `prog` with `Qvm.wf cfg prog`, the printed block (key check,
key load, registers, the loop over the program, guards) runs as its meaning says, and its meaning is
the reference interpreter's run `Qvm.run`. The bodies of the native arms are parameters under
hypotheses. The tests run the decisions on concrete programs: acceptance, a wrong stack discipline,
an ill-formed program the check accepts, the payload's tail, changed bytes of the payload, a call
that writes over the read-only region. Layer: examples (SPEC §3).

## Main definitions
* `cfg0`, `S0t`: the tests' configuration and start state.
* `verdict`, `good`, `bad`, `ran`: the check's verdicts, and the meaning run on small numbers.
* `nbT`, `natT`: a native body that is not empty, and its meaning.

## Main statements
* `qBlock_holds`: **every run of the printed block ends as its meaning says**, for every
  well-formed program.
* `qBlock_holds_run`: the same, with the meaning computed: `Qvm.run`.
* `p1_holds`: `qBlock_holds_run` for one program and the bodies `nbT`, all hypotheses on the
  bodies proved: they can be met together.
* `#guard`s, in the section "Tests".

## Proof strategy
`block_ok` gives the check's acceptance, `qBlock_sites` the site pass, `block_sem` the meaning;
`holds_block_any` turns them into a statement about the printed Yul. The tests are `#guard`s.

## Assumptions
`Qvm.wf`; `QPre` and the invariant `Inv` at the start (its clause on the read-only region: the code
at the address the variable `vk` holds is one byte, then the payload); the key's size and hash as
the block compares them (`hkey`); and on the native bodies `hnb` (accepted), `hnbs` (no precompile
call), `hnat` (their meaning).

## References
SPEC §7.1, §18.10; PLAN §3 decision 47. The block's text: `Midfall/Ir/Blocks/Quotient/Block.lean`.
-/
set_option autoImplicit false

namespace Midfall.Examples.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Lowering
  Midfall.Proofs.Coverage Midfall.Proofs.Coverage.Qvm Midfall.Proofs.Algebra
  Midfall.Proofs.Algebra.Qvm

/-! ### The composed statements -/

/-- **The printed interpreter runs as its meaning says**, for every well-formed program.
    Reading guide:
    * Statement: take an EVM state that the invariant relates to a start state `S0` with the start
      facts. The check accepts the block, with an exit state above the bound at the program's end;
      every run of the printed block (the table's helpers, then the code) ends as `Post` of the
      block's meaning says, and keeps the memory outside the layout; and some run exists.
    * Hypotheses: `hwf`, the program is well formed; `hP`, `hI`, the start; `hnb`, at each native
      instruction of `prog` the check accepts the body from the bound after the arm's reset, back
      into it; `hnbs`, no body calls a precompile.
    * It does not say: that the meaning is the intended computation (`qBlock_holds_run`); anything
      about an ill-formed program, even one the check accepts.
    * Used by: `qBlock_holds_run`. -/
theorem qBlock_holds (P : Precompiles) (cfg : QCfg) (prog : List QInstr) (hash : Nat) (F : Fns)
    (nb : NK → List PCode) (hwf : Qvm.wf cfg prog = true) (S0 : SState)
      (hP : QPre (qLayout cfg prog) cfg S0)
    (hnb : NatAcc (qLayout cfg prog) cfg prog S0 F nb) (hnbs : ∀ k n, sitesL (toACodeL (nb k)) n =
      some n)
    (env : ExecEnv) (funs : FunEnv (DG (ordinaryCalls P) ExternalGas.any))
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv (qLayout cfg prog) env S0 σ V st) :
    ∃ R, checkL (qC (qLayout cfg prog) F) none S0 0 (qBlock cfg prog hash nb) = .ok R ∧
      OLe (qLayout cfg prog) (some (QBound (qLayout cfg prog) cfg prog S0 (QAbs.fin prog))) R.nx ∧
      TT funs V st (.stmt (.block (emitFns F ++ emitL (qBlock cfg prog hash nb))))
        (fun V' st' o => ∃ Vb, V' = restore V Vb ∧
          Post (qLayout cfg prog) env none S0.ns.length
            (semL (qC (qLayout cfg prog) F) env (Oracle.ordinary P) (qBlock cfg prog hash nb) V σ)
              R Vb st' o
          ∧ MemKeep (qLayout cfg prog) st.memory st'.memory) := by
  obtain ⟨R, hR, -, hle⟩ := block_ok (.of_wf hwf) hwf S0 hP hash hnb S0 (SLe.refl _ _)
  exact ⟨R, hR, hle, holds_block_any P (qC (qLayout cfg prog) F) _ _ (isBlockOf_append F _) S0 R hR
      0
    (qBlock_sites cfg prog hash nb hnbs) env funs V σ st hI⟩

/-- **The printed interpreter computes `Qvm.run`.** Reading guide:
    * Statement: as `qBlock_holds`, and the meaning is computed: the normal end, with the registers
      at the program's end and the store that the reference interpreter `Qvm.run` leaves after the
      whole program, started from top 0 and the store after the key load and the accumulator's
      reset; `y` is the data word `yIdx`, `r` the variable `r`.
    * Hypotheses, besides those of `qBlock_holds`: the variable `vk` holds `A` (`hA`), the code at
      `A` has the size and the hash the block compares with (`hkey`; otherwise it reverts), and
      the native bodies mean `nat` (`hnat`).
    * It does not say: that `Qvm.run` is the circuit's quotient numerator.
    * Used by: `p1_holds`; meant for the generator's quotient phase. -/
theorem qBlock_holds_run (P : Precompiles) (cfg : QCfg) (prog : List QInstr) (hash : Nat) (F : Fns)
    (nb : NK → List PCode) (nat : NK → Nat → Store → Store)
    (hwf : Qvm.wf cfg prog = true) (S0 : SState) (hP : QPre (qLayout cfg prog) cfg S0)
    (hnb : NatAcc (qLayout cfg prog) cfg prog S0 F nb) (hnbs : ∀ k n, sitesL (toACodeL (nb k)) n =
      some n)
    (env : ExecEnv) (funs : FunEnv (DG (ordinaryCalls P) ExternalGas.any))
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv (qLayout cfg prog) env S0 σ V st)
    (A : U256) (hA : look V "vk" = some A)
    (hkey : ExtOp.size.eval env A = BitVec.ofNat 256 ((cfg.romBytes prog).length + 1) ∧
      ExtOp.hash.eval env A = BitVec.ofNat 256 hash)
    (hnat : NatSem (qC (qLayout cfg prog) F) env (Oracle.ordinary P) cfg (encodeProg prog).length
      nb nat
      (σ (.mem .data cfg.yIdx)) V) :
    ∃ R, checkL (qC (qLayout cfg prog) F) none S0 0 (qBlock cfg prog hash nb) = .ok R ∧
      TT funs V st (.stmt (.block (emitFns F ++ emitL (qBlock cfg prog hash nb))))
        (fun V' st' o => ∃ Vb, V' = restore V Vb ∧
          Post (qLayout cfg prog) env none S0.ns.length
            (let y := σ (.mem .data cfg.yIdx)
             let e := Qvm.run cfg (encodeProg prog).length nat ((look V "r").getD 0) y prog 0
               (σStart cfg prog σ) prog.length
             .next (Vq cfg (encodeProg prog).length (absAt prog prog.length) e.1 y V) e.2)
            R Vb st' o ∧
          MemKeep (qLayout cfg prog) st.memory st'.memory) := by
  obtain ⟨R, hR, -, h⟩ := qBlock_holds P cfg prog hash F nb hwf S0 hP hnb hnbs env funs V σ st hI
  refine ⟨R, hR, ?_⟩
  rwa [block_sem (qC (qLayout cfg prog) F) env (Oracle.ordinary P) hash hwf nb nat rfl V A hA hkey
      σ hnat]
    at h

/-! ### Tests

A configuration with a one-word header and three constants, eight data words, two buckets, one
unused word, four powers, four stack words, a one-word tail and two native identities. The start
state binds `vk` and `r` and knows no value; its meaningful slots are those of the main block's
entry: every slot but those that touch the bytes below the payload, from `0x80` on, and the
payload's own. The native bodies are empty unless said otherwise. -/

/-- The test configuration. -/
def cfg0 : QCfg :=
  ⟨0x1000, [0xeeee, 5, 7, 9], 1, 8, 0, 2, 1, 4, 4, Array.replicate 32 0xab, 2⟩
/-- The address of data word `i` for a program of `n` bytes. -/
def dAt (n i : Nat) : Nat := cfg0.dataAddr n + 32 * i
/-- The test start state for a program of `n` bytes. -/
def S0t (n : Nat) : SState :=
  { ns := ["vk", "r"], K := [],
    D := (DSet.all.kill 0x80 cfg0.base).kill cfg0.base (cfg0.dataAddr n), clean := true,
    flags := [] }
/-- The check's verdict on the block with configuration `c` and layout `L`: `some b` when
    accepted (`b`: a normal exit exists), `none` when rejected. -/
def verdictCL (c : QCfg) (L : Layout) (p : List QInstr) : Option Bool :=
  match checkL ⟨L, []⟩ none (S0t (encodeProg p).length) 0 (qBlock c p 77 fun _ => []) with
  | .ok R => some R.nx.isSome
  | .error _ => none
/-- The verdict with the program's own layout. -/
def verdict (p : List QInstr) : Option Bool := verdictCL cfg0 (qLayout cfg0 p) p
/-- `Qvm.wf` and the check both accept `p`, with a normal exit. -/
def good (p : List QInstr) : Bool := Qvm.wf cfg0 p && verdict p == some true
/-- `Qvm.wf` and the check both reject `p`. -/
def bad (p : List QInstr) : Bool := !Qvm.wf cfg0 p && verdict p == none
/-- The layout of `p` with byte `k` of the payload replaced (annotations unchanged). -/
def flipRom (p : List QInstr) (k : Nat) (b : UInt8) : Layout :=
  { qLayout cfg0 p with rom := some ⟨.vk, "vk", (qRom cfg0 p).arr.setIfInBounds k b⟩ }

/-- Every small arm and the three native arms (21 bytes). -/
def p1 : List QInstr := [.pushMem (dAt 21 2), .mulConstU8 1, .addMemU16 (dAt 21 3), .neg,
  .pushMem (dAt 21 4), .add, .mulMemU16 (dAt 21 5), .native .perm, .native (.ident 1),
  .native .lookup]
/-- Seven (constant, pointer) terms, for a program of `n` bytes. -/
def seven (n : Nat) : List (Nat × Nat) := (List.range 7).map fun i => (i % 3, dAt n i)
/-- A `modarith7` with condition, seed and one `LIN7` block, then a native frame (32 bytes). -/
def p2 : List QInstr := [.modarith7 ⟨some (dAt 32 1), some 2, [seven 32], [], [], [], []⟩,
  .native .perm]
/-- The same `modarith7` as the last instruction (31 bytes). -/
def pLast : List QInstr := [.modarith7 ⟨some (dAt 31 1), some 2, [seven 31], [], [], [], []⟩]
/-- A wrong stack discipline: `add` with no spilled word. -/
def pBad : List QInstr := [.pushMem (dAt 7 1), .add, .native .perm]
/-- `neg` with no live top: ill-formed (`wfStep` asks for a live top), but the text has no guard. -/
def pNeg : List QInstr := [.neg]
/-- `push; fold_selector x g` (7 bytes). -/
def pFold (x g : Nat) : List QInstr := [.pushMem (dAt 7 1), .foldSelector x g]
/-- `push; push; fold_selector` (10 bytes): a word is still spilled at the fold. -/
def pSpilled : List QInstr := [.pushMem (dAt 10 1), .pushMem (dAt 10 1), .foldSelector 0 1]
/-- A `modarith7` using the four proved groups (`LIN7` 1, rows 2, extra terms 3, products 2) and
    the pairwise blocks `pairs`; then folded: 10 + 21 + 46 + 9 + 10 + 4 = 100 bytes without
    pairwise block. -/
def m4 (pairs : List (Nat × Nat × List Nat)) (n : Nat) : MA7 :=
  ⟨some (dAt n 1), some 2, [seven n], [(dAt n 0, seven n), (dAt n 7, seven n)], pairs,
    [(0, dAt n 3), (2, dAt n 7), (1, dAt n 0)], [(1, dAt n 2, dAt n 3), (0, dAt n 7, dAt n 7)]⟩
/-- See `m4`. -/
def p4 : List QInstr := [.modarith7 (m4 [] 100), .foldSelector 1 3]
/-- `p4` with one pairwise block (17 more bytes). -/
def pPair : List QInstr := [.modarith7 (m4 [(dAt 117 0, dAt 117 1, List.replicate 13 2)] 117),
  .foldSelector 1 3]

#guard (encodeProg p1).length == 21 && good p1
#guard (encodeProg p2).length == 32 && good p2
-- `fold_selector`: with and without a power, the last bucket and the last power.
#guard (encodeProg (pFold 1 3)).length == 7 && good (pFold 1 3) && good (pFold 0 0)
-- A bucket or a power past its region.
#guard bad (pFold 2 1) && bad (pFold 0 4)
-- A word still spilled at the fold: `wf` rejects it (the deployed programs never do it); the check
-- accepts it, since the text does not look at the stack pointer. The theorems do not cover it.
#guard !Qvm.wf cfg0 pSpilled && verdict pSpilled == some true
-- The native identity's index must be a case of the inner switch: else `default { revert }`, no
-- normal exit.
#guard !Qvm.wf cfg0 [.native (.ident 2)] && verdict [.native (.ident 2)] == some false
-- The four proved groups together.
#guard (encodeProg p4).length == 100 && good p4
-- The pairwise group: the check accepts it, `wf` rejects it (not proved).
#guard (encodeProg pPair).length == 117 && !Qvm.wf cfg0 pPair && verdict pPair == some true
-- A wrong stack discipline: `wf` rejects it, and so does the check (the pop's `mload` is not at
-- the address of `stack[0]`).
#guard bad pBad
-- `neg` without a live top: `wf` rejects it, the check accepts it with a normal exit (the text
-- computes `r - q_top` on the reset top and never reads it; the theorems do not cover it).
#guard !Qvm.wf cfg0 pNeg && verdict pNeg == some true
-- The tail: the last `LIN7` term's full-word read (program bytes 28–59) runs past the 32-byte
-- program; accepted with the one-word tail, rejected without it.
#guard verdictCL { cfg0 with tail := #[] } (qLayout { cfg0 with tail := #[] } p2) p2 == none
-- The same with `modarith7` as the last instruction (31 bytes; ill-formed: it ends with a live
-- top, so the epilogue's guard reverts): accepted without a normal exit with the tail, rejected
-- without it.
#guard verdict pLast == some false &&
  verdictCL { cfg0 with tail := #[] } (qLayout { cfg0 with tail := #[] } pLast) pLast == none
-- Changed bytes (byte 128 is the program's first byte, after four words): an opcode, an operand
-- byte, the next opcode, a `LIN7` term's pointer byte. Each is rejected: the read-only read's
-- annotation no longer matches the payload.
#guard verdictCL cfg0 (flipRom p1 128 0xee) p1 == none
#guard verdictCL cfg0 (flipRom p1 130 0xee) p1 == none
#guard verdictCL cfg0 (flipRom p1 131 0xee) p1 == none
#guard verdictCL cfg0 (flipRom p2 142 0x01) p2 == none
-- The same in `p4`: a row's left pointer (program byte 31), a row term's constant (33), an extra
-- term's pointer (78), a product's right pointer (89), the fold's bucket (97), its power (98).
#guard [31, 33, 78, 89, 97, 98].all fun k => verdictCL cfg0 (flipRom p4 (128 + k) 0x77) p4 == none

/-! #### The meaning, run

`Qvm.run` on small numbers: the reference interpreter computes the sums it is meant to. -/

/-- A store: data word `i` is `10 + i`, bucket `x` is `100 + x`, power `g` is `2 ^ g`, the
    accumulator is `3`. -/
def σt : Store := fun s => match s with
  | .mem .data i => BitVec.ofNat 256 (10 + i)
  | .mem .sel x => BitVec.ofNat 256 (100 + x)
  | .mem .spow g => BitVec.ofNat 256 (2 ^ g)
  | .mem .numer _ => 3
  | _ => 0
/-- The top, the accumulator and bucket `1` after `p`, with modulus `1000003` and `y = 2`. -/
def ran (p : List QInstr) : List Nat :=
  let s := Qvm.run cfg0 (encodeProg p).length (fun _ _ σ => σ) 1000003 2 p 0 σt p.length
  [s.1.toNat, (s.2 (.mem .numer 0)).toNat, (s.2 (.mem .sel 1)).toNat]
-- `data[1] = 11` folded into bucket 1: `3 · 2`, `101 · 2³ + 11`; and without a power.
#guard ran (pFold 1 3) == [11, 6, 819] && ran (pFold 1 0) == [11, 6, 112]
-- `p4`: `data[1] · (9 + L + 10 L' + 17 L' + (5·13 + 9·17 + 7·10) + (7·12·13 + 5·17·17))` with
-- `L = L' = Σ c_i · data[i]` over the seven terms, folded into bucket 1 with power 3.
#guard
  let L := ((List.range 7).map fun i => [5, 7, 9].getD (i % 3) 0 * (10 + i)).sum
  let v := 11 * (9 + L + 10 * L + 17 * L + (5 * 13 + 9 * 17 + 7 * 10) +
    (7 * 12 * 13 + 5 * 17 * 17))
  ran p4 == [v % 1000003, 6, (101 * 8 + v) % 1000003]

/-! #### A native body that is not empty

The generated bodies compute in a block of their own, use the stack's memory as scratch and end
in a fold. `nbT` does the same in three statements, and the three hypotheses on the bodies are
proved of it, so that `qBlock_holds_run` is known to apply. -/

/-- `{ let v := mload(data[1]) mstore(stack[0], v) mstore(acc, addmod(mload(acc), v, r)) }`. -/
def nbT (_ : NK) : List PCode := [.block [
  .letE "v" (.load (ph (dAt 21 1)) .data 1),
  .store (ph (cfg0.stackAddr 21)) .stack 0 (pv "v"),
  .store (ph (cfg0.numerAddr 21)) .numer 0
    (.op3 .addmod (.load (ph (cfg0.numerAddr 21)) .numer 0) (pv "v") (pv "r"))]]

/-- What `nbT` leaves: the scratch word, and the accumulator plus the data word modulo `r`. -/
def natT (r : U256) (_ : NK) (_ : Nat) (σ : Store) : Store :=
  let v := σ (.mem .data 1)
  (σ.set (.mem .stack 0) v).set (.mem .numer 0) (Op3.addmod.eval (σ (.mem .numer 0)) v r)

/-- The bodies `nbT` satisfy the acceptance hypothesis: the check is run on each. -/
theorem nbT_acc : NatAcc (qLayout cfg0 p1) cfg0 p1 (S0t 21) [] nbT := natAcc_of_check
    (by decide +kernel)

/-- The bodies `nbT` mean `natT`, from every register file. -/
theorem nbT_sem (env : ExecEnv) (ω : Oracle) (y : U256) (V : Vars) :
    NatSem (qC (qLayout cfg0 p1) []) env ω cfg0 21 nbT (natT ((look V "r").getD 0)) y V := by
  intro n off τ
  refine ⟨[], ?_⟩
  cases n <;> simp [nbT, natT, natV, Vq, toACodeL, PCode.toACode, PExpr.toAExpr, semL, ACode.sem,
    AExpr.eval, blockRes, restoreV, look_cons, Store.set]

/-- **The composed theorem applies**: for the program `p1` and the bodies `nbT`, from every state
    that the invariant relates to the test start state, with the key's code in place, every run of
    the printed block ends normally, in a state the invariant relates to the store of `Qvm.run`.
    Every hypothesis of `qBlock_holds_run` on the program, the start facts and the bodies is proved
    here, so they can hold together, with bodies that are not empty and the main block's entry
    state. -/
theorem p1_holds (P : Precompiles) (hash : Nat) (env : ExecEnv)
    (funs : FunEnv (DG (ordinaryCalls P) ExternalGas.any)) (V : Vars) (σ : Store) (st : EvmState)
    (hI : Inv (qLayout cfg0 p1) env (S0t 21) σ V st) (A : U256) (hA : look V "vk" = some A)
    (hkey : ExtOp.size.eval env A = BitVec.ofNat 256 ((cfg0.romBytes p1).length + 1) ∧
      ExtOp.hash.eval env A = BitVec.ofNat 256 hash) :
    TT funs V st (.stmt (.block (emitL (qBlock cfg0 p1 hash nbT)))) (fun _ st' o => o = .normal ∧
      let r := (look V "r").getD 0
      ∃ S' W, Inv (qLayout cfg0 p1) env S'
        (Qvm.run cfg0 21 (natT r) r (σ (.mem .data cfg0.yIdx)) p1 0 (σStart cfg0 p1 σ) 10).2
        W st') := by
  have h32 : Fit (qLayout cfg0 p1) cfg0 p1 := .own (by decide +kernel)
  have hb : cfg0.base ≤ cfg0.dataAddr 21 := by decide +kernel
  have hP : QPre (qLayout cfg0 p1) cfg0 (S0t 21) := .of_above h32 (by decide) (by decide)
      (by decide)
    fun r i hi => by
      simp only [S0t, DSet.has_kill_iff]
      exact ⟨⟨rfl, .inr (.inr (Nat.le_trans hb hi))⟩,
        .inr (.inr hi)⟩
  obtain ⟨R, -, h⟩ := qBlock_holds_run P cfg0 p1 hash [] nbT _ (by decide +kernel) (S0t 21) hP
    nbT_acc (fun _ _ => rfl) env funs V σ st hI A hA hkey (nbT_sem env _ _ V)
  exact h.conseq fun _ _ _ ⟨_, _, ⟨ho, _, S', _, _, hS⟩, _⟩ => ⟨ho, S', _, hS⟩

end Midfall.Examples.Qvm
