import Midfall.Proofs.Coverage.Qvm.Block
import Midfall.Proofs.Lowering.Block
import Midfall.Proofs.Algebra.Qvm.Run

/-!
# Midfall.Examples.Qvm: the quotient interpreter, end to end

## Purpose
Where the layers meet for decision 47 (the quotient interpreter as ordinary checked code). For
**every** program `prog` with `Qvm.wf cfg prog`, the printed interpreter block — key check, key
load, registers, the loop over the program, epilogue — satisfies the lowering statement
`holds_block_any`: from every EVM state the invariant relates to a start state with the start
facts `QPre` (the invariant's `RomVar` clause: the code at the address the variable `vk` holds is
one byte then the payload), every run ends as `Post` of the block's meaning says, keeps memory
outside the layout, and some run exists. The three native arms' bodies are parameters under
hypotheses. The executable tests check the decisions on concrete programs: acceptance, a wrong
stack discipline, an ill-formed program the check accepts, the tail, byte mutations of the
payload, a call writing over the read-only region.

## Main definitions
* `cfg0`, `verdict`, `good`, `bad`, `ran`: the tests' configuration and verdicts.

## Main statements
* `loopSites_id`, `cloop_sites`, `qBlock_sites`: the block has no call sites.
* `qBlock_holds`: **the composed statement**, for every well-formed program.
* `#guard`s: see the section "Tests".

## Proof strategy
`block_ok` and `block_sem` give the check's acceptance and the meaning; the prototype's soundness
theorem turns them into a statement about the emitted Yul. The tests are `#guard`s.

## Assumptions
`Qvm.wf`, `QPre`, the start invariant `Inv`, the key contract's size and hash (`hkey`), and the
native bodies' hypotheses `hnb`, `hnbs`, `hnat`.

## References
SPEC §7.1, PLAN §3 decision 47. `QuotientNumeratorBlock.yul` (pin `33281c58`), `VkLoading.yul`.
-/
set_option autoImplicit false

namespace Midfall.Examples.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Lowering
  Midfall.Proofs.Coverage Midfall.Proofs.Coverage.Qvm Midfall.Proofs.Algebra.Qvm

/-! ### Sites -/

/-- A loop whose iterations have no call sites has none. -/
theorem loopSites_id (fb fp : Nat → Nat → Option Nat) (hb : ∀ i n, fb i n = some n)
    (hp : ∀ i n, fp i n = some n) : ∀ k i n, loopSites fb fp k i n = some n := by
  intro k
  induction k with
  | zero => intro i n; rfl
  | succ k ih => intro i n; simp [loopSites, hb, hp, ih]

/-- A counted loop whose body has no call sites has none. -/
theorem cloop_sites (k : Nat) (x : String) (bd : AExpr) (body : Nat → List ACode)
    (h : ∀ i n, sitesL (body i) n = some n) (n : Nat) : (cloop k x bd body).sites n = some n := by
  simp only [cloop, ACode.sites, sitesL]
  exact loopSites_id _ _ h (fun _ m => by simp) _ _ _

/-- The site pass of a concatenation. -/
theorem sitesL_append : ∀ (xs ys : List ACode) (n : Nat),
    sitesL (xs ++ ys) n = (sitesL xs n).bind (sitesL ys)
  | [], ys, n => by simp [sitesL]
  | x :: xs, ys, n => by
      simp only [List.cons_append, sitesL]
      cases x.sites n with
      | none => rfl
      | some m => exact sitesL_append xs ys m

/-- Closing a site goal of straight-line code with counted loops whose bodies have no sites. -/
macro "sites_tac" : tactic => `(tactic| (intros; simp [sitesL, ACode.sites, term3Read, accAdd]))

/-- The `modarith7` arm has no call sites. -/
theorem ma7_sites (cfg : QCfg) (len : Nat) (rb : List UInt8) (o sd : Nat) (m : MA7) (n : Nat) :
    sitesL (armModarith7 cfg len rb o sd m) n = some n := by
  have hl : ∀ n, (linGroup cfg len rb (m.kLin o) m.lin).sites n = some n := fun n =>
    cloop_sites _ _ _ _ (fun b n => by
      simp only [sitesL]; rw [cloop_sites]; sites_tac) n
  have hr : ∀ n, (rowGroup cfg len rb (m.kRow o) m.rows).sites n = some n := fun n =>
    cloop_sites _ _ _ _ (fun b n => by
      simp only [sitesL, ACode.sites]; rw [cloop_sites]; sites_tac) n
  have hp : ∀ n, (pairGroup cfg len rb (m.kPair o) m.pairs).sites n = some n := fun n =>
    cloop_sites _ _ _ _ (fun b n => by
      simp only [sitesL, ACode.sites]; rw [cloop_sites]; intro i n
      simp only [sitesL, ACode.sites]; rw [cloop_sites]; sites_tac) n
  have hm : ∀ n, (memGroup cfg len rb (m.kMem o) m.mems).sites n = some n := fun n =>
    cloop_sites _ _ _ _ (by sites_tac) n
  have hq : ∀ n, (prodGroup cfg len rb (m.kProd o) m.prods).sites n = some n := fun n =>
    cloop_sites _ _ _ _ (by sites_tac) n
  simp [armModarith7, ma7Pre, ma7Groups, ma7Post, sitesL, ACode.sites, constRead, hl,
    hr, hp, hm, hq]

/-- One iteration has no call sites (whatever its annotations), when the native bodies have none. -/
theorem iter_sites (cfg : QCfg) (len : Nat) (rb : List UInt8) (nb : NK → List ACode)
    (hnbs : ∀ k n, sitesL (nb k) n = some n) (a : QAbs) (i : QInstr) (n : Nat) :
    sitesL (iterBody cfg len rb nb a i) n = some n := by
  have harm : ∀ j n, sitesL (qArms cfg len rb nb a i j) n = some n := by
    intro j n
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [qArms, armPushMem, armAdd, armNeg, armMulConstU8,
        armMemU16, spill, sitesL, ACode.sites]
    | 6 => exact ma7_sites ..
    | 7 | 8 => simp [qArms, armNative, natReset, sitesL, ACode.sites, hnbs]
    | 9 =>
        have h : ∀ j n, sitesL (if j < cfg.nident then nb (.ident j) else [.revert0]) n =
            some n := fun j n => by split <;> simp [hnbs, sitesL, ACode.sites]
        simp [qArms, armIdent, natReset, sitesL, ACode.sites, loopSites_id _ _ h (fun _ _ => rfl)]
    | 10 => simp [qArms, armFold, sitesL, ACode.sites]
    | _ + 11 => simp [qArms, sitesL, ACode.sites]
  simp only [iterBody, sitesL, ACode.sites]
  rw [loopSites_id _ _ harm (fun _ _ => rfl)]

/-- **The block has no call sites**, when the native bodies have none. -/
theorem qBlock_sites (cfg : QCfg) (prog : List QInstr) (hash : Nat) (nb : NK → List ACode)
    (hnbs : ∀ k n, sitesL (nb k) n = some n) : sitesL (qBlock cfg prog hash nb) 0 = some 0 := by
  have hl : ∀ n, (qLoop cfg prog nb).sites n = some n := fun n =>
    loopSites_id _ _ (fun i m => iter_sites cfg _ _ nb hnbs ..) (fun _ m => rfl) _ _ _
  simp [qBlock, qKeyLoad, qPrologue, qEpilogue, sitesL, ACode.sites, hl]

/-! ### The composed statement -/

/-- **The composed lowering statement for the interpreter**, for every well-formed program: from an
    EVM state related by the invariant to a start state `S0` with the start facts (the invariant
    includes `RomVar`: the code at the address the variable `vk` holds is one byte then the
    payload), every run of the printed block ends as `Post` of the block's meaning says (normal
    end: the variables and store of `semL`'s `.next`, related by the invariant to the check's exit
    state, which is above the bound at the end of the program), memory outside the layout is kept,
    and some run exists. Hypotheses on the native bodies `nb`: the check accepts each from the bound
    after the arm's reset into that bound (`hnb`), and none has a call site (`hnbs`). -/
theorem qBlock_holds (P : Precompiles) (cfg : QCfg) (prog : List QInstr) (hash : Nat)
    (nb : NK → List ACode) (hwf : Qvm.wf cfg prog = true) (S0 : SState) (hP : QPre cfg prog S0)
    (hnb : ∀ n off, Acc (qC cfg prog) none (NB cfg prog S0 n off) (nb n) (NB cfg prog S0 n off))
    (hnbs : ∀ k n, sitesL (nb k) n = some n) (env : ExecEnv)
    (funs : FunEnv (DG (ordinaryCalls P) ExternalGas.any))
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv (qLayout cfg prog) env S0 σ V st) :
    ∃ R, checkL (qC cfg prog) none S0 0 (qBlock cfg prog hash nb) = .ok R ∧
      OLe (qLayout cfg prog) (some (QBound cfg prog S0 (QAbs.fin prog))) R.nx ∧
      TT funs V st (.stmt (.block (emitL (qC cfg prog).OT (qBlock cfg prog hash nb))))
        (fun V' st' o => ∃ Vb, V' = restore V Vb ∧
          Post (qLayout cfg prog) env none S0.ns.length
            (semL (qC cfg prog) env (Oracle.ordinary P) (qBlock cfg prog hash nb) V σ) R Vb st' o ∧
          MemKeep (qLayout cfg prog) st.memory st'.memory) := by
  obtain ⟨R, hR', -, hle⟩ := block_ok hwf S0 hP hash hnb S0 (SLe.refl _ _)
  refine ⟨R, hR', hle, ?_⟩
  have hb := isBlockOf_append (qC cfg prog).F (qC cfg prog).OT (qBlock cfg prog hash nb)
  exact holds_block_any P (qC cfg prog) (fun _ _ h => by cases h) _ _ hb S0 R hR' 0
    (qBlock_sites cfg prog hash nb hnbs) env funs V σ st hI

/-- **The composed statement with the meaning computed**: as `qBlock_holds`, and when the code at
    the address `A` that the variable `vk` holds has the expected length and hash (`hA`, `hkey`)
    and the native bodies mean `nat` (`hnat`), every run of the printed block ends as `Post` of the
    normal end with the registers at the end of the program and the store of the reference
    interpreter's run `Qvm.run` over the whole program (from top 0 and the store after the key
    load and the accumulator's reset; `y` the data word `yIdx`, `r` the variable `r`). -/
theorem qBlock_holds_run (P : Precompiles) (cfg : QCfg) (prog : List QInstr) (hash : Nat)
    (nb : NK → List ACode) (nat : NK → Nat → Store → Store)
    (hwf : Qvm.wf cfg prog = true) (S0 : SState) (hP : QPre cfg prog S0)
    (hnb : ∀ n off, Acc (qC cfg prog) none (NB cfg prog S0 n off) (nb n) (NB cfg prog S0 n off))
    (hnbs : ∀ k n, sitesL (nb k) n = some n) (env : ExecEnv)
    (funs : FunEnv (DG (ordinaryCalls P) ExternalGas.any))
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv (qLayout cfg prog) env S0 σ V st)
    (A : U256) (hA : look V "vk" = some A)
    (hkey : ExtOp.size.eval env A = BitVec.ofNat 256 ((cfg.romBytes prog).length + 1) ∧
      ExtOp.hash.eval env A = BitVec.ofNat 256 hash)
    (hnat : NatSem (qC cfg prog) env (Oracle.ordinary P) cfg (encodeProg prog).length nb nat
      (σ (.mem "data" cfg.yIdx)) V) :
    ∃ R, checkL (qC cfg prog) none S0 0 (qBlock cfg prog hash nb) = .ok R ∧
      TT funs V st (.stmt (.block (emitL (qC cfg prog).OT (qBlock cfg prog hash nb))))
        (fun V' st' o => ∃ Vb, V' = restore V Vb ∧
          Post (qLayout cfg prog) env none S0.ns.length
            (.next (Vq cfg (encodeProg prog).length (absAt prog prog.length)
                (Qvm.run cfg (encodeProg prog).length nat ((look V "r").getD 0)
                  (σ (.mem "data" cfg.yIdx)) prog 0
                  (σStart cfg prog σ) prog.length).1
                (σ (.mem "data" cfg.yIdx)) V)
              (Qvm.run cfg (encodeProg prog).length nat ((look V "r").getD 0)
                  (σ (.mem "data" cfg.yIdx)) prog 0
                (σStart cfg prog σ) prog.length).2) R Vb st' o ∧
          MemKeep (qLayout cfg prog) st.memory st'.memory) := by
  obtain ⟨R, hR', -, h⟩ := qBlock_holds P cfg prog hash nb hwf S0 hP hnb hnbs env funs V σ st hI
  refine ⟨R, hR', ?_⟩
  rwa [block_sem (qC cfg prog) env (Oracle.ordinary P) hash hwf nb nat rfl V A hA hkey σ hnat]
    at h

/-! ### Tests

A configuration with a one-word header and three constants, eight data words, two buckets, one
unused word, four powers, four stack words, a one-word tail and two native identities; the start
state binds `vk` and `r`, knows nothing, and has every slot meaningful. The native bodies are
empty. -/

/-- The test configuration. -/
def cfg0 : QCfg := ⟨0x1000, [0xeeee, 5, 7, 9], 1, 8, 0, 2, 1, 4, 4, List.replicate 32 0xab, 2⟩
/-- The address of data word `i` for a program of `n` bytes. -/
def dAt (n i : Nat) : Nat := cfg0.dataAddr n + 32 * i
/-- The test start state. -/
def S0t : SState := ⟨["vk", "r"], [], DSet.all, true, []⟩
/-- The check's verdict on the block with configuration `c` and layout `L`: `some b` when
    accepted (`b`: a normal exit exists), `none` when rejected. -/
def verdictCL (c : QCfg) (L : Layout) (p : List QInstr) : Option Bool :=
  match checkL ⟨L, [], fun _ => none⟩ none S0t 0 (qBlock c p 77 fun _ => []) with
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
  { qLayout cfg0 p with rom := some ⟨"vk", "vk", (cfg0.romBytes p).set k b⟩ }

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
/-- `neg` with no live top: ill-formed (`wfStep` asks for a live top), but the pin has no guard. -/
def pNeg : List QInstr := [.neg]
/-- `push; fold_selector x g` (7 bytes). -/
def pFold (x g : Nat) : List QInstr := [.pushMem (dAt 7 1), .foldSelector x g]
/-- `push; push; fold_selector` (10 bytes): a word is still spilled at the fold. -/
def pSpilled : List QInstr := [.pushMem (dAt 10 1), .pushMem (dAt 10 1), .foldSelector 0 1]
/-- A `modarith7` using the four proved groups (`LIN7` 1, rows 2, extra terms 3, products 2),
    folded: 10 + 21 + 46 + 9 + 10 + 4 = 100 bytes. -/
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
-- accepts it, since the pin does not look at the stack pointer. The theorems do not cover it.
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
-- `neg` without a live top: `wf` rejects it, the check accepts it with a normal exit (the pin
-- computes `r - q_top` on the reset top and never reads it; the theorems do not cover it).
#guard !Qvm.wf cfg0 pNeg && verdict pNeg == some true
-- The tail: the last `LIN7` term's full-word read (program bytes 28–59) runs past the 32-byte
-- program; accepted with the one-word tail, rejected without it.
#guard verdictCL { cfg0 with tail := [] } (qLayout { cfg0 with tail := [] } p2) p2 == none
-- The same with `modarith7` as the last instruction (31 bytes; ill-formed: it ends with a live
-- top, so the epilogue's guard reverts): accepted without a normal exit with the tail, rejected
-- without it.
#guard verdict pLast == some false &&
  verdictCL { cfg0 with tail := [] } (qLayout { cfg0 with tail := [] } pLast) pLast == none
-- Mutations (byte 128 is the program's first byte, after four words): an opcode, an operand byte,
-- the next opcode, a `LIN7` term's pointer byte. Each is rejected: the read-only read's annotation
-- no longer matches the payload.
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
  | .mem "data" i => BitVec.ofNat 256 (10 + i)
  | .mem "sel" x => BitVec.ofNat 256 (100 + x)
  | .mem "spow" g => BitVec.ofNat 256 (2 ^ g)
  | .mem "numer" _ => 3
  | _ => 0
/-- The top, the accumulator and bucket `1` after `p`, with modulus `1000003` and `y = 2`. -/
def ran (p : List QInstr) : List Nat :=
  let s := Qvm.run cfg0 (encodeProg p).length (fun _ _ σ => σ) 1000003 2 p 0 σt p.length
  [s.1.toNat, (s.2 (.mem "numer" 0)).toNat, (s.2 (.mem "sel" 1)).toNat]
-- `data[1] = 11` folded into bucket 1: `3 · 2`, `101 · 2³ + 11`; and without a power.
#guard ran (pFold 1 3) == [11, 6, 819] && ran (pFold 1 0) == [11, 6, 112]
-- `p4`: `data[1] · (9 + L + 10 L' + 17 L' + (5·13 + 9·17 + 7·10) + (7·12·13 + 5·17·17))` with
-- `L = L' = Σ c_i · data[i]` over the seven terms, folded into bucket 1 with power 3.
#guard
  let L := ((List.range 7).map fun i => [5, 7, 9].getD (i % 3) 0 * (10 + i)).sum
  let v := 11 * (9 + L + 10 * L + 17 * L + (5 * 13 + 9 * 17 + 7 * 10) +
    (7 * 12 * 13 + 5 * 17 * 17))
  ran p4 == [v % 1000003, 6, (101 * 8 + v) % 1000003]

/-! #### A call whose output overlaps the read-only region

Region `vk` (two words at `0x100`, read-only) and region `out` (one word at `0x120`, that is,
`vk`'s second word). From a state where everything is meaningful, a read-only read of `vk[1]` is
accepted; after a call writing `out[0]`, the same read is rejected (the write forgot `vk[1]`). -/

/-- The overlapping layout. -/
def ovL : Layout where
  region r := if r = "vk" then ⟨0x100, 2⟩ else if r = "out" then ⟨0x120, 1⟩ else ⟨0, 0⟩
  bounded r := by repeat' split
                  all_goals decide
  rom := some ⟨"vk", "vk", List.replicate 63 0 ++ [7]⟩
/-- A call writing `out[0]`. -/
def ovCall : ACode := .callRevert 0 ⟨5, al 0x120, "out", 0, 0, al 0x120, "out", 0, 1⟩
/-- The read of `vk[1]` (its value is 7). -/
def ovRead : ACode := .letE "x" (.rom .word (al 0x120) 7)
/-- Accepted (`true`) or rejected. -/
def ovOk (p : List ACode) : Bool :=
  match checkL ⟨ovL, [], fun _ => none⟩ none ⟨[], [], DSet.all, true, []⟩ 0 p with
  | .ok _ => true
  | .error _ => false

#guard ovOk [ovRead]
#guard ovOk [ovCall]
#guard !ovOk [ovCall, ovRead]

end Midfall.Examples.Qvm
