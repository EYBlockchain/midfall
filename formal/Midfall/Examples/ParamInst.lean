import Midfall.Proofs.Coverage.Cursor
import Midfall.Examples.Round3

/-!
# Midfall.Examples.ParamInst: the check accepts the instance block, for every parameter value

## Purpose
Regression example (coverage, first loop). The instance block of the deployed contract is a function
of the number of instances `n`, the calldata pointer `cptr0` and the first transcript word `t0`; the
check is proved to accept it for every value, every layout, and every start state satisfying
`InstPre`, from the general theorems only (the cursor-loop rule `Acc1.forCursorPost`,
`check_mono`).

## Main definitions
* The parametric block `instBlockP n cptr0 t0` is the erasure of the builder
  `Midfall.Ir.instBlockPC` and lives next to it (`Midfall.Ir.Blocks.Transcript.Absorb`);
  `instBlockP_excerpt`: the round-3 excerpt's block is `instBlockP 19 0x1ee4 5`.
* `InstPre`: what the start state must satisfy.
* `instE`, `instD`: the cursor entry and the meaningful slots at the head of iteration `j`;
  `instLoopEnd`: the lower bound after the loop (`cursorQ` at `n`); `instFin`: after the block.

## Main statements
* `cw_check`: the check of a `common_word` call site, for any state without flag information.
* `inst_loop`: the loop as a lower-bound triple, from the cursor-loop rule.
* `inst_block`: the block as a lower-bound triple.
* `instBlockP_accepts`: **coverage of the instance block for every `n`**, in readable form.

## Proof strategy
The loop is a cursor loop with a post block (`instance_cptr += 32`), so `Acc1.forCursorPost`
proves its start, its condition and its exit; what is left is one exact evaluation of the check
of the body and of the post block at a symbolic iteration `j`, with the conditional rewrite lemmas
of `Midfall.Proofs.Coverage.Triples` (`check_letE_ok`, `checkL_cons_ok`, …) and `cw_check`.
Values are compared name by name (`look_keepK`, `grind`), slot sets by the tactic `slots`
(`DSet.has_write_iff` and `grind`). Lower bounds carry no flag information (`botF`); the start
state is reached by monotonicity.

## Assumptions
`InstPre` (each field is needed by one check; see the field docstrings).

## References
SPEC §5.6, §5.8, §18.4. Deployed contract lines 926–940. Transcribed from prototype round 4b,
`Proto/Code/ParamInst.lean`, adapted to the five-field static state.
-/
set_option autoImplicit false

namespace Midfall.Examples
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering Midfall.Proofs.Coverage

/-- The context of the parametric blocks: any layout, the excerpt's helper table. -/
def pC (L : Layout) : Ctx := ⟨L, excF⟩

/-- The excerpt's instance block is the parametric one at `n = 19`, `cptr0 = 0x1ee4`, `t0 = 5`. -/
theorem instBlockP_excerpt : excIR[3]? = some (instBlockP 19 0x1ee4 5) := rfl

/-- Names the instance block changes. -/
def instNames : List String := ["buf_len", "success", "instance_cptr", "instance_cptr_end",
    "inst_be"]

/-- `common_word`'s table entry. -/
theorem excF_cw : excF.lookup "common_word" = some ⟨["buf_len", "word"], ["ret"], cwYul⟩ := by
  simp [excF, List.lookup]

open YulSemantics.SyntaxEq in
/-- Every annotated instance of `common_word` erases to its body. -/
theorem cwI_erase (i : Nat) :
    stmtsBeq (emitL [.store (av "buf_len") .tr i (av "word"),
      .assign "ret" (aadd (av "buf_len") (al 32))]) cwYul = true := by
  rw [show emitL [.store (av "buf_len") .tr i (av "word"),
      .assign "ret" (aadd (av "buf_len") (al 32))] = cwYul from rfl]
  decide +kernel

/-- **The check of a `common_word` call site**, for any state: the address argument must be
    statically the address of `tr[i]`. -/
theorem cw_check (L : Layout) (fs : Option (List String)) (S : SState) (i : Nat) (a e : AExpr)
    (x : String) (hc : S.clean = false) (hf : S.flags = []) (hx : x ∈ S.ns) (hao : a.ok L S = true)
    (heo : e.ok L S = true) (ha : a.stat S.K = some (BitVec.ofNat 256 (L.addr .tr i)))
    (hi : i < (L.region .tr).words) (hR : L.RomNamed .vk "vk") (hxk : x ≠ "vk") :
    (ACode.call false [x] "common_word" [a, e] (cwI i)).check (pC L) fs S =
      .ok
        ⟨some
          { ns := S.ns, K := kset S.K x (some (BitVec.ofNat 256 (L.addr .tr i) + 32)),
            D := S.D.write L .tr i 1, clean := false, flags := [] }, none⟩ := by
  have hvf : ∀ y, y ≠ "vk" → L.varFree y = true := fun _ => hR.varFree
  have hro : L.isRom .tr = false := hR.isRom (by decide)
  simp [ACode.check, checkL, pC, excF_cw, cwI_erase, cwI, AExpr.ok, AExpr.stat, hao, heo, ha, hx,
    slotOk, hi, fnStart, known, bindE, atE, exitBlock, exitTo, joinO, kset, look_cons, ksetMany,
    Except.map, Op2.eval, callClean, callFlags, retFlags, setFlag, isFlagE, noFlagL, ACode.noFlag,
    hc, hf, hvf, hro, hxk]

/-- Hypotheses on the start state of the instance block. -/
structure InstPre (L : Layout) (S : SState) (n cptr0 t0 : Nat) : Prop where
  /-- `buf_len` is assigned, so it must be in scope. -/
  bl : "buf_len" ∈ S.ns
  /-- `success` is assigned. -/
  su : "success" ∈ S.ns
  /-- `r` is read. -/
  r : "r" ∈ S.ns
  /-- `let instance_cptr` needs a fresh name. -/
  ic : "instance_cptr" ∉ S.ns
  /-- `let instance_cptr_end` needs a fresh name. -/
  ie : "instance_cptr_end" ∉ S.ns
  /-- `let inst_be` needs a fresh name. -/
  ib : "inst_be" ∉ S.ns
  /-- The `mstore` address must be statically that of `tr[t0]`. -/
  K : look S.K "buf_len" = some (BitVec.ofNat 256 (L.addr .tr t0))
  /-- The `n + 1` words written lie in `tr`. -/
  tr : t0 + n < (L.region .tr).words
  /-- The loop condition compares `cptr0 + 32 j` with `cptr0 + 32 n` without wrap-around. -/
  cp : cptr0 + 32 * n < 2 ^ 256
  /-- The read-only region, if any, and its address variable are called `vk`: the block writes
      neither. -/
  rom : L.RomNamed .vk "vk"

/-- The state after `buf_len := common_word(buf_len, n)` (exactly as the check computes it). -/
def instP0 (L : Layout) (S : SState) (t0 : Nat) : SState :=
  { ns := S.ns, K := kset S.K "buf_len" (some (BitVec.ofNat 256 (L.addr .tr t0) + 32)),
    D := S.D.write L .tr t0 1, clean := false, flags := [] }

/-- The state after `let instance_cptr := cptr0` (exactly as the check computes it). -/
def instP1 (L : Layout) (S : SState) (cptr0 t0 : Nat) : SState :=
  { ns := "instance_cptr" :: S.ns,
    K := kset (instP0 L S t0).K "instance_cptr" (some (BitVec.ofNat 256 cptr0)),
    D := (instP0 L S t0).D, clean := false, flags := [] }

/-- The instance loop's erased body. -/
def instBodyYul : List (Stmt EVM.Op) := emitL (instBodyP 0 0)

open YulSemantics.SyntaxEq in
/-- Every iteration of the instance loop erases to iteration 0. -/
theorem inst_erase (t0 i : Nat) :
    (stmtsBeq (emitL (instBodyP t0 i)) (emitL (instBodyP t0 0)) &&
      stmtsBeq (emitL (instPostP i)) (emitL (instPostP 0))) = true := by
  rw [show emitL (instBodyP t0 i) = instBodyYul from rfl,
    show emitL (instBodyP t0 0) = instBodyYul from rfl,
    show emitL (instPostP i) = emitL (instPostP 0) from rfl,
    show emitL (instPostP 0) = emitL (instPostP 0) from rfl]
  decide +kernel

/-- The instance loop's cursor entry at iteration `j`: `buf_len` is the address of
    `tr[t0 + 1 + j]` (the instance count went to `tr[t0]`). -/
def instE (L : Layout) (t0 j : Nat) : List (String × U256) :=
  [("buf_len", BitVec.ofNat 256 (L.addr .tr (t0 + 1 + j)))]

/-- The instance loop's meaningful slots at the head of iteration `j`: `tr[t0 … t0+j]` written. -/
def instD (L : Layout) (S : SState) (t0 j : Nat) : DSet := S.D.write L .tr t0 (j + 1)

/-- The state after the loop: the head bound of iteration `n` (`cursorQ`, keeping what `S` knows
    outside `instNames`), restricted to the block's scope. -/
def instLoopEnd (L : Layout) (S : SState) (n cptr0 t0 : Nat) : SState :=
  { ns := "instance_cptr" :: S.ns,
    K := scopeK ("instance_cptr" :: S.ns) (cursorQ S "instance_cptr" "instance_cptr_end" cptr0 32 n
      instNames (instE L t0) (instD L S t0) [] n).K, D := instD L S t0 n, clean := false,
    flags := [] }

/-- **The instance loop is accepted for every `n`** (as a lower-bound triple): from the state
    after `let instance_cptr := cptr0`, the check accepts the loop and ends above `instLoopEnd`. -/
theorem inst_loop (L : Layout) (S : SState) (n cptr0 t0 : Nat) (fs : Option (List String))
    (hP : InstPre L S n cptr0 t0) :
    Acc1 (pC L) fs (instP1 L S cptr0 t0)
      (.forN n [.letE "instance_cptr_end" (aadd (av "instance_cptr") (al (32 * n)))]
        (.op2 .lt (av "instance_cptr") (av "instance_cptr_end")) instPostP (instBodyP t0))
      (instLoopEnd L S n cptr0 t0) := by
  -- Strategy: (1) `Acc1.forCursorPost` from `instP1`; (2) one exact evaluation of the body and
  -- one of the post block; (3) `buf_len` and the cursor by `addr`/`ofNat` arithmetic, the slots
  -- by `has_write_iff` and `grind`; (4) the rule keeps what `instP1` knows, `instLoopEnd` what `S`
  -- knows: compare name by name, by `grind`.
  -- (1)
  refine Acc1.weaken (Acc1.forCursorPost "instance_cptr"
    "instance_cptr_end" cptr0 32 instNames (instE L t0) (instD L S t0)
    (instBodyP t0) instPostP (inst_erase t0) List.mem_cons_self (by simp [instP1, hP.ie])
    (hP.rom.varFree (by decide))
    (by simp [instP1, instP0, look_kset]) hP.cp (by decide)
    (fun j p hp => ?_) (fun p hp => ?_) (DLe.refl _ _) (fun j y hy => ?_) (fun j hj => ?_)) ?_
  · simp only [instE, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; simp [instP1, instP0, instNames, hP.bl]
  · simp only [instE, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; simp [instP1, instP0, look_kset, addr_succ]
  · simp only [instBodyP, instPostP, assignsL, ACode.assigns, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> decide
  · have hi : t0 + 1 + j < (L.region .tr).words := by have := hP.tr; omega
    refine ⟨?T1, ?T2, ?h1, ?h2, ?ns, ?c, ?E, ?D⟩
    -- (2)
    case h1 =>
      rw [check_block_eq]
      simp only [instBodyP]
      rw [checkL_cons_ok (check_letE_ok (by simp [cursorQ, instP1, AExpr.ok])
          (by simp [cursorQ, instP1, hP.ib]) (hP.rom.varFree (by decide))),
        checkL_cons_ok (check_assign_ok (by simp [cursorQ, instP1, AExpr.ok, hP.su, hP.r])
          (by simp [cursorQ, instP1, hP.su]) (hP.rom.varFree (by decide))),
        checkL_cons_ok (cw_check _ _ _ _ _ _ _ rfl rfl (by simp [cursorQ, instP1, hP.bl])
          (by simp [cursorQ, instP1, AExpr.ok, hP.bl]) (by simp [cursorQ, AExpr.ok])
          (by simp [cursorQ, instE, AExpr.stat, look_kset, look_cons]) hi hP.rom (by decide)),
        checkL_nil_eq, bindE_ok_eq]
      simp only [exitBlock]
      rw [exitTo_cons (xs := ["inst_be"]) rfl]
      rfl
    case h2 =>
      rw [check_block_eq]
      simp only [instPostP]
      rw [checkL_cons_ok (check_assign_ok (by simp [cursorQ, instP1, AExpr.ok])
          (by simp [cursorQ, instP1]) (hP.rom.varFree (by decide))), checkL_nil_eq, bindE_ok_eq]
      simp only [exitBlock]
      rw [exitTo_mk]
      rfl
    case ns => rfl
    -- (3)
    case c =>
      simp [look_scopeK, look_kset, look_cons, cursorQ, instP1, AExpr.stat, Op2.eval,
        BitVec.ofNat_add_ofNat, Nat.mul_add, Nat.add_assoc]
    case E =>
      intro p hp
      simp only [instE, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp [look_scopeK, look_kset, cursorQ, instP1, instE, hP.bl, addr_succ, Nat.add_assoc]
    case D => slots [cursorQ, pC, instD]
  -- (4)
  · refine ⟨rfl, fun y v hy => ?_, DLe.refl _ _, FLe.of_bot rfl rfl⟩
    simp only [instLoopEnd, cursorQ, instP1, instP0, instE, look_scopeK, List.cons_append,
      List.nil_append, look_cons, look_keepK, look_kset, instNames] at hy ⊢
    grind

/-- The lower bound after the whole instance block. -/
def instFin (L : Layout) (S : SState) (n t0 : Nat) : SState :=
  { ns := S.ns, K := ("buf_len", BitVec.ofNat 256 (L.addr .tr (t0 + 1 + n))) :: keepK instNames S,
    D := DSet.write L S.D .tr t0 (n + 1), clean := false, flags := [] }

/-- **The instance block is accepted for every `n`** (as a lower-bound triple). -/
theorem inst_block (L : Layout) (S : SState) (n cptr0 t0 : Nat) (fs : Option (List String))
    (hP : InstPre L S n cptr0 t0) (hc : S.clean = false) (hf : S.flags = []) :
    Acc1 (pC L) fs S (instBlockP n cptr0 t0) (instFin L S n t0) := by
  -- Strategy: (1) the block's body as a sequence of triples: the first call (`cw_check`), the
  -- `let`, the
  -- loop (`inst_loop`), the guard; (2) the block's scope exit; (3) weaken to `instFin`, name by
  -- name.
  have ht0 : t0 < (L.region .tr).words := by have := hP.tr; omega
  refine Acc1.weaken (Acc1.block (T := instLoopEnd L S n cptr0 t0) ?_ (exitTo_cons (xs :=
      ["instance_cptr"]) rfl)) ?_
  · refine Acc.cons (T1 := instP0 L S t0) ?_ (Acc.cons (T1 := instP1 L S cptr0 t0) ?_
      (Acc.cons (inst_loop L S n cptr0 t0 fs hP) (Acc.cons ?_ (Acc.nil (SLe.refl _ _)))))
    · exact Acc1.of_check ⟨_,
        cw_check L fs S t0 _ _ _ hc hf hP.bl (by simp [AExpr.ok, hP.bl])
        rfl (by simp [AExpr.stat, hP.K]) ht0 hP.rom (by decide), rfl, OLe.refl _ _⟩
    · exact Acc1.of_check ⟨_, check_letE_ok rfl (by simp [instP0, hP.ic])
        (hP.rom.varFree (by decide)), rfl,
        ⟨rfl, KLe.refl _, DLe.refl _ _, FLe.of_bot rfl rfl⟩⟩
    · refine Acc1.of_check ⟨_, check_guard_unknown (by simp [instLoopEnd, AExpr.ok,
        hP.su])
        ?_, rfl, SLe.skipS _ _ _⟩
      simp [instLoopEnd, AExpr.stat, look_scopeK, cursorQ, instE, look_cons, look_keepK, instNames]
  · refine ⟨rfl, ?_, DLe.refl _ _, FLe.of_bot rfl rfl⟩
    intro y v hy
    simp only [instFin, look_cons, look_keepK] at hy
    simp only [instLoopEnd, look_scopeK, cursorQ, instE, List.cons_append, List.nil_append,
      look_cons, look_keepK]
    split at hy
    · rename_i h; subst h; simp at hy ⊢; exact ⟨hP.bl, hy⟩
    split at hy
    · rename_i hm
      simp only [instNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hm
      simp [Ne.symm h1, Ne.symm h3, Ne.symm h4, hy, h6, instNames, h1, h2, h3, h4, h5]
    · cases hy

/-- **Coverage of the instance block, for every `n`.**

    In words: for every number of instances `n`, calldata pointer `cptr0`, transcript start word
    `t0`, layout `L` and function scope `fs`, and for every static state `S` satisfying `InstPre`
    (the names `buf_len`, `success`, `r` in scope and the loop's own names not; `buf_len` statically
    the address of `tr[t0]`; `tr[t0 … t0+n]` inside the region; no overflow of the calldata pointer
    `cptr0 + 32 n`), the check accepts the block, no run leaves, and if a run ends normally, the
    static state there has the same scope, knows `buf_len` is the address of `tr[t0+n+1]`, still
    knows every value it knew of a name in scope that the block does not change, and has as
    meaningful slots `tr[t0 … t0+n]` plus every slot meaningful before whose bytes miss those words.

    Hypotheses: each field of `InstPre` is needed by one check (`let` needs a fresh name, `:=` and
    reads need names in scope, the `mstore` needs its address and its slot in the region, the loop
    condition needs `cptr0 + 32 n` without wrap-around).

    What it does not say: anything about the meaning; that the exit state is exactly this one (it
    knows at least this). -/
theorem instBlockP_accepts (L : Layout) (n cptr0 t0 : Nat) (fs : Option (List String)) (S : SState)
    (hP : InstPre L S n cptr0 t0) :
    ∃ R, (instBlockP n cptr0 t0).check (pC L) fs S = .ok R ∧ R.lv = none ∧
      ∀ S', R.nx = some S' →
        S'.ns = S.ns ∧
        look S'.K "buf_len" = some (BitVec.ofNat 256 (L.addr .tr (t0 + 1 + n))) ∧
        (∀ x v, x ∉ instNames → x ∈ S.ns → look S.K x = some v → look S'.K x = some v) ∧
        (∀ r i, (r = .tr ∧ t0 ≤ i ∧ i ≤ t0 + n) ∨
            ((L.addr r i + 32 ≤ L.addr .tr t0 ∨ L.addr .tr t0 + 32 * (n + 1) ≤ L.addr r i) ∧
              S.D.has L r i = true) →
          S'.D.has L r i = true) := by
  -- Strategy: (1) `inst_block` from the state without flag information (`botF S`), below `S`;
  -- (2) read each claim off the lower bound `instFin`.
  obtain ⟨R, h, hlv, hnx⟩ := inst_block L (botF S) n cptr0 t0 fs
    ⟨hP.bl, hP.su, hP.r, hP.ic, hP.ie, hP.ib, hP.K, hP.tr, hP.cp, hP.rom⟩ rfl rfl S (SLe.botF L S)
  refine ⟨R, h, hlv, fun S' hS' => ?_⟩
  rw [hS'] at hnx
  have hle : SLe L (instFin L (botF S) n t0) S' := hnx
  refine ⟨hle.ns, hle.K _ _ (by simp [instFin, botF, look_cons]), fun x v hx hxs hv => hle.K x v ?_,
    fun r i hri => hle.D r i ?_⟩
  · simp only [instFin, botF, look_cons, look_keepK]
    have : ¬ "buf_len" = x := fun h => hx (h ▸ by simp [instNames])
    simp [this, hx, hxs, hv]
  · slots [instFin, botF]

end Midfall.Examples
