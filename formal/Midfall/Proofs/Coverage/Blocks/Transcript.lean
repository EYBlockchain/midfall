import Midfall.Ir.Blocks.Transcript
import Midfall.Proofs.Coverage.Cursor
import Midfall.Proofs.Coverage.Helpers
import Midfall.Proofs.Coverage.Seq
import Midfall.Proofs.Lowering.Block

/-!
# Midfall.Proofs.Coverage.Blocks.Transcript: the transcript family is accepted

## Purpose
The acceptance triples (SPEC §5.8) of the transcript family's blocks (`Midfall.Ir.Blocks.
Transcript`): the advice loop, for every number of points and every layout, and the squeeze call
site. The advice loop is the family's G1 read loop at the walk `advice_walk` over `adv`
(`g1LoopP "advice_walk" .adv`), the squeeze a call site into a named challenge constant
(`sqCallPC (pn cn cA)`); the other G1 loops and the user-phase squeezes are not proved yet. Each
triple is proved in the smallest helper table, from a lower bound without flag
information, with a post that is a function of the pre-state (PLAN §3, decision 44); a composition
carries it to its own table (`Acc1.ext`) and to a clean start (`Acc.clean`). Next to each triple:
its flag-freedom (`noFlag`, for `Acc.clean`) and its site fact (for the lowering). Layer:
coverage (SPEC §3, §11).

## Main definitions
* `AdvPre`, `advE`, `advD`, `advEnd`: the advice loop's hypotheses, cursor entries, slots and
  post.
* `SqPre`, `sqPost`: the squeeze call site's hypotheses and post.

## Main statements
* `g1_check`: the check of a `common_uncompressed_g1` call site, exactly.
* `adv_loop`: **the advice loop is accepted, for every `n`** (triple); `advLoopP_accepts`, the
  same in words.
* `sq_check`, `sq_triple`: **the squeeze call site is accepted** (exactly; triple).
* `adv_noFlag`, `adv_sites`, `sq_noFlag`, `sq_sites`: flag-freedom and site facts.

## Proof strategy
The advice loop is a cursor loop with no post block: `Acc1.forCursor` proves its start, its
condition and its exit; what is left is one exact evaluation of the body at a symbolic iteration
`j` (`g1_check`, `check_copyCd_ok`, `check_assign_ok`), the advanced cursors, and the slot set
(`slots`, given that the two written runs are byte-disjoint, `AdvPre.dis`). The squeeze call site
is one exact evaluation of the check (`sq_check`), lifted by `Acc1.of_check`.

## Assumptions
`AdvPre`, `SqPre` (layout and start-state facts, nothing about the input).

## References
SPEC §5.6, §5.8, §6 (rows 10 and 11), §18.4; PLAN §3 decisions 44 and 46. Deployed contract lines
992–1004 (an advice loop) and 1210 (the `x4` squeeze). Moved from the former
`Midfall.Examples.ParamAdv` and the slice (SPEC §18.8).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-! ### The advice loop -/

/-- **The check of a `common_uncompressed_g1` call site**, exactly, from a state without flag
    information: the buffer argument must be statically the address of `tr[i]`, and `tr[i … i+3]`
    inside the region, the result name not the key's address variable; the result binds `x` to that
    address plus 128 and makes the four words meaningful. Used by `adv_loop`. -/
theorem g1_check (L : Layout) (fs : Option (List String)) (S : SState) (i : Nat) (a e : AExpr)
    (x : String) (hc : S.clean = false) (hf : S.flags = []) (hx : x ∈ S.ns)
    (hao : a.ok L S = true) (heo : e.ok L S = true)
    (ha : a.stat S.K = some (BitVec.ofNat 256 (L.addr .tr i)))
    (hi : i + 4 ≤ (L.region .tr).words) (hR : L.RomNamed .vk "vk") (hxk : x ≠ "vk") :
    (ACode.call false [x] "common_uncompressed_g1" [a, e] (g1I i)).check (g1C L) fs S =
      .ok
        ⟨some
          { ns := S.ns, K := kset S.K x (some (BitVec.ofNat 256 (L.addr .tr i) + 0x80)),
            D := S.D.write L .tr i 4, clean := false, flags := [] }, none⟩ := by
  -- Strategy: the table lookup and the instance's erasure (`g1I_erase`) by rewriting; then the
  -- instance's check by `simp`, split on whether the second argument is known.
  have hvf : ∀ y, y ≠ "vk" → L.varFree y = true := fun _ => hR.varFree
  have hro : L.isRom .tr = false := hR.isRom (by decide)
  simp only [ACode.check, g1C]
  rw [show List.lookup "common_uncompressed_g1" [g1Sig] = some g1Sig.2 from rfl]
  simp only [g1I_erase]
  simp [hao, heo, hx, PFn.sig, g1PF]
  generalize e.stat S.K = o
  cases o <;>
  simp [g1I, checkL, ACode.check, AExpr.ok, AExpr.stat, ha, fnStart, known, kset, look_cons, bindE,
    atE, exitBlock, exitTo, joinO, Except.map, Op2.eval, rangeI, hi, ksetMany, callClean, callFlags,
    retFlags, setFlag, isFlagE, skipClean, skipS, noFlagL, ACode.noFlag, paramFlags, hc, hf,
    ACode.guard, hvf, hxk, hro]

/-- Names the advice loop changes. -/
def advNames : List String := ["buf_len", "proof_cptr", "advice_walk", "end"]

/-- Hypotheses on the start state of the advice loop. -/
structure AdvPre (L : Layout) (S : SState) (n p0 t0 a0 : Nat) : Prop where
  /-- `buf_len` is assigned. -/
  bl : "buf_len" ∈ S.ns
  /-- `proof_cptr` is assigned. -/
  pc : "proof_cptr" ∈ S.ns
  /-- `advice_walk` is assigned. -/
  aw : "advice_walk" ∈ S.ns
  /-- `let end` needs a fresh name. -/
  en : "end" ∉ S.ns
  /-- The helper's `calldatacopy` destination must be statically `tr[t0 + 4 j]`. -/
  Kb : look S.K "buf_len" = some (BitVec.ofNat 256 (L.addr .tr t0))
  /-- The loop condition must be statically known. -/
  Kp : look S.K "proof_cptr" = some (BitVec.ofNat 256 p0)
  /-- The second `calldatacopy` destination must be statically `adv[a0 + 4 j]`. -/
  Ka : look S.K "advice_walk" = some (BitVec.ofNat 256 (L.addr .adv a0))
  /-- The transcript words written lie in `tr`. -/
  tr : t0 + 4 * n ≤ (L.region .tr).words
  /-- The advice words written lie in `adv`. -/
  adv : a0 + 4 * n ≤ (L.region .adv).words
  /-- The loop condition compares without wrap-around. -/
  cp : p0 + 128 * n < 2 ^ 256
  /-- The two written ranges are byte-disjoint (else an `adv` write could kill a `tr` slot the
      bound claims). -/
  dis : L.addr .tr t0 + 32 * (4 * n) ≤ L.addr .adv a0 ∨
    L.addr .adv a0 + 32 * (4 * n) ≤ L.addr .tr t0
  /-- The read-only region, if any, and its address variable are called `vk`: the loop writes
      neither. -/
  rom : L.RomNamed .vk "vk"

/-- The advice loop's cursor entries at the head of iteration `j`: `buf_len` is the address of
    `tr[t0 + 4j]`, `advice_walk` that of `adv[a0 + 4j]`. -/
def advE (L : Layout) (t0 a0 j : Nat) : List (String × U256) :=
  [("buf_len", BitVec.ofNat 256 (L.addr .tr (t0 + 4 * j))),
   ("advice_walk", BitVec.ofNat 256 (L.addr .adv (a0 + 4 * j)))]

/-- The advice loop's meaningful slots at the head of iteration `j`: the run `tr[t0 … t0+4j-1]`
    written, then the run `adv[a0 … a0+4j-1]`. -/
def advD (L : Layout) (S : SState) (t0 a0 j : Nat) : DSet :=
  (S.D.write L .tr t0 (4 * j)).write L .adv a0 (4 * j)

/-- The lower bound after the advice loop: the head bound of iteration `n` (`cursorQ`, no flags),
    restricted to the scope of `S`. -/
def advEnd (L : Layout) (S : SState) (n p0 t0 a0 : Nat) : SState :=
  { ns := S.ns,
    K := scopeK S.ns (cursorQ S "proof_cptr" "end" p0 128 n advNames (advE L t0 a0) (advD L S t0 a0)
      [] n).K, D := advD L S t0 a0 n, clean := false, flags := [] }

open YulSemantics.SyntaxEq in
/-- Every iteration of the advice loop erases to iteration 0. -/
theorem adv_erase (t0 a0 i : Nat) :
    stmtsBeq (emitL (g1BodyP "advice_walk" .adv t0 a0 i))
      (emitL (g1BodyP "advice_walk" .adv t0 a0 0)) = true := by
  rw [show emitL (g1BodyP "advice_walk" .adv t0 a0 i) =
      emitL (g1BodyP "advice_walk" .adv 0 0 0) from rfl,
    show emitL (g1BodyP "advice_walk" .adv t0 a0 0) =
      emitL (g1BodyP "advice_walk" .adv 0 0 0) from rfl]
  decide +kernel

/-- **The advice loop is accepted for every `n`** (a lower-bound triple): from every state above
    `S`, the check accepts the loop and ends above `advEnd`.

    Hypotheses: `AdvPre` (cursors in scope and known, `end` fresh, both runs inside their regions
    and byte-disjoint, no wrap of the proof cursor). No hypothesis on the flag information of
    `S`: the rule's lower bounds carry none.

    What it does not say: anything about the meaning (`Midfall.Proofs.Algebra.advLoopP_sem`).

    Used by `advLoopP_accepts` and the slice's composition (`Midfall.Examples.slP_triple`). -/
theorem adv_loop (L : Layout) (S : SState) (n p0 t0 a0 : Nat) (fs : Option (List String))
    (hP : AdvPre L S n p0 t0 a0) :
    Acc1 (g1C L) fs S (g1LoopP "advice_walk" .adv n t0 a0) (advEnd L S n p0 t0 a0) := by
  -- Strategy: (1) `Acc1.forCursor`; (2) one exact evaluation of the body; (3) the two advanced
  -- cursors by `addr`/`ofNat` arithmetic, the slot sets by `slots` (the two runs are disjoint by
  -- `AdvPre.dis`).
  -- (1)
  refine Acc1.forCursor "proof_cptr" "end" p0 128 advNames
    (advE L t0 a0) (advD L S t0 a0) (g1BodyP "advice_walk" .adv t0 a0)
    (fun i => adv_erase t0 a0 i) hP.pc hP.en (hP.rom.varFree (by decide)) hP.Kp hP.cp
    (by decide) (fun j p hp => ?_) (fun p hp => ?_) ?_ (fun j y hy => ?_) (fun j hj => ?_)
  · simp only [advE, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [advNames, hP.bl, hP.aw]
  · simp only [advE, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [hP.Kb, hP.Ka]
  · slots [advD, g1C]
  · simp only [g1BodyP, assignsL, ACode.assigns, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> decide
  · have hi : t0 + 4 * j + 4 ≤ (L.region .tr).words := by have := hP.tr; omega
    have ha : a0 + 4 * j + 4 ≤ (L.region .adv).words := by have := hP.adv; omega
    refine ⟨?T1, ?h, ?ns, ?c, ?E, ?D⟩
    -- (2)
    case h =>
      rw [check_block_eq]
      simp only [g1BodyP]
      rw [checkL_cons_ok (g1_check _ _ _ _ _ _ _ rfl rfl (by simp [cursorQ, hP.bl])
          (by simp [cursorQ, AExpr.ok, hP.bl]) (by simp [cursorQ, AExpr.ok, hP.pc])
          (by simp [cursorQ, advE, AExpr.stat, look_cons]) hi hP.rom (by decide)),
        checkL_cons_ok (check_copyCd_ok (by simp [cursorQ, AExpr.ok, hP.aw])
          (by simp [cursorQ, AExpr.ok, hP.pc]) (by simpa [g1C] using ha) (hP.rom.isRom (by decide))
          (by simp [cursorQ, advE, AExpr.stat, look_kset, look_cons, g1C])),
        checkL_cons_ok (check_assign_ok (by simp [cursorQ, AExpr.ok, hP.aw])
          (by simp [cursorQ, hP.aw]) (hP.rom.varFree (by decide))),
        checkL_cons_ok (check_assign_ok (by simp [cursorQ, AExpr.ok, hP.pc])
          (by simp [cursorQ, hP.pc]) (hP.rom.varFree (by decide))),
        checkL_nil_eq, bindE_ok_eq]
      simp only [exitBlock]
      rw [exitTo_mk]
      rfl
    case ns => rfl
    -- (3)
    case c =>
      simp [look_scopeK, look_kset, look_cons, hP.pc, cursorQ, AExpr.stat, Op2.eval,
        BitVec.ofNat_add_ofNat, Nat.mul_add, Nat.add_assoc]
    case E =>
      intro p hp
      simp only [advE, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simp [look_scopeK, look_kset, look_cons, hP.bl, hP.aw, cursorQ, advE, AExpr.stat,
          Op2.eval, BitVec.ofNat_add_ofNat, Layout.addr, Nat.mul_add, Nat.add_assoc]
    case D =>
      have hdis := hP.dis
      slots [advD, cursorQ, g1C]

/-- **Coverage of the advice loop, for every `n`**, in words.

    For every number of points `n`, calldata pointer `p0`, transcript start `t0`, advice start
    `a0`, layout and function scope, and every static state `S` satisfying `AdvPre` (the three
    cursors in scope and statically known: `buf_len` at `tr[t0]`, `proof_cptr = p0`,
    `advice_walk` at `adv[a0]`; `end` not in scope; both written ranges inside their regions and
    byte-disjoint; no overflow of `p0 + 128 n`), the check accepts the loop, no run leaves, and a
    normal exit knows the three cursors advanced by `n` points, keeps every value it knew of a
    name in scope that the loop does not change, and has `tr[t0 … t0+4n-1]` and
    `adv[a0 … a0+4n-1]` meaningful as well as every slot meaningful before whose bytes miss both.

    What it does not say: anything about the meaning. -/
theorem advLoopP_accepts (L : Layout) (n p0 t0 a0 : Nat) (fs : Option (List String))
    (S : SState) (hP : AdvPre L S n p0 t0 a0) :
    ∃ R, (g1LoopP "advice_walk" .adv n t0 a0).check (g1C L) fs S = .ok R ∧ R.lv = none ∧
      ∀ S', R.nx = some S' →
        S'.ns = S.ns ∧
        look S'.K "buf_len" = some (BitVec.ofNat 256 (L.addr .tr (t0 + 4 * n))) ∧
        look S'.K "proof_cptr" = some (BitVec.ofNat 256 (p0 + 128 * n)) ∧
        look S'.K "advice_walk" = some (BitVec.ofNat 256 (L.addr .adv (a0 + 4 * n))) ∧
        (∀ x v, x ∉ advNames → x ∈ S.ns → look S.K x = some v → look S'.K x = some v) ∧
        (∀ r i, (r = .adv ∧ a0 ≤ i ∧ i < a0 + 4 * n) ∨
            ((L.addr r i + 32 ≤ L.addr .adv a0 ∨ L.addr .adv a0 + 32 * (4 * n) ≤ L.addr r i) ∧
              ((r = .tr ∧ t0 ≤ i ∧ i < t0 + 4 * n) ∨
                ((L.addr r i + 32 ≤ L.addr .tr t0 ∨
                    L.addr .tr t0 + 32 * (4 * n) ≤ L.addr r i) ∧
                  S.D.has L r i = true))) →
          S'.D.has L r i = true) := by
  -- Strategy: `adv_loop` at `S` itself; each claim is read off the lower bound `advEnd`, the
  -- slot claim by `slots`, the value claims by unfolding the lookups and `grind`.
  obtain ⟨R, h, hlv, hnx⟩ := adv_loop L S n p0 t0 a0 fs hP S (SLe.refl _ _)
  refine ⟨R, h, hlv, fun S' hS' => ?_⟩
  rw [hS'] at hnx
  have hle : SLe L (advEnd L S n p0 t0 a0) S' := hnx
  refine ⟨hle.ns, hle.K _ _ ?_, hle.K _ _ ?_, hle.K _ _ ?_, fun x v hx hxs hv => hle.K x v ?_,
    fun r i hri => hle.D r i ?_⟩
  rotate_left 4
  · slots [advEnd, advD]
  all_goals
    have := hP.bl; have := hP.pc; have := hP.aw
    simp only [advEnd, look_scopeK, cursorQ, advE, List.cons_append, List.nil_append, look_cons,
      look_keepK, advNames, List.mem_cons, List.not_mem_nil, or_false] at *
    grind

/-- The advice loop makes no flag call (for `Acc.clean`). -/
theorem adv_noFlag (n t0 a0 : Nat) : (g1LoopP "advice_walk" .adv n t0 a0).noFlag = true := by
  simp [g1LoopP, g1BodyP, ACode.noFlag, noFlagL, g1I, rangeI]

/-- The advice loop has no call site (its counter is unchanged), for the lowering. -/
theorem adv_sites (n t0 a0 m : Nat) : (g1LoopP "advice_walk" .adv n t0 a0).sites m = some m := by
  simp only [g1LoopP, ACode.sites, sitesL]
  exact loopSites_id _ _ (fun i m => by simp [g1BodyP, sitesL, ACode.sites, g1I, rangeI])
    (fun _ _ => rfl) n 0 m

/-! ### The squeeze call site -/

/-- What the squeeze call site needs of its start state (every layout fact included). -/
structure SqPre (L : Layout) (tm w ic cA : Nat) (S : SState) : Prop where
  /-- `buf_len` is in scope. -/
  bl : "buf_len" ∈ S.ns
  /-- `buf_len` is statically the address of transcript word `w`. -/
  Kb : look S.K "buf_len" = some (BitVec.ofNat 256 (L.addr .tr w))
  /-- The transcript region starts at `TRANSCRIPT_MPTR`. -/
  base : (L.region .tr).base = tm
  /-- The absorbed words lie in the transcript region. -/
  wle : w ≤ (L.region .tr).words
  /-- The transcript region has a word 0 (the reseed). -/
  tr0 : 0 < (L.region .tr).words
  /-- The absorbed words are meaningful. -/
  D : ∀ j < w, S.D.has L .tr j = true
  /-- The challenge slot lies in its region. -/
  icl : ic < (L.region .ch).words
  /-- The constant is the slot's address. -/
  chAddr : cA = L.addr .ch ic
  /-- The read-only region, if any, and its address variable are called `vk`: the call site writes
      neither. -/
  rom : L.RomNamed .vk "vk"

/-- The lower bound after the squeeze call site, a function of the bound before: `buf_len` is
    `TRANSCRIPT_MPTR + 32`, `tr[0]` and `ch[ic]` become meaningful. -/
def sqPost (L : Layout) (tm ic : Nat) (S : SState) : SState :=
  { ns := S.ns, K := kset S.K "buf_len" (some (BitVec.ofNat 256 tm + 32#256)),
    D := (S.D.write L .tr 0 1).write L .ch ic 1, clean := false, flags := [] }

/-- **The check of the squeeze call site, exactly**, from a state without flag information. Used
    by `sq_triple`. -/
theorem sq_check (L : Layout) (cn : String) (tm w ic cA : Nat) (fs : Option (List String))
    (S : SState) (hc : S.clean = false) (hf : S.flags = []) (hP : SqPre L tm w ic cA S) :
    (sqCallPC (pn cn cA) tm w ic).toACode.check (sqC L tm) fs S =
      .ok ⟨some (sqPost L tm ic S), none⟩ := by
  -- Strategy: unfold the call and the instance; the address, length and slot side conditions
  -- are supplied as rewrite facts (`a0`, `a1`, `s0`, `s1`); `simp` evaluates the rest.
  obtain ⟨hb, hK, htm, hw, h0, hD, hic, hcA, hR⟩ := hP
  have hK' : look S.K "buf_len" = some (BitVec.ofNat 256 (tm + 32 * w)) := by
    rw [hK]; simp [Layout.addr, htm]
  have a0 : BitVec.ofNat 256 (L.addr .tr 0) = BitVec.ofNat 256 tm := by simp [Layout.addr, htm]
  have a1 : BitVec.ofNat 256 (tm + 32 * w) - BitVec.ofNat 256 tm = BitVec.ofNat 256 (32 * w) := by
    rw [show tm + 32 * w = 32 * w + tm by omega, ← BitVec.ofNat_add_ofNat, BitVec.add_sub_cancel]
  have s0 : slotOk L .tr 0 = true := by simp [slotOk, h0]
  have s1 : slotOk L .ch ic = true := by simp [slotOk, hic]
  have hvf : ∀ y, y ≠ "vk" → L.varFree y = true := fun _ => hR.varFree
  have ht : L.isRom .tr = false := hR.isRom (by decide)
  have hch : L.isRom .ch = false := hR.isRom (by decide)
  subst hcA
  simp only [sqCallPC, PCode.toACode, ACode.check, sqC, List.map, PExpr.toAExpr]
  rw [show List.lookup "squeeze_to" [sqSig tm] = some (sqSig tm).2 from rfl]
  simp only [sq_erase]
  simp [squeezeI, checkL, ACode.check, AExpr.ok, AExpr.stat, fnStart, known, kset, look_cons,
    bindE, atE, exitBlock, exitTo, joinO, Except.map, Op2.eval, ksetMany, callClean, callFlags,
    sqPost, retFlags, setFlag, isFlagE, noFlagL, ACode.noFlag, paramFlags, hc, hf, hK', a0, a1,
    s0, s1, hw, eq_true hD, hb, PFn.sig, squeezePF, hvf, ht, hch]

/-- **The squeeze call site is accepted** (a lower-bound triple, smallest table): from every
    state above `S`, the check accepts `buf_len := squeeze_to(buf_len, cn)` and ends above
    `sqPost`.

    Hypotheses: `SqPre` (the buffer pointer at transcript word `w`, the `w` words meaningful, the
    challenge slot in its region and named by the constant).

    What it does not say: anything about the meaning (`Midfall.Proofs.Algebra.sq_sem`).

    Used by the slice's composition (`Midfall.Examples.slP_triple`). -/
theorem sq_triple (L : Layout) (cn : String) (tm w ic cA : Nat) (fs : Option (List String))
    (S : SState) (hP : SqPre L tm w ic cA S) :
    Acc1 (sqC L tm) fs S (sqCallPC (pn cn cA) tm w ic).toACode (sqPost L tm ic S) :=
  Acc1.strengthen (Acc1.of_check
    ⟨_, sq_check L cn tm w ic cA fs (botF S) rfl rfl
      ⟨hP.bl, hP.Kb, hP.base, hP.wle, hP.tr0, hP.D, hP.icl, hP.chAddr,
        hP.rom⟩, rfl, SLe.refl _ _⟩)
    (SLe.botF _ _)

/-- The squeeze call site makes no flag call (for `Acc.clean`). -/
theorem sq_noFlag (cn : String) (tm w ic cA : Nat) :
    (sqCallPC (pn cn cA) tm w ic).toACode.noFlag = true := by
  simp [sqCallPC, PCode.toACode, ACode.noFlag, noFlagL, squeezeI]

/-- The squeeze call site has no precompile call site, for the lowering. -/
theorem sq_sites (cn : String) (tm w ic cA m : Nat) :
    (sqCallPC (pn cn cA) tm w ic).toACode.sites m = some m := by
  simp [sqCallPC, PCode.toACode, ACode.sites, sitesL, squeezeI]

end Midfall.Proofs.Coverage
