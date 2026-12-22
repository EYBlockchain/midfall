import Proto.Kernel.Loop
import Proto.Ir.Examples

/-!
# Proto.Kernel.Instances: blocks 1–3 re-derived from the kernels

## Purpose
Tests the kernel hypothesis of PLAN §5.6: blocks 1 (arithmetic) and 2 (check) become IR values
whose contract is an instance of `Straight.holds`, with no proof of their own; block 3 (the
evaluation loop) becomes a line followed by a `Loop` IR value, and its contract follows from
`Straight.triple` and `Loop.triple` plus static facts about the IR value.

## Main definitions
* `FExpr.toW`: block 1's expressions in the kernel syntax.
* `arithK`, `checkK`: blocks 1 and 2 as lines.
* `prefixK`, `bodyK`, `condK`, `headK`, `fpK`: block 3 as a line, a loop body for each `i`, the
  condition, the static head state of iteration `i`, and the footprint after `i` iterations.

## Main statements
* `checkK_code`: the check block's line emits exactly `checkCode` (same text as block 2).
* `checkK_holds`, `arithK_holds`: the contracts, by instantiation only.
* `readEvalsK_facts`: the loop's static facts, for every `n` within the bounds.
* `readEvalsK_triple`: block 3's code (kernel form) meets the kernel meaning.

## Proof strategy
Blocks 1 and 2: `Straight.holds` applied; nothing else. Block 3: the static facts are list and
`BitVec` arithmetic (`simp`, `omega`, `cond_lt`); the contract is `Triple.append` of the line's
and the loop's kernel theorems.

## Assumptions
None.

## References
PLAN §5.6; SPEC §5.6, §5.7; the hand-written proofs in `Proto.Blocks.Arith`, `.Check`,
`.ReadEvals` that these replace.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge

/-! ### Block 2: the check block is a line -/

/-- Block 2 as a line: `let w := calldataload(off)`, guard `w < r`, store `w` at `dst`. -/
def checkK (L : Layout) (off : Nat) (dst : RegionName × Nat) : List SStmt :=
  [.letE "w" (.cd (.lit off)), .guard (.lt (.var "w") (.var "r")),
   .mstore (.lit (L.addr dst.1 dst.2)) dst.1 dst.2 (.var "w")]

/-- The line emits exactly the hand-written block 2. -/
theorem checkK_code (L : Layout) (off : Nat) (dst : RegionName × Nat) :
    [.block (Straight.emit L (checkK L off dst))] = checkCode L off dst := rfl

/-- **Block 2 contract, by instantiation.** -/
theorem checkK_holds (L : Layout) (off : Nat) (dst : RegionName × Nat) :
    Holds L (checkCode L off dst) (Straight.spec [] (checkK L off dst)) :=
  Straight.holds L [] (checkK L off dst)

/-- The `needs` of block 2's computed specification hold on the example layout (so the
    contract is not vacuous there). -/
theorem checkK_needs : (Straight.spec [] (checkK exLayout 4 ("out", 1))).sig.needs exLayout = true := by
  decide

/-! ### Block 1: the arithmetic block is a line -/

/-- Block 1's expressions in the kernel syntax. -/
def FExpr.toW : FExpr → WExpr
  | .slot (.mem r i) => .load r i
  | .slot (.var x) => .var x
  | .const c => .lit c
  | .add a b => .addmod a.toW b.toW
  | .mul a b => .mulmod a.toW b.toW

/-- The translation emits the same Yul. -/
theorem FExpr.toW_toYul (L : Layout) : ∀ e : FExpr, e.toW.toYul L = e.toYul L
  | .slot (.mem _ _) | .slot (.var _) | .const _ => rfl
  | .add a b => by simp [FExpr.toW, WExpr.toYul, FExpr.toYul, FExpr.toW_toYul L a, FExpr.toW_toYul L b]
  | .mul a b => by simp [FExpr.toW, WExpr.toYul, FExpr.toYul, FExpr.toW_toYul L a, FExpr.toW_toYul L b]

/-- Block 1 as a line: one `mstore` at `dst`'s address. -/
def arithK (L : Layout) (dst : RegionName × Nat) (e : FExpr) : List SStmt :=
  [.mstore (.lit (L.addr dst.1 dst.2)) dst.1 dst.2 e.toW]

/-- The line emits block 1 inside braces. -/
theorem arithK_code (L : Layout) (dst : RegionName × Nat) (e : FExpr) :
    ([.block (Straight.emit L (arithK L dst e))] : Block Op) = [.block (arithCode L dst e)] := by
  simp [Straight.emit, arithK, SStmt.emit, arithCode, WExpr.toYul, FExpr.toW_toYul]

/-- **Block 1 contract, by instantiation** (code: block 1 inside braces). -/
theorem arithK_holds (L : Layout) (dst : RegionName × Nat) (e : FExpr) :
    Holds L [.block (arithCode L dst e)] (Straight.spec [] (arithK L dst e)) :=
  arithK_code L dst e ▸ Straight.holds L [] (arithK L dst e)

/-! ### Block 3: a line, then a loop -/

/-- The line before the loop: `let eval_buf := <addr reg[0]>`, `let end := add(proof_cptr, 32n)`.
    (The template declares `end` in the loop's `init`; the kernel loop has an empty `init`.) -/
def prefixK (L : Layout) (reg : RegionName) (n : Nat) : List SStmt :=
  [.letE "eval_buf" (.lit (L.addr reg 0)), .letE "end" (.add (.var "proof_cptr") (.lit (32 * n)))]

/-- The body at iteration `i`: the same text for every `i`; the IR names the slot `reg[i]`. -/
def bodyK (reg : RegionName) (i : Nat) : List SStmt :=
  [.letE "eval" (.cd (.var "proof_cptr")), .guard (.lt (.var "eval") (.var "r")),
   .mstore (.var "eval_buf") reg i (.var "eval"),
   .assign "eval_buf" (.add (.var "eval_buf") (.lit 32)),
   .assign "proof_cptr" (.add (.var "proof_cptr") (.lit 32))]

/-- The loop condition `lt(proof_cptr, end)`. -/
def condK : WExpr := .lt (.var "proof_cptr") (.var "end")

/-- Names bound inside the outer block, during the loop. -/
def loopNs : List String := ["end", "eval_buf", "r", "proof_cptr"]

/-- Static head state of iteration `i`: `end`, `eval_buf = addr(reg, i)`, `proof_cptr = cptr + 32i`
    known; `reg[0 .. i-1]` meaningful. -/
def headK (L : Layout) (reg : RegionName) (n cptr i : Nat) : SState :=
  ⟨loopNs, [("end", BitVec.ofNat 256 cptr + BitVec.ofNat 256 (32 * n)),
    ("eval_buf", BitVec.ofNat 256 (L.addr reg i)), ("proof_cptr", BitVec.ofNat 256 (cptr + 32 * i))],
   (List.range i).map (Slot.mem reg)⟩

/-- Footprint after `i` iterations. -/
def fpK (L : Layout) (reg : RegionName) (i : Nat) : Ivs :=
  (List.range i).map fun j => (L.addr reg j, 32)

/-- A lookup in a three-entry list. -/
theorem look3 {a b c : String} {va vb vc v : U256} {x : String}
    (h : look [(a, va), (b, vb), (c, vc)] x = some v) :
    (x = a ∧ v = va) ∨ (x = b ∧ v = vb) ∨ (x = c ∧ v = vc) := by
  simp only [look_cons] at h
  by_cases ha : a = x
  · simp only [ha, ite_true, Option.some.injEq] at h; exact Or.inl ⟨ha.symm, h.symm⟩
  · by_cases hb : b = x
    · simp only [ha, hb, ite_true, ite_false, Option.some.injEq] at h; exact Or.inr (Or.inl ⟨hb.symm, h.symm⟩)
    · by_cases hc : c = x
      · simp only [ha, hb, hc, ite_true, ite_false, Option.some.injEq] at h
        exact Or.inr (Or.inr ⟨hc.symm, h.symm⟩)
      · simp [ha, hb, hc, look] at h

/-- **The loop's static facts**, for every `n` within the region and without cursor wrap. Each
    field is list or word arithmetic about the IR value; none is about a run. -/
theorem readEvalsK_facts (L : Layout) (reg : RegionName) (n cptr : Nat)
    (hn : n ≤ (L.region reg).words) (hb : cptr + 32 * n < 2 ^ 256) :
    Loop.Facts L condK (bodyK reg) n (headK L reg n cptr) (fpK L reg) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- The body is well formed at every head: scoping by `decide` on names; the `mstore` address
    -- is `eval_buf`'s known value, which is the slot's address by definition of `headK`.
    intro i hi
    simp [Straight.wf, bodyK, SStmt.check, SStmt.next, headK, loopNs, WExpr.ok, WExpr.stat,
      look_kset, look_cons, Slot.valid]
    omega
  · -- Known values at `i + 1`: `eval_buf` and `proof_cptr` advanced by 32.
    intro i hi x v hx
    rcases look3 hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [headK, loopNs, Straight.fin, bodyK, SStmt.next, look_kset, look_cons, WExpr.stat]
    · simp [headK, loopNs, Straight.fin, bodyK, SStmt.next, look_kset, look_cons, WExpr.stat,
        ofNat_add32, Layout.addr]
      congr 1 <;> omega
    · simp [headK, loopNs, Straight.fin, bodyK, SStmt.next, look_kset, look_cons, WExpr.stat,
        ofNat_add32]
      congr 1 <;> omega
  · -- Meaningful slots: `reg[j]` for `j < i` is disjoint from `reg[i]`; `reg[i]` was written.
    intro i hi y hy
    simp only [headK, List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    simp only [Straight.fin, bodyK, SStmt.next, headK, List.mem_append, List.mem_filter,
      List.mem_map, List.mem_range, List.mem_singleton]
    by_cases hji : j = i
    · subst hji; right; rfl
    · left
      refine ⟨⟨j, by omega, rfl⟩, ?_⟩
      simp [Slot.disjointB, Slot.bytes, ivDisjoint, Layout.addr]
      omega
  · intro i _
    simp [fpK, List.range_succ, Straight.fp, bodyK]
  · -- The condition is `i < n`, by `cond_lt`.
    intro i hi
    refine ⟨by simp [condK, headK, loopNs, WExpr.ok], ?_⟩
    simp only [condK, headK, WExpr.stat, look_cons]
    simp [cond_lt hb hi]

/-- The static state after the line before the loop. -/
def prefixStart (cptr : Nat) : SState := ⟨Γ, [("proof_cptr", BitVec.ofNat 256 cptr)], []⟩

/-- **Block 3, kernel form.** From variables with the long-lived names, `proof_cptr = cptr`, the
    code `prefix; for {} lt(proof_cptr, end) {} { body }` ends as the line's meaning followed by
    the loop's meaning. -/
theorem readEvalsK_triple (L : Layout) (reg : RegionName) (n cptr : Nat)
    (hn : n ≤ (L.region reg).words) (hb : cptr + 32 * n < 2 ^ 256)
    (O : Oracles) (funs : FunEnv (YD O)) (st0 : EvmState) (V : List (String × U256))
    (σ : Store) (hns : V.map Prod.fst = Γ) (hpc : look V "proof_cptr" = some (BitVec.ofNat 256 cptr))
    (hI : KInv L st0 [] σ [] st0) :
    Triple O funs V st0
      (Straight.emit L (prefixK L reg n) ++ [.forLoop [] (condK.toYul L) [] (Straight.emit L (bodyK reg 0))])
      (fun Vy st' o => match Straight.sem st0.env.calldata (prefixK L reg n) V σ with
        | .next V1 σ1 => LPost L st0 (bodyK reg) n (headK L reg n cptr) (fpK L reg) V1 σ1 Vy st' o
        | .reject => False) := by
  -- Strategy: `Triple.append` of the line (`Straight.triple`) and the loop (`Loop.triple`).
  -- The line never rejects; its end state is the loop's head state 0, which is computed.
  have hK0 : KOk (prefixStart cptr).K V := by
    intro x v h
    simp only [prefixStart, look] at h
    by_cases hx : "proof_cptr" = x
    · subst hx; simp at h; rw [hpc, h]
    · simp [hx] at h
  have hwf : Straight.wf L (prefixStart cptr) (prefixK L reg n) = true := by
    simp [Straight.wf, prefixK, SStmt.check, SStmt.next, prefixStart, Γ, WExpr.ok]
  have T := Straight.triple L O funs st0 (prefixK L reg n) (prefixStart cptr) [] V σ st0 hwf hns hK0 hI
  refine Triple.append T ?_ ?_
  · intro V1 st1 hq
    simp only [KPost] at hq
    cases hs : Straight.sem st0.env.calldata (prefixK L reg n) V σ with
    | reject => simp [prefixK, Straight.sem] at hs
    | next V1' σ1 =>
        rw [hs] at hq
        obtain ⟨-, rfl, hI1⟩ := hq
        have hnames := Straight.sem_names L _ _ (prefixStart cptr) _ σ _ _ hns hs
        have hk1 := Straight.sem_KOk L _ _ (prefixStart cptr) V σ _ _ hwf hns hK0 hs
        refine (Loop.triple L O funs st0 condK (bodyK reg) n (headK L reg n cptr) (fpK L reg)
          (readEvalsK_facts L reg n cptr hn hb) V1 σ1 st1 ?_ ?_ ?_).conseq ?_
        · rw [hnames]; rfl
        · intro x v h
          rcases look3 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hk1 _ _ (by simp [prefixStart, prefixK, Straight.fin, SStmt.next, look_kset,
              look_cons, WExpr.stat])
          · exact hk1 _ _ (by simp [prefixStart, prefixK, Straight.fin, SStmt.next, look_kset,
              look_cons, WExpr.stat])
          · exact hk1 _ _ (by simp [prefixStart, prefixK, Straight.fin, SStmt.next, look_kset,
              look_cons, WExpr.stat])
        · exact ⟨fun r i h => by simp [headK] at h, fun a _ => hI1.2.1 a (by simpa [Straight.fp, prefixK] using ‹_›),
            hI1.2.2⟩
        · intro Vy st' o h; simp only; exact h
  · intro V1 st1 o ho hq
    simp only [KPost] at hq
    cases hs : Straight.sem st0.env.calldata (prefixK L reg n) V σ with
    | reject => simp [prefixK, Straight.sem] at hs
    | next V1' σ1 => rw [hs] at hq; exact absurd hq.1 ho

end Proto
