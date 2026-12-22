import Proto.Blocks.Check

/-!
# Proto.Blocks.ReadEvals: the evaluation loop (block 3)

## Purpose
Block family 3: the counted loop of SPEC §5.6 that reads `n` evaluations from calldata at the
proof cursor, checks each is below `r`, and spills them to a memory region. Tests the loop rule
with a symbolic bound `n`, both halves of `Triple`, a moving cursor, and exact rejection.
Layer: block library.

## Main definitions
* `readEvalsCode`: the emitter (the template loop without the `common_word` absorb).
* `readLoop`: the meaning as a recursive function, one step per evaluation.
* `readEvalsSpec`: the specification, with the static cursor as `pre`/`post` values.
* `RInv`: the loop invariant.

## Main statements
* `readLoop_frame`, `readLoop_pc`: the meaning changes only the region words and the cursor, and
  the cursor ends at `cptr + 32 n`.
* `readEvals_holds`: the block meets its contract for every layout, region, `n` and `cptr`.

## Proof strategy
`Triple.block_cons` enters the outer block; `wp_run` executes `let eval_buf`; `Triple.for_cons`
(the loop rule with its existence twin, variant `n - i`) takes the invariant `RInv`. The
iteration is executed by `wp_run` from a state where the invariant fixes the environment as a
concrete list; four leaves: exit (`i = n`), the variant obligation (`i < n`), the step (invariant
at `i + 1`) and rejection.

Loop invariant in words, at iteration `i ≤ n`: there is a store `σi` such that (a) the meaning
from the start equals the meaning of the remaining `n - i` steps from `σi`; (b) the Yul
environment is `end = cptr + 32n`, `eval_buf = addr(reg, i)`, `r`, `proof_cptr = cptr + 32i`;
(c) memory words `0 .. i-1` of `reg` hold `σi`'s values; (d) `σi` agrees with `σ` except on
those words and the cursor; (e) memory outside the first `32 i` bytes of `reg` is unchanged;
(f) not halted, same call environment.

## Assumptions
None. Needs: `n ≤ words(reg)` and `cptr + 32 n < 2^256` (so the cursor does not wrap; a wrapping
cursor would make the loop exit early, see the report).

## References
SPEC §5.5 (cursors), §5.6 (worked example). Template:
`proofs/solidity-verifier/templates/partials/verifier/TranscriptProofParser.yul` lines 310–331
at the pin; `Proto.Gen.Cst` prints the emitted code with the template's layout and comments.
Emitted text (region at `0x200`, `n = 82`):
```
{
    let eval_buf := 0x0200
    for { let end := add(proof_cptr, 0x0a40) }
        lt(proof_cptr, end)
        {} {
        let eval := calldataload(proof_cptr)
        if iszero(lt(eval, r)) { revert(0, 0) }
        mstore(eval_buf, eval)
        eval_buf := add(eval_buf, 0x20)
        proof_cptr := add(proof_cptr, 0x20)
    }
}
```
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge Proto.WpTac Proto.LoopRule

/-- **Emitter of block 3.** Example in the module header. -/
def readEvalsCode (L : Layout) (reg : RegionName) (n : Nat) : Block Op :=
  [.block [
    .letDecl ["eval_buf"] (some (.lit (.number (L.addr reg 0)))),
    .forLoop [.letDecl ["end"] (some (.builtin .add [.var "proof_cptr", .lit (.number (32 * n))]))]
      (.builtin .lt [.var "proof_cptr", .var "end"])
      []
      [ .letDecl ["eval"] (some (.builtin .calldataload [.var "proof_cptr"])),
        .cond (.builtin .iszero [.builtin .lt [.var "eval", .var "r"]])
          [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])],
        .exprStmt (.builtin .mstore [.var "eval_buf", .var "eval"]),
        .assign ["eval_buf"] (.builtin .add [.var "eval_buf", .lit (.number 32)]),
        .assign ["proof_cptr"] (.builtin .add [.var "proof_cptr", .lit (.number 32)]) ]]]

/-- **Meaning of the loop**, `k` steps left, at word index `i` and calldata offset `c`: each step
    reads `w = calldata[c .. c+32]`; if `w < rr` it sets `reg[i] := w`, the cursor to `c + 32`,
    and continues; otherwise it rejects. -/
def readLoop (cd : List UInt8) (reg : RegionName) (rr : U256) : Nat → Nat → Nat → Store → Result
  | 0, _, _, σ => .next σ
  | k + 1, i, c, σ =>
      if (wordFrom cd c).ult rr then
        readLoop cd reg rr k (i + 1) (c + 32)
          ((σ.set (.mem reg i) (wordFrom cd c)).set (.var "proof_cptr") (BitVec.ofNat 256 (c + 32)))
      else .reject

/-- The loop meaning changes no slot other than `reg[i .. i+k-1]` and the cursor.
    *Proof:* induction on `k`, generalising `i`, `c`, `σ`. *Used in:* `readEvalsSpec.frame`. -/
theorem readLoop_frame (cd : List UInt8) (reg : RegionName) (rr : U256) :
    ∀ k i c σ σ', readLoop cd reg rr k i c σ = .next σ' →
      ∀ x, (∀ j, i ≤ j → j < i + k → x ≠ .mem reg j) → x ≠ .var "proof_cptr" → σ' x = σ x := by
  intro k
  induction k with
  | zero => intro i c σ σ' h x _ _; simp only [readLoop] at h; cases h; rfl
  | succ k ih =>
      intro i c σ σ' h x hx hpc
      simp only [readLoop] at h
      split at h
      · rw [ih _ _ _ _ h x (fun j h1 h2 => hx j (by omega) (by omega)) hpc]
        simp only [Store.set, if_neg hpc, if_neg (hx i (by omega) (by omega))]
      · cases h

/-- After `k ≥ 1` accepted steps the cursor is `c + 32 k`. *Proof:* induction on `k`.
    *Used in:* `readEvalsSpec.post_ok`. -/
theorem readLoop_pc (cd : List UInt8) (reg : RegionName) (rr : U256) :
    ∀ k i c σ σ', readLoop cd reg rr k i c σ = .next σ' →
      σ' (.var "proof_cptr") = if k = 0 then σ (.var "proof_cptr") else BitVec.ofNat 256 (c + 32 * k) := by
  intro k
  induction k with
  | zero => intro i c σ σ' h; simp only [readLoop] at h; cases h; rfl
  | succ k ih =>
      intro i c σ σ' h
      simp only [readLoop] at h
      split at h
      · rw [ih _ _ _ _ h]
        by_cases hk : k = 0
        · subst hk; simp [Store.set]
        · simp only [hk, if_false, Nat.add_one_ne_zero]
          congr 1; omega
      · cases h

/-- **Specification of block 3.**

    | slots read | slots written | scratch |
    | --- | --- | --- |
    | `r`, `proof_cptr` | `reg[0 .. n-1]`, `proof_cptr` | none |

    Meaning: with `wⱼ = calldata[cptr + 32j ..]`, if `wⱼ < σ(r)` for all `j < n` then
    `next σ[reg[j] := wⱼ, proof_cptr := cptr + 32n]`, else `reject`.
    Static cursor: `pre` requires `proof_cptr = cptr`, `post` guarantees `cptr + 32n`. These two
    lists are not in SPEC §5.3; without them `cptr` would have to be read from the store, and the
    loop bound would not be a static fact (see the report).
    Footprint: the `n` words of `reg`, because the loop writes `mstore(eval_buf, ·)` at
    `addr(reg, 0), addr(reg, 1), …` and nothing else. -/
def readEvalsSpec (reg : RegionName) (n cptr : Nat) : BlockSpec where
  sig :=
    { reads := [.var "r", .var "proof_cptr"]
      writes := (List.range n).map (Slot.mem reg) ++ [.var "proof_cptr"]
      scratch := fun _ => []
      needs := fun L => decide (n ≤ (L.region reg).words) && decide (cptr + 32 * n < 2 ^ 256)
      pre := [(.var "proof_cptr", BitVec.ofNat 256 cptr)]
      post := [(.var "proof_cptr", BitVec.ofNat 256 (cptr + 32 * n))] }
  sem := fun env σ => readLoop env.calldata reg (σ (.var "r")) n 0 cptr σ
  frame := by
    intro env σ σ' h x hx
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton, not_or,
      not_exists, not_and] at hx
    exact readLoop_frame _ _ _ _ _ _ _ _ h x (fun j _ h2 he => hx.1 j (by omega) he.symm) hx.2
  post_ok := by
    intro env σ σ' hpre h p hp
    simp only [List.mem_singleton] at hp
    subst hp
    have hσ := hpre _ (List.mem_singleton_self _)
    rw [readLoop_pc _ _ _ _ _ _ _ _ h]
    by_cases hn : n = 0
    · subst hn; simpa using hσ
    · simp [hn]

/-- **The loop invariant** at iteration `i` (in words in the module header, items (a)–(f)). The
    environment is given as a concrete list so that `wp_run` can look variables up. -/
def RInv (L : Layout) (reg : RegionName) (n cptr : Nat) (σ : Store) (st : EvmState) (i : Nat)
    (V : List (String × U256)) (st' : EvmState) : Prop :=
  ∃ σi : Store, i ≤ n ∧
    readLoop st.env.calldata reg (σ (.var "r")) n 0 cptr σ =
      readLoop st.env.calldata reg (σ (.var "r")) (n - i) i (cptr + 32 * i) σi ∧
    V = [("end", BitVec.ofNat 256 cptr + BitVec.ofNat 256 (32 * n)),
         ("eval_buf", BitVec.ofNat 256 (L.addr reg i)), ("r", σ (.var "r")),
         ("proof_cptr", BitVec.ofNat 256 (cptr + 32 * i))] ∧
    σi (.var "r") = σ (.var "r") ∧ σi (.var "proof_cptr") = BitVec.ofNat 256 (cptr + 32 * i) ∧
    (∀ j < i, loadWord st'.memory (L.addr reg j) = σi (.mem reg j)) ∧
    (∀ x, (∀ j < i, x ≠ .mem reg j) → x ≠ .var "proof_cptr" → σi x = σ x) ∧
    Unchanged [(L.addr reg 0, 32 * i)] st.memory st'.memory ∧
    st'.halted = none ∧ st'.env = st.env

/-- The loop guard `lt(proof_cptr, end)` at iteration `i` is `i < n`, given no wrap-around.
    *Hypothesis* `hb`: without it the guard can be false at `i = 0` (the cursor wraps). -/
theorem cond_lt {cptr n i : Nat} (hb : cptr + 32 * n < 2 ^ 256) (hi : i ≤ n) :
    (BitVec.ofNat 256 (cptr + 32 * i)).ult (BitVec.ofNat 256 cptr + BitVec.ofNat 256 (32 * n)) =
      decide (i < n) := by
  rw [← BitVec.ofNat_add]
  simp only [BitVec.ult, toNat_ofNat_lt (show cptr + 32 * i < 2 ^ 256 by omega), toNat_ofNat_lt hb]
  simp only [decide_eq_decide]; omega

/-- "Unchanged outside one interval of `n` words" implies "unchanged outside any footprint that
    contains each of those words". *Used in:* the exit leaf of `readEvals_holds`. -/
theorem unchanged_cover {base n : Nat} {m m' : Nat → UInt8}
    (h : Unchanged [(base, 32 * n)] m m') (fp : Ivs)
    (hfp : ∀ j < n, (base + 32 * j, 32) ∈ fp) : Unchanged fp m m' := by
  intro a ha
  refine h a ?_
  rintro ⟨iv, hiv, h1, h2⟩
  simp only [List.mem_singleton] at hiv
  subst hiv
  simp only at h1 h2
  refine ha ⟨(base + 32 * ((a - base) / 32), 32), hfp _ (by omega), ?_, ?_⟩ <;> simp only <;> omega

/-- Adding 32 to a word literal. -/
theorem ofNat_add32 (a : Nat) :
    BitVec.ofNat 256 a + BitVec.ofNat 256 32 = BitVec.ofNat 256 (a + 32) :=
  (BitVec.ofNat_add a 32).symm

set_option wpLets false in
/-- **Block 3 contract.** The code `readEvalsCode` emits meets `readEvalsSpec`, for a symbolic
    number `n` of evaluations.
    * Hypotheses: those of `Holds`, including the `pre` value `proof_cptr = cptr`.
    * Does not say: anything when `needs` fails (`n` beyond the region, or the cursor wrapping).
    * Used in: `Blk.holds`. Execution test: `Proto.Blocks.ExecTest`. -/
theorem readEvals_holds (L : Layout) (reg : RegionName) (n cptr : Nat) :
    Holds L (readEvalsCode L reg n) (readEvalsSpec reg n cptr) := by
  -- Strategy:
  -- (1) unpack needs, `pre`, `Rep`; the environment becomes `[r, proof_cptr = cptr]`;
  -- (2) enter the outer block (`Triple.block_cons`) and run `let eval_buf` (`wp_run`);
  -- (3) the loop rule `Triple.for_cons` with invariant `RInv`, measure `n - i`:
  --   (3a) `init` runs normally and establishes `RInv 0`;
  --   (3b) one iteration from `RInv i`: four leaves after `wp_run` —
  --        exit (guard false, so `i = n`; then `readLoop 0` is `next σi` and the post-condition
  --        follows from the invariant), the variant obligation `i < n`, the step (check passes:
  --        `RInv (i+1)`), and rejection (check fails: the meaning rejects too).
  -- Key lemmas: `cond_lt` (guard is `i < n`), `loadWord_storeWord_same/disjoint`,
  -- `storeWord_outside`, `unchanged_cover`.
  -- Step 1.
  intro hneeds O funs D σ V st _ hpre hR
  simp only [readEvalsSpec, Bool.and_eq_true, decide_eq_true_eq] at hneeds
  obtain ⟨hnw, hb⟩ := hneeds
  have hpc : σ (.var "proof_cptr") = BitVec.ofNat 256 cptr := hpre _ (List.mem_singleton_self _)
  obtain ⟨hmem, hV, hlive⟩ := hR
  subst hV
  have hV : (envOf σ : VEnv (YD O)) = [("r", σ (.var "r")), ("proof_cptr", BitVec.ofNat 256 cptr)] := by
    simp [envOf, Γ, hpc]
  rw [hV]
  -- Step 2.
  refine (Triple.block_cons (Q := fun V' st' o => Hold (BlockPost L (readEvalsSpec reg n cptr) σ st V' st' o)) ?_).conseq (fun _ _ _ h => h.elim)
  refine Triple.cons_wp 20 ?_
  wp_run
  -- Step 3.
  refine ⟨Triple.for_cons 20 n (fun i V' st' => Hold (RInv L reg n cptr σ st i V' st')) ?_ ?_⟩
  · -- Step 3a.
    wp_run
    · rfl
    · refine ⟨σ, Nat.zero_le _, rfl, rfl, rfl, hpc, fun j hj => absurd hj (Nat.not_lt_zero _),
        fun _ _ _ => rfl, fun _ _ => rfl, hlive, rfl⟩
  · -- Step 3b. Destructuring the invariant first makes the environment concrete for `wp_run`.
    rintro i Vi sti ⟨σi, hi, hrl, rfl, hr, hpci, hmi, hfr, hun, hh, he⟩
    wp_run
    · -- exit: the guard is false, so i = n and the meaning is `next σi`
      rename_i hc
      simp only [zeroW] at hc
      have hin : i = n := by
        have := b2w_eq_zero hc
        rw [cond_lt hb hi] at this
        simp only [decide_eq_false_iff_not] at this
        omega
      subst hin
      rw [Nat.sub_self] at hrl
      simp only [readLoop] at hrl
      refine ⟨Triple.nil (Triple.nil ⟨?_⟩)⟩
      simp only [BlockPost, readEvalsSpec, hrl]
      refine ⟨trivial, hh, he, ?_, ?_, ?_⟩
      · simp [restore, envOf, Γ, hr, hpci]
      · intro r j hj
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
          reduceCtorEq, or_false] at hj
        obtain ⟨j, hj, he'⟩ := hj
        cases he'
        exact hmi j hj
      · refine unchanged_cover hun _ (fun j hj => ?_)
        simp only [Sig.footprint, List.append_nil, List.mem_filterMap, List.mem_append,
          List.mem_map, List.mem_range, List.mem_singleton]
        exact ⟨.mem reg j, Or.inl ⟨j, hj, rfl⟩, by simp [Slot.bytes, Layout.addr]⟩
    · -- the guard is true: i < n
      rename_i hc _
      simp only [zeroW] at hc
      have := b2w_ne_zero hc
      rw [cond_lt hb hi] at this
      show i < n
      exact of_decide_eq_true this
    · -- the guard is true and the word is in range: the invariant holds at i + 1
      rename_i hc hk
      simp only [zeroW] at hc hk
      have hin : i < n := by
        have := b2w_ne_zero hc
        rw [cond_lt hb hi] at this
        exact of_decide_eq_true this
      have haddr := L.addr_lt (show i < (L.region reg).words by omega)
      have hcp : cptr + 32 * i < 2 ^ 256 := by omega
      simp only [toNat_ofNat_lt hcp, he] at hk
      have hw : (wordFrom st.env.calldata (cptr + 32 * i)).ult (σ (.var "r")) = true := by
        have := b2w_eq_zero hk
        simp only [decide_eq_false_iff_not] at this
        exact b2w_ne_zero this
      refine ⟨⟨(σi.set (.mem reg i) (wordFrom st.env.calldata (cptr + 32 * i))).set
          (.var "proof_cptr") (BitVec.ofNat 256 (cptr + 32 * (i + 1))), by omega, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_⟩⟩
      · -- the meaning advances by one word
        rw [hrl, show n - i = (n - (i + 1)) + 1 by omega]
        simp only [readLoop, hw, ite_true]
        rw [show cptr + 32 * i + 32 = cptr + 32 * (i + 1) by omega]
      · -- the environment
        simp only [restore, List.length_cons, List.length_nil, litValue_num,
          List.zip_nil_right, List.cons_append, List.nil_append]
        simp only [ofNat_add32, Layout.addr,
          show cptr + 32 * i + 32 = cptr + 32 * (i + 1) by omega,
          show (L.region reg).base + 32 * i + 32 = (L.region reg).base + 32 * (i + 1) by omega]
        rfl
      · simp [Store.set, hr]
      · simp [Store.set]
      · -- memory: the new word reads back, older words are not disturbed
        intro j hj
        show loadWord (storeWord sti.memory _ _) _ = _
        rw [toNat_ofNat_small (by omega)]
        by_cases hji : j = i
        · subst hji
          rw [Word.loadWord_storeWord_same]
          simp [Store.set, toNat_ofNat_lt hcp, he]
        · rw [Word.loadWord_storeWord_disjoint _ _ _ _ (by simp only [Layout.addr]; omega),
            hmi j (by omega)]
          simp [Store.set, hji]
      · intro x hx hpx
        simp only [Store.set, if_neg hpx, if_neg (hx i (by omega))]
        exact hfr x (fun j hj => hx j (by omega)) hpx
      · intro a ha
        show storeWord sti.memory _ _ a = _
        rw [toNat_ofNat_small (by omega), storeWord_outside _ _ _ _ (fun h' => ha
          ⟨(L.addr reg 0, 32 * (i + 1)), List.mem_singleton_self _, by
            simp only [Layout.addr] at h' ⊢; omega⟩)]
        exact hun a (fun ⟨iv, hiv, h1, h2⟩ => ha ⟨(L.addr reg 0, 32 * (i + 1)),
          List.mem_singleton_self _, by
            simp only [List.mem_singleton] at hiv; subst hiv; simp only at h1 h2 ⊢; omega⟩)
      · exact hh
      · exact he
    · -- the guard is true and the word is out of range: revert, and the meaning rejects
      rename_i hc hk
      simp only [zeroW] at hc hk
      have hin : i < n := by
        have := b2w_ne_zero hc
        rw [cond_lt hb hi] at this
        exact of_decide_eq_true this
      have hcp : cptr + 32 * i < 2 ^ 256 := by omega
      simp only [toNat_ofNat_lt hcp, he] at hk
      have hw : (wordFrom st.env.calldata (cptr + 32 * i)).ult (σ (.var "r")) = false := by
        have := b2w_ne_zero hk
        simp only [decide_eq_true_eq] at this
        exact b2w_eq_zero this
      refine ⟨?_⟩
      simp only [BlockPost, readEvalsSpec]
      rw [hrl, show n - i = (n - (i + 1)) + 1 by omega]
      simp only [readLoop, hw]
      exact ⟨trivial, rfl⟩

end Proto
