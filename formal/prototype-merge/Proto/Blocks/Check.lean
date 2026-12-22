import Proto.Blocks.Arith

/-!
# Proto.Blocks.Check: a block that can reject (block 2)

## Purpose
Block family 2: read one calldata word at a fixed offset, revert unless it is below `r`
(canonical field element), store it. Tests SPEC §5.3's exact rejection on a straight-line block
and `wp_run` on concrete code with a symbolic store. Layer: block library.

## Main definitions
* `checkCode`: the emitter. `checkSpec`: the specification.
* `litNum`, `zeroW`, `b2w_ne_zero`, `b2w_eq_zero`: small rewriting facts for `wp_run` leaves.

## Main statements
* `check_holds`: the block meets its contract, both branches: if the word is below `r` the run
  ends normally with the word stored; otherwise it halts with revert and empty data.

## Proof strategy
`Triple.of_wp` with literal fuel 20, then `wp_run` executes the code symbolically and splits on
the `if`. Each leaf is closed by matching the branch condition with the meaning's `if`.

## Assumptions
None. `off < 2^256` is in `needs` (larger offsets wrap in the literal).

## References
SPEC §5.3, §5.4. Template shape: the canonicity check of `TranscriptProofParser.yul` (the
evaluation loop body, lines 318–323 at the pin). Emitted text, `off = 4`, `dst` at `0x320`:
```
{
    let w := calldataload(4)
    if iszero(lt(w, r)) { revert(0, 0) }
    mstore(0x0320, w)
}
```
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge Proto.WpTac

/-- **Emitter of block 2.** Example in the module header. -/
def checkCode (L : Layout) (off : Nat) (dst : RegionName × Nat) : Block Op :=
  [.block [
    .letDecl ["w"] (some (.builtin .calldataload [.lit (.number off)])),
    .cond (.builtin .iszero [.builtin .lt [.var "w", .var "r"]])
      [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])],
    .exprStmt (.builtin .mstore [.lit (.number (L.addr dst.1 dst.2)), .var "w"])]]

/-- **Specification of block 2.**

    | slots read | slots written | scratch |
    | --- | --- | --- |
    | `r` | `dst` | none |

    Meaning: with `w = calldata[off .. off+32]` (zero-padded), `σ ↦ next σ[dst := w]` if `w < σ(r)`,
    and `reject` otherwise. Needs: `dst` valid and `off < 2^256`. -/
def checkSpec (off : Nat) (dst : RegionName × Nat) : BlockSpec where
  sig :=
    { reads := [.var "r"]
      writes := [.mem dst.1 dst.2]
      scratch := fun _ => []
      needs := fun L => (Slot.mem dst.1 dst.2).valid L && decide (off < 2 ^ 256) }
  sem := fun env σ =>
    let w := wordFrom env.calldata off
    if w.ult (σ (.var "r")) then .next (σ.set (.mem dst.1 dst.2) w) else .reject
  frame := by
    intro env σ σ' h x hx
    simp only at h
    split at h
    · cases h; simp only [List.mem_singleton] at hx; simp [Store.set, hx]
    · cases h

/-- The dialect's literal value is `BitVec.ofNat 256`. -/
theorem litNum {O : Oracles} (n : Nat) : (YD O).litValue (.number n) = BitVec.ofNat 256 n := rfl
/-- The dialect's zero is the word 0. -/
theorem zeroW {O : Oracles} : (YD O).zero = 0 := rfl

/-- A Boolean word that is not 0 came from `true`. -/
theorem b2w_ne_zero {b : Bool} (h : b2w b ≠ (0 : U256)) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

/-- A Boolean word that is 0 came from `false`. -/
theorem b2w_eq_zero {b : Bool} (h : b2w b = (0 : U256)) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

set_option wpLets false in
/-- **Block 2 contract**, both branches. The code `checkCode` emits meets `checkSpec`.
    * Hypotheses: those of `Holds`. `r` must be meaningful (it is in `reads`).
    * Footprint: the 32 bytes of `dst` (the `mstore`); `calldataload`, `lt`, `iszero` touch no
      memory.
    * Exact rejection: the revert branch ends with `halted = some (.revert, [])`, which is what
      `revert(0, 0)` does; no extra work was needed to state it exactly.
    * Does not say: anything about gas.
    * Used in: `Blk.holds`. -/
theorem check_holds (L : Layout) (off : Nat) (dst : RegionName × Nat) :
    Holds L (checkCode L off dst) (checkSpec off dst) := by
  -- Strategy: (1) unpack needs and `Rep`, making the environment the concrete list `envOf σ`;
  -- (2) `wp_run` (the post-condition is wrapped in `Hold` so `wp_run` stops there);
  -- (3) pass leaf: the meaning's `if` takes the same branch, check read-back and frame;
  -- (4) revert leaf: the meaning rejects, and the halt is exactly `revert` with empty data.
  -- Step 1.
  intro hneeds O funs D σ V st _ _ hR
  simp only [checkSpec, Bool.and_eq_true, decide_eq_true_eq] at hneeds
  obtain ⟨hdv, hoff⟩ := hneeds
  have hdlt := L.addr_lt (by simpa [Slot.valid] using hdv)
  obtain ⟨hmem, hV, hlive⟩ := hR
  subst hV
  refine (Triple.of_wp 20 (Q := fun V' st' o => Hold (BlockPost L (checkSpec off dst) σ st V' st' o))
    ?_).conseq (fun _ _ _ h => h.elim)
  simp only [envOf, Γ, List.map]
  -- Step 2.
  wp_run
  · -- Step 3: the check passes, the word is stored.
    rename_i hc
    simp only [litValue_num, zeroW, toNat_ofNat_lt hoff] at hc
    have hw : (wordFrom st.env.calldata off).ult (σ (.var "r")) = true := by
      have h1 := b2w_eq_zero hc
      simp only [decide_eq_false_iff_not] at h1
      exact b2w_ne_zero h1
    refine ⟨?_⟩
    simp only [BlockPost, checkSpec, hw, ite_true]
    refine ⟨trivial, hlive, rfl, ?_, ?_, ?_⟩
    · simp [envOf, Γ, Store.set]
    · intro r i hri
      simp only [List.mem_singleton, Slot.mem.injEq] at hri
      obtain ⟨rfl, rfl⟩ := hri
      show loadWord (storeWord st.memory _ _) _ = _
      rw [litValue_num, litValue_num, toNat_ofNat_small (by omega), Word.loadWord_storeWord_same,
        toNat_ofNat_lt hoff]
      simp [Store.set]
    · intro a ha
      show storeWord st.memory _ _ a = st.memory a
      rw [litValue_num, toNat_ofNat_small (by omega), storeWord_outside _ _ _ _ (fun h => ha
        ⟨(L.addr dst.1 dst.2, 32), by simp [Sig.footprint, Slot.bytes], h⟩)]
  · -- Step 4: the check fails, revert.
    rename_i hc
    simp only [litValue_num, zeroW, toNat_ofNat_lt hoff] at hc
    have hw : (wordFrom st.env.calldata off).ult (σ (.var "r")) = false := by
      have h1 := b2w_ne_zero hc
      simp only [decide_eq_true_eq] at h1
      exact b2w_eq_zero h1
    refine ⟨?_⟩
    simp only [BlockPost, checkSpec, hw]
    exact ⟨trivial, rfl⟩

end Proto
