import Proto.Blocks.Value

/-!
# Proto.Blocks.Arith: straight-line arithmetic by reflection (block 1)

## Purpose
SPEC §5.7: the generator's straight-line field arithmetic as one syntax of expression trees
(`FExpr`), with one emitter, one meaning, and one lemma that covers every tree. Then block
family 1, `mstore(dst, <expr>)`, with its `Holds` lemma. Layer: block library (SPEC §3).

## Main definitions
* `FExpr`: slots, constants, `add`, `mul`.
* `FExpr.toYul`: the Yul expression (`mload`, literal, `addmod`, `mulmod`, modulus `r`).
* `FExpr.evalW`: the word meaning, exactly as the EVM computes it (modulus 0 included).
* `FExpr.reads`, `FExpr.depth`: the slots an expression reads, and fuel enough to evaluate it.
* `arithCode`, `arithSpec`: block 1's emitter and specification.

## Main statements
* `FExpr.wpVal`: for every tree, its Yul evaluates to its word meaning and touches nothing
  a post-condition sees (one lemma for all trees, by induction).
* `arith_holds`: block 1 meets its contract, for every layout, destination and tree.

## Proof strategy
`FExpr.wpVal` is by structural induction on the tree, each case one rule of `Proto.Blocks.Value`.
`arith_holds` applies `Triple.of_wp`, peels the statement and the `mstore` with the lemmas of
`Proto.Blocks.Value`, and checks the post-condition: the stored word reads back
(`loadWord_storeWord_same`) and every other byte is untouched (`storeWord_outside`).

## Assumptions
None. In particular nothing is assumed about `r` (it need not be prime or non-zero): the
meaning is the EVM word operation. The field reading (`ZMod p`) is not in the prototype.

## References
SPEC §5.7. Emitted text for an example, with `L.addr "out" 0 = 0x300`, `L.addr "evals" 1 = 0x220`,
`L.addr "evals" 2 = 0x240` and `e = mul(evals[1], evals[2])`:
```
mstore(0x300, mulmod(mload(0x220), mload(0x240), r))
```
(the printer of `Proto.Gen.Cst` would print the literals in hex; `arithCode` is the AST).
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge

/-- Straight-line field expressions, as the generator builds them. -/
inductive FExpr
  /-- The value of a slot (memory word via `mload`, or a long-lived variable). -/
  | slot (x : Slot)
  /-- A constant (taken modulo `2^256`). -/
  | const (c : Nat)
  /-- Modular addition, modulus `r`. -/
  | add (a b : FExpr)
  /-- Modular multiplication, modulus `r`. -/
  | mul (a b : FExpr)
  deriving DecidableEq, Repr

/-- **Emitter** for expressions. The modulus is the Yul variable `r` (as in the template), not a
    literal. -/
def FExpr.toYul (L : Layout) : FExpr → Expr Op
  | .slot (.mem r i) => .builtin .mload [.lit (.number (L.addr r i))]
  | .slot (.var x) => .var x
  | .const c => .lit (.number c)
  | .add a b => .builtin .addmod [a.toYul L, b.toYul L, .var "r"]
  | .mul a b => .builtin .mulmod [a.toYul L, b.toYul L, .var "r"]

/-- **Meaning** of an expression: `evalW σ e` with `⟦slot x⟧ = σ x`, `⟦c⟧ = c mod 2^256`,
    `⟦a + b⟧ = (⟦a⟧ + ⟦b⟧) mod σ(r)`, `⟦a · b⟧ = (⟦a⟧ · ⟦b⟧) mod σ(r)`, and 0 if `σ(r) = 0`. -/
def FExpr.evalW (σ : Store) : FExpr → U256
  | .slot x => σ x
  | .const c => BitVec.ofNat 256 c
  | .add a b => wAddmod (a.evalW σ) (b.evalW σ) (σ (.var "r"))
  | .mul a b => wMulmod (a.evalW σ) (b.evalW σ) (σ (.var "r"))

/-- The slots an expression reads; `add`/`mul` also read `r`. -/
def FExpr.reads : FExpr → List Slot
  | .slot x => [x]
  | .const _ => []
  | .add a b => a.reads ++ b.reads ++ [.var "r"]
  | .mul a b => a.reads ++ b.reads ++ [.var "r"]

/-- Fuel enough to evaluate the expression (an upper bound, not tight). -/
def FExpr.depth : FExpr → Nat
  | .slot _ => 3
  | .const _ => 1
  | .add a b => max a.depth b.depth + 5
  | .mul a b => max a.depth b.depth + 5

/-- Every expression needs fuel at least 1. *Used in:* the fuel arithmetic of `FExpr.wpVal`. -/
theorem FExpr.depth_pos (e : FExpr) : 1 ≤ e.depth := by
  cases e <;> simp [FExpr.depth] <;> omega

/-- **One lemma for all expression trees (SPEC §5.7).**
    * Statement: for every tree `e`, from a machine whose memory represents `σ` on `D` and whose
      environment is `envOf σ`, the Yul `e.toYul L` evaluates to `e.evalW σ` and leaves memory,
      environment and halting flag unchanged.
    * Hypotheses: `hmem` memory holds the store on `D`; the slots read are in `D` (otherwise
      `mload` reads a stale word); the slots read are valid (otherwise an address may exceed
      `2^32` and wrap).
    * Does not say: anything about field semantics; `evalW` is word arithmetic.
    * Used in: `arith_holds`. -/
theorem FExpr.wpVal {O : Oracles} (funs : FunEnv (YD O)) (L : Layout) (σ : Store) (D : List Slot)
    (mem : EvmState)
    (hmem : ∀ r i, Slot.mem r i ∈ D → loadWord mem.memory (L.addr r i) = σ (.mem r i)) :
    ∀ e : FExpr, (∀ x ∈ e.reads, x ∈ D) → (∀ x ∈ e.reads, x.valid L = true) →
      WpVal funs (envOf σ) e.depth mem (e.toYul L) (e.evalW σ) := by
  -- Strategy: structural induction on `e`; `D` and validity are generalised by being stated
  -- under the `∀ e`. A slot is an `mload` of a literal address (rule `builtin` with `exec_mload`)
  -- or a variable; `add`/`mul` are a built-in over the two sub-results and `r`. The modulus is
  -- read from the environment once, here.
  have hr : WpVal (O := O) funs (envOf σ) 1 mem (.var "r") (σ (.var "r")) :=
    WpVal.var mem (envOf_get σ (by decide))
  intro e
  induction e with
  | slot x =>
      intro hD hv
      cases x with
      | mem r i =>
          have hvi : i < (L.region r).words := by
            simpa [Slot.valid] using hv (.mem r i) (by simp [FExpr.reads])
          have hlt := L.addr_lt hvi
          refine WpVal.builtin (WpArgs.cons (WpVal.lit mem _) (WpArgs.nil mem)) ?_
          intro st hst
          refine ⟨touchMemory st (BitVec.ofNat 256 (L.addr r i)).toNat 32,
            hst.trans (same_touch _ _ _), ?_⟩
          rw [exec_mload, toNat_ofNat_small (by omega), hst.1,
            hmem r i (hD _ (by simp [FExpr.reads]))]
          rfl
      | var x =>
          have hx : x ∈ Γ := by simpa [Slot.valid] using hv (.var x) (by simp [FExpr.reads])
          exact (WpVal.var mem (envOf_get σ hx)).mono (by simp [FExpr.depth])
  | const c =>
      intro _ _
      exact WpVal.lit mem c
  | add a b iha ihb =>
      intro hD hv
      have ha := iha (fun x h => hD x (by simp [FExpr.reads, h]))
        (fun x h => hv x (by simp [FExpr.reads, h]))
      have hb := ihb (fun x h => hD x (by simp [FExpr.reads, h]))
        (fun x h => hv x (by simp [FExpr.reads, h]))
      refine (WpVal.builtin (WpArgs.cons ha (WpArgs.cons hb (WpArgs.cons hr (WpArgs.nil mem))))
        (fun st h => ⟨st, h, exec_addmod O _ _ _ st⟩)).mono ?_
      have := a.depth_pos; have := b.depth_pos
      simp only [FExpr.depth]; omega
  | mul a b iha ihb =>
      intro hD hv
      have ha := iha (fun x h => hD x (by simp [FExpr.reads, h]))
        (fun x h => hv x (by simp [FExpr.reads, h]))
      have hb := ihb (fun x h => hD x (by simp [FExpr.reads, h]))
        (fun x h => hv x (by simp [FExpr.reads, h]))
      refine (WpVal.builtin (WpArgs.cons ha (WpArgs.cons hb (WpArgs.cons hr (WpArgs.nil mem))))
        (fun st h => ⟨st, h, exec_mulmod O _ _ _ st⟩)).mono ?_
      have := a.depth_pos; have := b.depth_pos
      simp only [FExpr.depth]; omega

/-! ### Block 1: `mstore(dst, <expr>)` -/

/-- **Emitter of block 1**: `mstore(<address of dst>, <e>)`. Example in the module header. -/
def arithCode (L : Layout) (dst : RegionName × Nat) (e : FExpr) : Block Op :=
  [.exprStmt (.builtin .mstore [.lit (.number (L.addr dst.1 dst.2)), e.toYul L])]

/-- **Specification of block 1.**

    | slots read | slots written | scratch |
    | --- | --- | --- |
    | `e.reads` | `dst` | none |

    Meaning: `σ ↦ next σ[dst := ⟦e⟧σ]`; it never rejects. Needs: `dst` and every slot read valid. -/
def arithSpec (dst : RegionName × Nat) (e : FExpr) : BlockSpec where
  sig :=
    { reads := e.reads
      writes := [.mem dst.1 dst.2]
      scratch := fun _ => []
      needs := fun L => (Slot.mem dst.1 dst.2).valid L && e.reads.all (·.valid L) }
  sem := fun _ σ => .next (σ.set (.mem dst.1 dst.2) (e.evalW σ))
  frame := by
    intro env σ σ' h x hx
    cases h
    simp only [List.mem_singleton] at hx
    simp [Store.set, hx]

/-- `storeWord` leaves every byte outside its 32 bytes alone. *Used in:* every `mstore` block. -/
theorem storeWord_outside (mem : Nat → UInt8) (p a : Nat) (v : U256) (h : ¬ (p ≤ a ∧ a < p + 32)) :
    storeWord mem p v a = mem a := by
  simp only [storeWord]; rw [if_neg h]

/-- **Block 1 contract.** The code the emitter `arithCode` produces meets `arithSpec`.
    * Hypotheses: none beyond those of `Holds`.
    * Footprint: the 32 bytes of `dst`, because `mstore` writes exactly those and `mload` none.
    * Does not say: anything for an invalid `dst` (then `needs` is false and `Holds` is vacuous).
    * Used in: `Blk.holds`. -/
theorem arith_holds (L : Layout) (dst : RegionName × Nat) (e : FExpr) :
    Holds L (arithCode L dst e) (arithSpec dst e) := by
  -- Strategy: (1) unpack needs and `Rep`; (2) the address literal and `e` evaluate
  -- (`FExpr.wpVal`); (3) the `mstore` step; (4) the post-condition: read-back and unchanged
  -- memory outside the 32 bytes of `dst`.
  -- Step 1.
  intro hneeds O funs D σ V st hreads _ hR
  simp only [arithSpec, Bool.and_eq_true, List.all_eq_true] at hneeds
  obtain ⟨hdv, hev⟩ := hneeds
  have hdlt := L.addr_lt (by simpa [Slot.valid] using hdv)
  obtain ⟨hmem, hV, hlive⟩ := hR
  subst hV
  -- Step 2.
  have he := FExpr.wpVal funs L σ D st hmem e hreads hev
  have hargs := WpArgs.cons (WpVal.lit (funs := funs) (V := envOf σ) st (L.addr dst.1 dst.2))
    (WpArgs.cons he (WpArgs.nil st))
  -- Step 3.
  refine Triple.of_wp ((e.depth + 7 + 1) + 2) (wpSS_single (wpS_exprStmt ?_))
  refine wpE_builtin_of_args hargs ?_ (e.depth + 7) (by omega)
  intro st1 hs1
  refine ⟨[], _, rfl, ?_⟩
  -- Step 4.
  refine ⟨wpSS_nil ?_⟩
  show BlockPost L (arithSpec dst e) σ st _ _ .normal
  simp only [BlockPost, arithSpec]
  refine ⟨trivial, ?_, ?_, (envOf_set_mem σ _ _ _).symm, ?_, ?_⟩
  · exact hs1.2.2.trans hlive
  · exact hs1.2.1
  · intro r i hri
    simp only [List.mem_singleton, Slot.mem.injEq] at hri
    obtain ⟨rfl, rfl⟩ := hri
    show loadWord (storeWord st1.memory _ _) _ = _
    rw [toNat_ofNat_small (by omega), Word.loadWord_storeWord_same]
    simp [Store.set]
  · intro a ha
    show storeWord st1.memory _ _ a = st.memory a
    rw [toNat_ofNat_small (by omega), storeWord_outside _ _ _ _ (fun h => ha ⟨(L.addr dst.1 dst.2, 32), by
      simp [Sig.footprint, Slot.bytes], h⟩), hs1.1]

end Proto
