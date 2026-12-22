import Proto.Call.Program
import Proto.Call.CallBlock

/-!
# Proto.Call.Toy: a toy verifier with two calls on the same input, and its `failure_monotone`

## Purpose
SPEC §18 asks the prototype to exercise every layer once; this file does it for precompile
calls. It certifies the two block kinds (call site, arithmetic) as `CBlock`s, assembles a toy
program, checks it by computation, and instantiates the generic `failure_monotone`. Layer: the
headline (SPEC §2), on a toy.

The program, with `inp` at `0x100` (5 words), `out1` at `0x200`, `out2` at `0x300` (4 words each),
`acc` at `0x400`:
```
mstore(0x180, mulmod(mload(0x100), mload(0x120), r))         // inp[4] := inp[0]·inp[1]
if success {                                                 // site (1, 0)
    success := staticcall(gas(), 0x0c, 0x100, 0xa0, 0x200, 0x80)
    success := and(success, eq(returndatasize(), 0x80))
}
mstore(0x400, addmod(mload(0x200), mload(0x220), r))         // acc := out1[0] + out1[1]
if success {                                                 // site (2, 0): same input
    success := staticcall(gas(), 0x0c, 0x100, 0xa0, 0x300, 0x80)
    success := and(success, eq(returndatasize(), 0x80))
}
if iszero(success) { revert(0, 0) }
mstore(0, 1)
return(0, 0x20)
```

## Main definitions
* `callBlock c`, `arithBlock dst e`: the two certified block kinds.
* `toyL`, `toyD`, `toyProg`, `toyCode`: the toy layout, initial meaningful slots, program, code.
* `exP`, `exσ`, `exSt`: a concrete precompile (answers 128 zero bytes) and start state.

## Main statements
* `call_mono`, `call_absorb`, `call_failed`: the meaning facts of a call site.
* `toy_wf`: the toy program is well formed (by computation).
* `toy_second_fails`: on the meaning, if the second call fails, the verdict is reject, whatever the
  first call did, though both calls have the same input.
* `toy_failure_monotone`: SPEC §2.4 `failure_monotone` for the toy.
* `toy_accepts`: the ordinary run of the toy accepts for `exP` from `exSt`, so the theorem's
  conclusion is not vacuous.

## Proof strategy
The certified blocks collect lemmas proved elsewhere (`call_holds`, `call_holdsMF`, `arith_holds`,
`CSpec.holdsMF_of_noExt`); `call_mono` is a case split on the meaning. The toy statements are
instances of `Proto.Call.Program`, with `wf` and the concrete verdict by `decide +kernel`
(kernel reduction, not `native_decide`).

## Assumptions
None.

## References
SPEC §2.4, §3.3, §18. Template of the call text: the pairing-batch call of the generated verifier.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM

/-! ### The call site as a certified block -/

/-- A marked (failed) site leaves `success = 0`, whether the call ran or was skipped.
    *Used in:* `call_mono`, `toy_second_fails`. -/
theorem call_failed (c : CallSite) (P : Precompiles) (ch : Site → Bool) (σ σ' : Store)
    (hch : ch c.site = true) (h : callSem c (Oracle.chosen P ch) σ = .next σ') :
    σ' (.var "success") = 0 := by
  simp only [callSem, Oracle.chosen, hch, ite_true] at h
  split at h
  · cases h; assumption
  · cases h; simp [Store.set]

/-- **Monotone (call site).** If the meaning at a choice `ch` ends with `success ≠ 0`, the site
    was not marked failed or not reached, and the meaning at the ordinary answers is the same.
    *Used in:* `callBlock`. -/
theorem call_mono (c : CallSite) (P : Precompiles) (ch : Site → Bool) (σ σ' : Store)
    (h : callSem c (Oracle.chosen P ch) σ = .next σ') (hs : σ' (.var "success") ≠ 0) :
    callSem c (Oracle.ordinary P) σ = .next σ' := by
  cases hch : ch c.site
  · simpa [callSem, Oracle.chosen, Oracle.ordinary, hch] using h
  · exact absurd (call_failed c P ch σ σ' hch h) hs

/-- **Absorbing (call site).** With `success = 0` the call is skipped. *Used in:* `callBlock`. -/
theorem call_absorb (c : CallSite) (q : Oracle) (σ σ' : Store) (hs : σ (.var "success") = 0)
    (h : callSem c q σ = .next σ') : σ' (.var "success") = 0 := by
  simp only [callSem, hs, ite_true] at h; cases h; exact hs

/-- **The call site, certified.** -/
def callBlock (c : CallSite) : CBlock where
  code L := callCode L c
  spec := callSpec c
  holds L := call_holds L c
  holdsMF L := call_holdsMF L c
  mono P ch _ σ σ' h hs := call_mono c P ch σ σ' h hs
  absorb q _ σ σ' hs h := call_absorb c q σ σ' hs h

/-! ### The arithmetic block as a certified block -/

/-- Expression trees make no external call. *Used in:* `arithBlock`. -/
theorem FExpr.noExt (L : Layout) : ∀ e : FExpr, NoExt.expr (e.toYul L) = true
  | .slot (.mem _ _) => rfl
  | .slot (.var _) => rfl
  | .const _ => rfl
  | .add a b => by
      simp [FExpr.toYul, NoExt.expr, NoExt.exprs, extOp, FExpr.noExt L a, FExpr.noExt L b]
  | .mul a b => by
      simp [FExpr.toYul, NoExt.expr, NoExt.exprs, extOp, FExpr.noExt L a, FExpr.noExt L b]

/-- **The arithmetic block (`mstore(dst, e)`), certified.** Its may-fail contract comes for free
    (`CSpec.holdsMF_of_noExt`). It never writes `success`; its meaning ignores the oracle.
    Hypothesis `hd`: the destination is a memory word, so `success` is not written. -/
def arithBlock (dst : RegionName × Nat) (e : FExpr) : CBlock where
  code L := arithCode L dst e
  spec := CSpec.ofSpec (arithSpec dst e) rfl
  holds L P gf := (arith_holds L dst e).at _
  holdsMF L := CSpec.holdsMF_of_noExt
    (by simp [arithCode, NoExt.block, NoExt.stmt, NoExt.expr, NoExt.exprs, extOp, FExpr.noExt])
    rfl (fun P gf => (arith_holds L dst e).at _)
  mono _ _ _ _ _ h _ := h
  absorb _ env σ σ' hs h := by
    rw [(arithSpec dst e).frame env σ σ' h (.var "success") (by simp [arithSpec])]; exact hs

/-! ### The toy program -/

/-- The toy layout: `inp` (5 words), `out1`, `out2` (4 words each), `acc` (1 word). -/
def toyL : Layout where
  region r :=
    if r = "inp" then ⟨0x100, 5⟩ else if r = "out1" then ⟨0x200, 4⟩
    else if r = "out2" then ⟨0x300, 4⟩ else if r = "acc" then ⟨0x400, 1⟩ else ⟨0, 0⟩
  bounded := by intro r; repeat (first | decide | split)

/-- The first call: site (1, 0), MSM-like address `0x0c`, `inp` to `out1`. -/
def call1 : CallSite := ⟨(1, 0), 0x0c, "inp", 5, "out1", 4⟩
/-- The second call: site (2, 0), the SAME input as `call1`, to `out2`. -/
def call2 : CallSite := ⟨(2, 0), 0x0c, "inp", 5, "out2", 4⟩

/-- The toy program: arithmetic, call, arithmetic on the output, the same call again. -/
def toyProg : CProg :=
  [arithBlock ("inp", 4) (.mul (.slot (.mem "inp" 0)) (.slot (.mem "inp" 1))),
   callBlock call1,
   arithBlock ("acc", 0) (.add (.slot (.mem "out1" 0)) (.slot (.mem "out1" 1))),
   callBlock call2]

/-- The toy's code, with the verdict code. -/
def toyCode : Block Op := CProg.code toyL toyProg

/-- The slots meaningful at entry: `r`, `success`, `inp[0..3]`, `out1`, `out2`. `inp[4]` is not:
    the first block writes it. -/
def toyD : List Slot :=
  [.var "r", .var "success"] ++ (List.range 4).map (.mem "inp") ++
    (List.range 4).map (.mem "out1") ++ (List.range 4).map (.mem "out2")

/-- **The toy program is well formed**, by computation. -/
theorem toy_wf : CProg.wf toyL toyD toyProg = true := by decide +kernel

/-- **Same input, different outcome, on the meaning.** If the second site fails, the verdict is
    reject, whatever the first site did; the two calls have identical input, and only the site
    tells them apart.
    *Used in:* nothing; it shows the site-indexed oracle says what SPEC §3.3 step 1 wants. -/
theorem toy_second_fails (P : Precompiles) (env : ExecEnv) (σ : Store) :
    CProg.verdict (Oracle.chosen P (fun s => decide (s = (2, 0)))) env σ toyProg = .reject := by
  simp only [CProg.verdict, toyProg, CProg.run]
  repeat' (split <;> try rfl)
  rename_i h
  have h0 := call_failed call2 P (fun s => decide (s = (2, 0))) _ _ (by decide) h
  simp [verdictOf, h0]

/-- **`failure_monotone` for the toy (SPEC §2.4).** If some run of the toy code returns `true` in
    the world where each of the two calls may fail independently and `gas()` may report any word,
    then some run returns `true` when the precompile answers as `P`.
    * Hypothesis `hR`: the start state represents a store on `toyD`.
    * Does not say: anything about states that do not represent a store (the shell is not
      modelled).
    * Used in: nothing further; it is the headline of the prototype. -/
theorem toy_failure_monotone (P : Precompiles) (gf : EvmState → U256) (funs : FunEnv (MF P))
    (funs' : FunEnv (YD (ordinary P gf))) (σ : Store) (V : List (String × U256)) (st : EvmState)
    (hR : Rep toyL toyD σ V st) :
    ReturnsTrue (MF P) funs V st toyCode id →
      ReturnsTrue (YD (ordinary P gf)) funs' V st toyCode id :=
  CProg.failure_monotone toyL toyProg toyD toy_wf P gf funs funs' σ V st hR

/-! ### Not vacuous -/

/-- A precompile that always answers 128 zero bytes. -/
def exP : Precompiles := fun _ _ => some (List.replicate 128 0)
/-- The start store: `success = 1`, every other slot 0. -/
def exσ : Store := fun x => if x = .var "success" then 1 else 0
/-- The start state: zero memory, nothing halted. -/
def exSt : EvmState := EvmState.init

/-- Zero memory loads the word 0. -/
theorem loadWord_zero (p : Nat) : loadWord (fun _ => 0) p = 0 := by
  have step : ((0 : U256) <<< (8 : Nat) ||| BitVec.ofNat 256 (0 : UInt8).toNat) = 0 := by decide
  unfold loadWord
  generalize List.range 32 = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, step]; exact ih

/-- The start state represents the start store on `toyD`. -/
theorem ex_rep : Rep toyL toyD exσ (envOf exσ) exSt := by
  refine ⟨fun r i _ => ?_, rfl, rfl⟩
  show loadWord (fun _ => 0) _ = _
  rw [loadWord_zero]; simp [exσ]

/-- **The toy accepts in the ordinary world for `exP`**: some run returns `true`. So the
    conclusion of `toy_failure_monotone` can hold, and the meaning is not trivially reject. -/
theorem toy_accepts :
    ReturnsTrue (YD (ordinary exP (fun _ => 0))) [] (envOf exσ) exSt toyCode id :=
  (CProg.accepts_iff toyL toyProg toyD toy_wf exP _ [] exσ (envOf exσ) exSt ex_rep).mpr
    (by decide +kernel)

end Proto
