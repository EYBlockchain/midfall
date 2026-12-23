import Midfall.Proofs.Lowering.Main
import Midfall.Proofs.Lowering.Shell.ShapeChecks

/-!
# Midfall.Examples.HeadShape: why the first block must be one guard

## Purpose
`Midfall.Proofs.Lowering.HeadChecked` asks that the first assembly block be a single guard
(`shape`). Three small contracts show that the check alone would not do: each satisfies every other
fact the lowering theorems use, and one of these theorems is false for it. Layer: examples
(SPEC §3).

## Main definitions
* `FactsWithoutShape I A`: `GenFacts I A` without the field `shape`.
* `headWrites`: the first block overwrites the free-memory pointer.
* `headCalls`: the first block calls a helper that only the main block defines.
* `headAlias`: the first block writes a word under one region name, the main block reads it under
  another.
* `shapeWorld`, `shapeCall`: the chain state and the call the three are run on.

## Main statements
* `genFacts_iff`: `shape` is exactly what `FactsWithoutShape` leaves out.
* `headWrites_facts`, `headWrites_accepts`: `guard_rejects` would be false: solc reserved memory up
  to `0x2000`, above the layout's base, and the meaning accepts.
* `headCalls_facts`, `headCalls_differs`: `shell_lowering` would be false from right to left: the
  meaning accepts and the contract does not.
* `headAlias_facts`, `headAlias_differs`: it would be false from left to right: the contract
  returns `true` and the meaning does not accept.

## Proof strategy
The checks and the meanings are closed computations. What the two contracts do is read off the walk
of the shell (`accepts_iff_blocks`), then the rules of `Midfall.Proofs.Lowering.Shell.Rules`.

## Assumptions
None.

## Not covered
That `shape` is the weakest condition that works: it is the one the builder meets.

## References
SPEC §12; `Midfall.Proofs.Lowering.Shell.Facts`, `Midfall.Proofs.Lowering.Main`.
-/
set_option autoImplicit false

namespace Midfall.Examples
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering
open Midfall.Spec

/-! ### The facts without the shape, the call and the chain state -/

/-- `GenFacts I A` without the field `shape` of `HeadChecked`. -/
structure FactsWithoutShape (I : GenInput) (A : Artifacts) : Prop where
  /-- As `GenFacts.main`. -/
  main : MainChecked I A
  /-- As `HeadChecked.block`. -/
  block : A.headGuard = emitL A.headCode
  /-- As `HeadChecked.checked`. -/
  checked : ∃ R, checkL A.ctx none
    { ns := ["shell_selector"], K := [], D := A.ctx.L.entryD 0 0, clean := true, flags := [] } 0
    A.headCode = .ok R
  /-- As `HeadChecked.sites`. -/
  sites : sitesL A.headCode 0 = some 0
  /-- As `GenFacts.guard`. -/
  guard : I.render.layout = .raised → ∃ rest,
    A.code = .ifNZ (.op2 .gt (.load (.lit 0x40) .fmp 0) (.lit (lowBase .raised))) [.revert0]
      :: rest
  /-- As `GenFacts.decoder`. -/
  decoder : ∀ (fmp : U256) (W : ExecEnv) (P : Precompiles) (H : Halo2.Hash) (call : Call),
    Meaning.Accepts A fmp W P H call → DecoderOk call.calldata

/-- The field `shape` is all that `FactsWithoutShape` leaves out. -/
theorem genFacts_iff (I : GenInput) (A : Artifacts) : GenFacts I A ↔
    FactsWithoutShape I A ∧ ∃ c, A.headCode = [.ifNZ c [.revert0]] :=
  ⟨fun f => ⟨⟨f.main, f.head.block, f.head.checked, f.head.sites, f.guard, f.decoder⟩,
    f.head.shape⟩, fun ⟨f, h⟩ => ⟨f.main, ⟨f.block, h, f.checked, f.sites⟩, f.guard, f.decoder⟩⟩

/-- A chain state in which every address holds the one-byte code `0xfe`: a key contract with an
    empty payload. -/
def shapeWorld : ExecEnv := { EvmState.init.env with extCodeOf := fun _ => [0xfe] }

/-- The call `verifyProof("", [])`: the selector and four words, 132 bytes, no value. -/
def shapeCall : Call where
  calldata := ⟨([0x1e, 0x8e, 0x1e, 0x13] ++ Bytes.wordBytes 0x40 ++ Bytes.wordBytes 0x60 ++
    Bytes.wordBytes 0 ++ Bytes.wordBytes 0).toArray⟩
  value := 0
  size_lt := by decide +kernel

/-- Revert unless `a` is `n`. -/
def requireEq (a : AExpr) (n : Nat) : ACode := .ifNZ (.op1 .iszero (.op2 .eq a (.lit n))) [.revert0]

/-- Accept every call of the shape of `shapeCall`: five guards, then return 1 from the region
    `out`. -/
def acceptEmpty : List ACode :=
  [requireEq (.cd (.lit 4)) 0x40, requireEq (.cd (.lit 0x24)) 0x60, requireEq (.cd (.lit 0x44)) 0,
   requireEq (.cd (.lit 0x64)) 0, requireEq .cdsize 0x84, .store (.lit 0x1000) .out 0 (.lit 1),
   .ret (.lit 0x1000) .out 0]

/-- The layout of the first two examples: the free-memory pointer's word, and one word at
    `0x1000`. -/
def shapeLayout : Layout :=
  Layout.ofRegions [(.fmp, ⟨0x40, 1⟩), (.out, ⟨0x1000, 1⟩)] none rfl

/-- The result is a return of the word 1. -/
def returnsOne : Res → Bool
  | .returned w _ => w == 1
  | _ => false

/-- A meaning that returns 1, by evaluation, on a call that selects `verifyProof`, accepts. -/
theorem accepts_of_eval {A : Artifacts} {fmp : U256} {W : ExecEnv} {P : Precompiles}
    {H : Halo2.Hash} {call : Call} (hs : Shell.Selects call.calldata)
    (h : returnsOne (Meaning.run A fmp W P H call) = true) : Meaning.Accepts A fmp W P H call := by
  refine ⟨hs, ?_⟩
  cases hm : Meaning.run A fmp W P H call with
  | returned w σ =>
      rw [hm] at h
      have h : w = 1 := by simpa [returnsOne] using h
      exact ⟨w, σ, rfl, by rw [h]; rfl⟩
  | _ => rw [hm] at h; cases h

/-- The call selects `verifyProof`. -/
theorem shapeCall_selects : Shell.Selects shapeCall.calldata := by
  unfold Shell.Selects; decide +kernel

/-- Passing `requireEq a n`: `a` is `n`, and what follows does not reject. -/
theorem requireEq_passed {C : Ctx} {env : ExecEnv} {ω : Oracle} {V : Vars} {σ : Store} {a : AExpr}
    {n : Nat} {q : List ACode} (h : semL C env ω (requireEq a n :: q) V σ ≠ .reject) :
    a.eval env V σ = BitVec.ofNat 256 n ∧ semL C env ω q V σ ≠ .reject := by
  obtain ⟨h0, h1⟩ := guard_passed h
  simp only [AExpr.eval, Op1.eval, Op2.eval] at h0
  rw [b2w_eq_zero] at h0
  refine ⟨of_decide_eq_true (b2w_ne_zero (of_decide_eq_false h0)), fun hq => h (h1.trans hq)⟩

/-- The five guards of `acceptEmpty` give the decoder's condition, after any straight code. -/
theorem acceptEmpty_decoder {C : Ctx} {env : ExecEnv} {ω : Oracle} {V : Vars} {σ : Store}
    {pre : List ACode} (hpre : pre.all ACode.straight = true) {cd : Midfall.Bytes}
    (hcd : env.calldata = cd.data.toList)
    (h : semL C env ω (pre ++ acceptEmpty) V σ ≠ .reject) : DecoderOk cd := by
  -- Strategy: pass the straight code, then the five guards; `decoderOk_of_shape` at a proof of
  -- length 0 and no public input.
  obtain ⟨V1, σ1, -, h1⟩ := straight_split _ pre hpre h
  rw [h1, acceptEmpty] at h
  obtain ⟨g1, h⟩ := requireEq_passed h
  obtain ⟨g2, h⟩ := requireEq_passed h
  obtain ⟨g3, h⟩ := requireEq_passed h
  obtain ⟨g4, h⟩ := requireEq_passed h
  obtain ⟨g5, -⟩ := requireEq_passed h
  simp only [AExpr.eval, hcd] at g1 g2 g3 g4 g5
  exact decoderOk_of_shape 0 0 (by decide) g1 g2 g3 g4 g5

/-- `MainChecked` from evaluation, for a main block made of its definitions and its code, without
    call sites or a read-only region. -/
theorem mainChecked_of_eval {I : GenInput} {A : Artifacts} {base : Nat} (hb : I.layoutBase = base)
    (rs : List (RegionName × Region)) (h1 : A.main = emitFns A.ctx.F ++ emitL A.code)
    (h2 : accepts (checkL A.ctx none
      { ns := ["vk", "shell_selector"], K := [], D := A.ctx.L.entryD 0x80 base, clean := true,
        flags := [] } 0 A.code) = true)
    (h3 : sitesL A.code 0 = some 0) (hsmall : _)
    (h4 : A.ctx.L = Layout.ofRegions rs none hsmall)
    (h5 : rs.all (fun p => decide (base ≤ p.2.base ∨ p.2.base + 32 * p.2.words ≤ 0x80)) = true) :
    MainChecked I A where
  block := h1 ▸ isBlockOf_append _ _
  checked := by rw [hb]; exact accepts_ok h2
  sites := ⟨0, h3⟩
  footprint a ha hi := by
    rw [hb] at hi; rw [h4]; exact footprint_ofRegions rs none hsmall 0x80 base h5 a ha hi
  rom ro hr := by rw [h4] at hr; cases hr

/-! ### A first block that writes memory -/

/-- **The first block overwrites the free-memory pointer with 0**, so the layout guard that starts
    the main block (the `raised` layout) reads 0 and passes, whatever solc reserved. -/
def headWrites : Artifacts where
  verifierSol := ""
  vkSol := ""
  payload := []
  headCode := [.store (.lit 0x40) .fmp 0 (.lit 0)]
  headGuard := emitL [.store (.lit 0x40) .fmp 0 (.lit 0)]
  code := .ifNZ (.op2 .gt (.load (.lit 0x40) .fmp 0) (.lit (lowBase .raised))) [.revert0] ::
    acceptEmpty
  main := emitL (.ifNZ (.op2 .gt (.load (.lit 0x40) .fmp 0) (.lit (lowBase .raised)))
    [.revert0] :: acceptEmpty)
  ctx := ⟨shapeLayout, []⟩

/-- `headWrites` satisfies every other fact, for the `raised` layout. -/
theorem headWrites_facts {I : GenInput} (hI : I.render.layout = .raised) :
    FactsWithoutShape I headWrites where
  main := mainChecked_of_eval (base := 0x1000) (by rw [GenInput.layoutBase, hI]; rfl) _ rfl
    (by decide +kernel) rfl rfl rfl rfl
  block := rfl
  checked := accepts_ok (by decide +kernel)
  sites := rfl
  guard _ := ⟨_, rfl⟩
  decoder fmp W P H call := by
    rintro ⟨-, w, σ, hr, -⟩
    refine acceptEmpty_decoder (C := headWrites.ctx) (ω := Oracle.ordinary P)
      (V := Shell.entryVars W) (σ := (Shell.entryStore shapeLayout fmp).set (.mem .fmp 0) 0)
      (env := (Shell.callState W H call).env)
      (pre := [.ifNZ (.op2 .gt (.load (.lit 0x40) .fmp 0) (.lit (lowBase .raised))) [.revert0]])
      rfl rfl fun h => ?_
    rw [show Meaning.run headWrites fmp W P H call = _ from h] at hr; cases hr

/-- The meaning accepts, with a free-memory pointer above the base `0x1000`: `guard_rejects` would
    be false. -/
theorem headWrites_accepts : Meaning.Accepts headWrites 0x2000 shapeWorld (fun _ _ => none)
    (fun _ => 0) shapeCall :=
  accepts_of_eval shapeCall_selects (by decide +kernel)

/-! ### A first block that calls a helper -/

/-- **The first block calls the helper `h`**, which does nothing and which the main block defines.
    The meaning finds it in the table; in the first block's Yul there is no such function. -/
def headCalls : Artifacts where
  verifierSol := ""
  vkSol := ""
  payload := []
  headCode := [.call false [] "h" [] []]
  headGuard := emitL [.call false [] "h" [] []]
  code := acceptEmpty
  main := emitFns [("h", ⟨[], [], []⟩)] ++ emitL acceptEmpty
  ctx := ⟨shapeLayout, [("h", ⟨[], [], []⟩)]⟩

/-- `headCalls` satisfies every other fact, for the `pin` layout. -/
theorem headCalls_facts {I : GenInput} (hI : I.render.layout = .pin) :
    FactsWithoutShape I headCalls where
  main := mainChecked_of_eval (base := 0x80) (by rw [GenInput.layoutBase, hI]; rfl) _ rfl
    (by decide +kernel) rfl rfl rfl rfl
  block := rfl
  checked := accepts_ok (by decide +kernel)
  sites := rfl
  guard h := by rw [hI] at h; cases h
  decoder fmp W P H call := by
    rintro ⟨-, w, σ, hr, -⟩
    refine acceptEmpty_decoder (C := headCalls.ctx) (ω := Oracle.ordinary P)
      (V := Shell.entryVars W) (σ := Shell.entryStore shapeLayout fmp)
      (env := (Shell.callState W H call).env) (pre := []) rfl rfl fun h => ?_
    rw [show Meaning.run headCalls fmp W P H call = _ from h] at hr; cases hr

/-- The key is linked: `shapeWorld` has the code `0xfe` everywhere, and the immutable is 0. -/
theorem shapeWorld_linked {A : Artifacts} (h : A.payload = []) : Linked A shapeWorld :=
  ⟨by rw [h]; rfl, by decide⟩

/-- **The meaning accepts and the contract does not**, on a call without value and with the key
    linked: `shell_lowering` would be false from right to left. -/
theorem headCalls_differs :
    Meaning.Accepts headCalls 0x80 shapeWorld (fun _ _ => none) (fun _ => 0) shapeCall ∧
    ¬ Contract.Accepts headCalls 0x80 shapeWorld (fun _ _ => none) (fun _ => 0) shapeCall := by
  refine ⟨accepts_of_eval shapeCall_selects (by decide +kernel), fun h => ?_⟩
  have h : AcceptsIn (ordinaryCalls _) ExternalGas.any headCalls 0x80 shapeWorld _ shapeCall := h
  rw [accepts_iff_blocks _ _ _ _ _ _ _ (shapeWorld_linked (A := headCalls) rfl).notOne] at h
  obtain ⟨-, -, -, h⟩ := h
  -- No rule evaluates a call of a function that is not in scope.
  rw [BlocksAccept, accK_block] at h
  have hexp : ∀ {V : Vars} {st : EvmState} {r},
      ¬ Step (DG (ordinaryCalls fun _ _ => none) ExternalGas.any) [[], [], [], []] V st
        (.expr (.call "h" [])) r := by
    intro V st r h
    cases h with
    | callOk _ h => cases h
    | callHalt _ h => cases h
    | callArgsHalt h => cases h
  have hno : ∀ {V : Vars} {st : EvmState} {r},
      ¬ Step (DG (ordinaryCalls fun _ _ => none) ExternalGas.any) [[], [], [], []] V st
        (.stmt (.exprStmt (.call "h" []))) r := by
    intro V st r hr
    cases hr with
    | exprStmt h => exact hexp h
    | exprStmtHalt h => exact hexp h
  rcases accK_cons.1 h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact hno h

/-! ### A first block that uses another region name -/

/-- **The first block writes 1 at `0x1000` under the name `a`; the main block returns the word at
    `0x1000` under the name `b`.** For the meaning these are two slots, and `b` holds 0. -/
def headAlias : Artifacts where
  verifierSol := ""
  vkSol := ""
  payload := []
  headCode := [.store (.lit 0x1000) (.ex "a") 0 (.lit 1)]
  headGuard := emitL [.store (.lit 0x1000) (.ex "a") 0 (.lit 1)]
  code := [.ret (.lit 0x1000) (.ex "b") 0]
  main := emitL [.ret (.lit 0x1000) (.ex "b") 0]
  ctx := ⟨Layout.ofRegions [(.ex "a", ⟨0x1000, 1⟩), (.ex "b", ⟨0x1000, 1⟩)] none rfl, []⟩

/-- The meaning of `headAlias` returns 0 on every call. -/
theorem headAlias_rejects (fmp : U256) (W : ExecEnv) (P : Precompiles) (H : Halo2.Hash)
    (call : Call) : ¬ Meaning.Accepts headAlias fmp W P H call := by
  rintro ⟨-, w, σ, hr, hw⟩
  have h0 : Shell.entryStore headAlias.ctx.L fmp (.mem (.ex "b") 0) = 0 := by
    show loadWord (storeWord (fun _ => 0) 0x40 fmp) 0x1000 = 0
    rw [Word.loadWord_storeWord_disjoint _ _ _ _ (by omega)]
    decide +kernel
  have hr : Res.returned (Shell.entryStore headAlias.ctx.L fmp (.mem (.ex "b") 0)) _ =
      .returned w σ := hr
  rw [h0] at hr
  cases hr
  exact absurd (Bytes.wordBytes_inj hw) (by decide)

/-- `headAlias` satisfies every other fact, for the `pin` layout. -/
theorem headAlias_facts {I : GenInput} (hI : I.render.layout = .pin) :
    FactsWithoutShape I headAlias where
  main := mainChecked_of_eval (base := 0x80) (by rw [GenInput.layoutBase, hI]; rfl) _ rfl
    (by decide +kernel) rfl rfl rfl rfl
  block := rfl
  checked := accepts_ok (by decide +kernel)
  sites := rfl
  guard h := by rw [hI] at h; cases h
  decoder fmp W P H call h := absurd h (headAlias_rejects fmp W P H call)

/-- **The contract returns `true` and the meaning does not accept**, with the key linked:
    `shell_lowering` would be false from left to right. -/
theorem headAlias_differs :
    Contract.Accepts headAlias 0x80 shapeWorld (fun _ _ => none) (fun _ => 0) shapeCall ∧
    ¬ Meaning.Accepts headAlias 0x80 shapeWorld (fun _ _ => none) (fun _ => 0) shapeCall := by
  refine ⟨?_, headAlias_rejects _ _ _ _ _⟩
  show AcceptsIn (ordinaryCalls _) ExternalGas.any headAlias 0x80 shapeWorld _ shapeCall
  rw [accepts_iff_blocks _ _ _ _ _ _ _ (shapeWorld_linked (A := headAlias) rfl).notOne]
  refine ⟨rfl, shapeCall_selects, by decide +kernel, ?_⟩
  rw [BlocksAccept, accK_block]
  show AccK _ _ _ [.exprStmt (.builtin .mstore [.lit (.number 0x1000), .lit (.number 1)])] _
  rw [accK_mstore (Ex.lit _) (Ex.lit _), accK_nil, accK_nil, accK_block]
  show AccK _ _ _ [.exprStmt (.builtin .ret [.lit (.number 0x1000), .lit (.number 32)])] _
  rw [accK_halt (Exs.cons (Ex.lit _) (Exs.cons (Ex.lit _) Exs.nil)) rfl rfl]
  show some (_, readBytes (storeWord _ 0x1000 _) 0x1000 32) = some (_, Bytes.wordBytes 1)
  rw [Bytes.readBytes_word, Word.loadWord_storeWord_same]
  rfl

end Midfall.Examples
