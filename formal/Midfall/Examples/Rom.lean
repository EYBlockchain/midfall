import Midfall.Ir.Helpers
import Midfall.Proofs.Lowering.Window

/-!
# Midfall.Examples.Rom: the read-only region, the key load and `switch`

## Purpose
Regression examples for the constructs that read the key's payload (SPEC §7.1), on a layout made
up here: a read-only region of two words, a writable region `out` that overlaps its second word,
and a result word. The tests run the check on small programs, accepted and rejected. The theorem
runs all three constructs in one block: load the key, read a byte of it, switch on the byte. Layer:
examples (SPEC §3).

## Main definitions
* `romBytes`, `romLayout`, `romLayoutWith`: the payload, the layout, the layout with another
  payload.
* `tabLayout`, `tabOk'`, `putTab`, `viaTab`: the same for the fixed tables.
* `romOkL`, `romOk'`: the check's verdict on a program, from the state where every slot is
  meaningful.
* `romCode`: the program of the theorem.
* `romS0`: its start state, where no slot of the three regions is meaningful.

## Main statements
* `romCode_holds`: **from any state whose variable `vk` holds an address with one byte and then the
  payload as code, every run of the printed block returns 22**, the value the arm of the payload's
  first byte stores, and such a run exists.
* `romCode_window`: the same block leaves the memory `[0x80, 0x100)` alone, in every chain state
  where the key's address holds the payload (PLAN §3 decision 56).
* `#guard`s, in the section "Tests".

## Proof strategy
The check's result is computed (`decide +kernel`), the invariant is established from the three
hypotheses, and `holds_block_any` gives the block's runs; its meaning is evaluated by `rfl`, and
`block_returns_iff` reads the returned word.

## Assumptions
None beyond the hypotheses of `romCode_holds` and `romCode_window`.

## References
SPEC §7.1 (the read-only region, `switch`), §5.5 (the check); PLAN §3 decisions 47, 56.
-/
set_option autoImplicit false

namespace Midfall.Examples
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-- The payload: 64 bytes, all 0 but the first two (`2`, `7`) and the last (`9`). -/
def romBytes : Array UInt8 := #[2, 7] ++ Array.replicate 61 0 ++ #[9]

/-- **The layout, with the payload `bs`**: the read-only region `vk` (two words at `0x100`, its
    address variable `vk`), the region `out` (the word at `0x120`, which is `vk[1]`), the region
    `res` (one word at `0x200`). -/
def romLayoutWith (bs : Array UInt8) : Layout :=
  Layout.ofRegions [(.vk, ⟨0x100, 2⟩), (.out, ⟨0x120, 1⟩), (.ex "res", ⟨0x200, 1⟩)]
    (some ⟨.vk, "vk", bs⟩) rfl

/-- The layout with the payload `romBytes`. -/
def romLayout : Layout := romLayoutWith romBytes

/-- Whether the check accepts `p` in the layout `L`, from the state where `vk` and `n` are in scope,
    no value is known and every slot is meaningful. -/
def romOkL (L : Layout) (p : List ACode) : Bool :=
  (checkL ⟨L, []⟩ none { ns := ["vk", "n"], K := [], D := DSet.all, clean := true, flags := [] } 0
      p).toOption.isSome

/-- `romOkL` in `romLayout`. -/
def romOk' (p : List ACode) : Bool := romOkL romLayout p

/-! ### Tests -/

/-- `let x := byte(0, mload(0x101))`: the payload's second byte, 7. -/
def readByte : ACode := .letE "x" (.rom .byte0 (al 0x101) 7)
/-- `let x := mload(0x120)`: the payload's second word, 9. -/
def readWord : ACode := .letE "x" (.rom .word (al 0x120) 9)
/-- A precompile call whose output is `out[0]`, the same bytes as `vk[1]`. -/
def callOver : ACode := .callRevert 0 ⟨5, al 0x120, .out, 0, 0, al 0x120, .out, 0, 1, none⟩

-- A read-only read is accepted: a byte, a two-byte number, a whole word.
#guard romOk' [readByte]
#guard romOk' [.letE "x" (.rom (.top 2) (al 0x100) 0x0207)]
#guard romOk' [readWord]
-- The same read is rejected when the payload's byte is another, or the annotation is.
#guard !romOkL (romLayoutWith (romBytes.set! 1 8)) [readByte]
#guard !romOk' [.letE "x" (.rom .byte0 (al 0x101) 8)]
-- A changed byte that no read looks at does not matter to the check.
#guard romOkL (romLayoutWith (romBytes.set! 2 8)) [readByte]
-- A read past the region's end is rejected; one byte at its end is accepted.
#guard !romOk' [.letE "x" (.rom .word (al 0x121) 0)]
#guard romOk' [.letE "x" (.rom .byte0 (al 0x13f) 9)]
-- After a call wrote over the word, the read is rejected; the other word is still readable.
#guard romOk' [callOver]
#guard !romOk' [callOver, readWord]
#guard romOk' [callOver, readByte]
-- A write annotated with the read-only region is rejected, whatever it writes.
#guard !romOk' [.store (al 0x100) .vk 0 (al 0)]
#guard !romOk' [.copyCd (al 0x100) .vk 0 (al 0) 1]
#guard !romOk' [.copyM (al 0x100) .vk 0 (al 0x200) (.ex "res") 0 1]
#guard romOk' [.store (al 0x200) (.ex "res") 0 (al 0)]

/-- `switch e case 1 { } case 2 { let x := y } default { revert(0, 0) }`; no `y` is in scope, so the
    arm of 2 is wrong. -/
def switchOn (e : AExpr) : ACode :=
  .switch e 2 (fun j => j + 1) fun | 0 => [] | 1 => [.letE "x" (av "y")] | _ => [.revert0]

-- A `switch` on a known value is checked on the arm it selects, and on no other.
#guard romOk' [switchOn (al 1)]
#guard !romOk' [switchOn (al 2)]
#guard romOk' [switchOn (al 3)]
#guard romOk' [switchOn (.op2 .sub (.rom .byte0 (al 0x101) 7) (al 6))]
-- A `switch` on a value the check does not know is rejected.
#guard !romOk' [.switch (av "n") 1 (fun _ => 0) (fun _ => [])]
#guard !romOk' [.switch (.cd (al 0)) 1 (fun _ => 0) (fun _ => [])]

-- The key load is accepted only as the load of the whole region, at its address, through `vk`.
#guard romOk' [.codeCopy (av "vk") (al 0x100) 2]
#guard !romOk' [.codeCopy (av "vk") (al 0x100) 1]
#guard !romOk' [.codeCopy (av "vk") (al 0x120) 2]
#guard !romOk' [.codeCopy (av "n") (al 0x100) 2]
#guard !romOkL (romLayoutWith (romBytes.push 0)) [.codeCopy (av "vk") (al 0x100) 2]
-- A layout without a read-only region accepts neither the load nor a read.
#guard !romOkL { romLayout with rom := none } [.codeCopy (av "vk") (al 0x100) 2]
#guard !romOkL { romLayout with rom := none } [readByte]
-- After the load, a word a call wrote over is readable again.
#guard romOk' [callOver, .codeCopy (av "vk") (al 0x100) 2, readWord]
-- The variable `vk` is never assigned nor declared.
#guard !romOk' [.assign "vk" (al 0)]
#guard !romOk' [.letE "vk" (al 0)]
#guard !romOk' [.callFlag 0 "vk" ⟨5, al 0x200, .ex "res", 0, 0, al 0x200, .ex "res", 0, 1, none⟩]
#guard romOk' [.assign "n" (al 0)]

/-! ### Tests of the fixed tables (PLAN §3 decision 62) -/

/-- Two tables at the same two words, `0x300`: the addresses `0x400`, `0x420` and the addresses
    `0x420`, `0x420`; and two words of data at `0x400`. -/
def tabLayout : Layout :=
  Layout.ofRegions [(.ex "t0", ⟨0x300, 2⟩), (.ex "t1", ⟨0x300, 2⟩), (.ex "dat", ⟨0x400, 2⟩)] none
    rfl [(.ex "t0", [0x400, 0x420]), (.ex "t1", [0x420, 0x420])]

/-- Whether the check accepts `p` in `tabLayout`, from the state where no table is stored. -/
def tabOk' (p : List ACode) : Bool :=
  (checkL ⟨tabLayout, []⟩ none
      { ns := [], K := [], D := tabLayout.entryD 0 0, clean := true, flags := [] } 0
      p).toOption.isSome

/-- `mstore(0x300 + 32 i, v)` into the table `t`. -/
def putTab (t : RegionName) (i v : Nat) : ACode := .store (al (0x300 + 32 * i)) t i (al v)
/-- `let x := mload(mload(0x300 + 32 i))`: the data word whose address the table holds. -/
def viaTab (i v : Nat) : ACode :=
  .letE "x" (.load (.rom .word (al (0x300 + 32 * i)) v) (.ex "dat") ((v - 0x400) / 32))

-- a stored word is known, and the address read from it gives the data word
#guard tabOk' [putTab (.ex "t0") 1 0x420, viaTab 1 0x420]
-- the annotation must be the table's value, and so must the value stored
#guard !tabOk' [putTab (.ex "t0") 1 0x420, viaTab 1 0x400]
#guard !tabOk' [putTab (.ex "t0") 1 0x400]
#guard !tabOk' [.store (al 0x300) (.ex "t0") 0 (.cd (al 0))]
-- a word is not known before it is stored
#guard !tabOk' [viaTab 1 0x420]
#guard !tabOk' [putTab (.ex "t0") 1 0x420, viaTab 0 0x400]
-- the second table at the same bytes replaces the first
#guard tabOk' [putTab (.ex "t0") 0 0x400, putTab (.ex "t1") 0 0x420, viaTab 0 0x420]
#guard !tabOk' [putTab (.ex "t0") 0 0x400, putTab (.ex "t1") 0 0x420, viaTab 0 0x400]
-- no other write may be annotated with a table
#guard !tabOk' [.copyCd (al 0x300) (.ex "t0") 0 (al 0) 1]
#guard !tabOk' [.copyM (al 0x300) (.ex "t0") 0 (al 0x400) (.ex "dat") 0 1]

/-! ### A block, end to end -/

/-- **Load the key, read its first byte, switch on it**: arm 1 stores 11, arm 2 stores 22, any other
    value reverts; then the stored word is returned. -/
def romCode : List ACode :=
  [.codeCopy (av "vk") (al 0x100) 2,
   .letE "op" (.rom .byte0 (al 0x100) 2),
   .switch (av "op") 2 (fun j => j + 1) fun
     | 0 => [.store (al 0x200) (.ex "res") 0 (al 11)]
     | 1 => [.store (al 0x200) (.ex "res") 0 (al 22)]
     | _ => [.revert0],
   .ret (al 0x200) (.ex "res") 0]

/-- The context: the layout, no helper. -/
def romC : Ctx := ⟨romLayout, []⟩

/-- **The start state**: `vk` in scope with an unknown value, and nothing of the regions
    meaningful, in particular not the read-only one: memory holds the payload only after the
    load. -/
def romS0 : SState :=
  { ns := ["vk"], K := [], D := DSet.all.kill 0x100 0x220, clean := true, flags := [] }

/-- The check accepts the program from the start state. -/
theorem romCode_accepted : (checkL romC none romS0 0 romCode).toOption.isSome = true := by
  decide +kernel

/-- **The invariant holds at the start**, for the store read off memory: `vk` holds the key's
    address `A`, whose code is one byte and then the payload, and nothing has halted. -/
theorem romS0_inv (st : EvmState) (A : U256) (hh : st.halted = none)
    (hA : (st.env.extCodeOf A).drop 1 = romBytes.toList) :
    Inv romLayout st.env romS0 (Store.ofMem romLayout st.memory) [("vk", A)] st := by
  -- Strategy: the conjuncts of `Inv` in order; two are not immediate. The read-only clause is
  -- vacuous because no word of `vk` is meaningful in `romS0`; `RomVar` is `hA`.
  refine ⟨rfl, by decide, fun _ _ h => (by cases h), ⟨fun _ _ _ => rfl, ?_,
    fun t ht => (by cases ht)⟩, hh, rfl, ⟨fun _ => rfl, fun _ _ h => (by cases h)⟩, ?_⟩
  · intro ro hro i hi hD
    cases hro
    have hi : i < 2 := hi
    have h : ∀ j < 2, romS0.D.has romLayout .vk j = false := by decide +kernel
    exact absurd ((h i hi).symm.trans hD) (by decide)
  · intro ro hro _
    cases hro
    exact ⟨A, rfl, hA⟩

/-- **The composed statement.** Reading guide:
    * Statement: take any EVM state `st` that has not halted, and an address `A` whose code is one
      byte followed by the 64 bytes of the payload. Run the Yul block printed for `romCode` with
      the one variable `vk` holding `A`, where precompiles answer as `P` and `gas()` reports any
      word. Every run ends returning the 32 bytes of the word 22, and there is a run.
    * Why 22: the payload's first byte is 2, and the arm of 2 stores 22. The check computed this at
      generation; the theorem says that the running code, which reads the byte from memory after
      `extcodecopy`, takes the same arm.
    * Hypotheses: `hh`, `hA` as above. Nothing is asked of memory: the block loads the key itself.
    * What it does not say: anything about a key contract with other code (then `hA` fails); the
      deployed contract checks the code's hash before the load (`Midfall.Ir.vkKeyPC`). -/
theorem romCode_holds (P : Precompiles) (funs : FunEnv (DG (ordinaryCalls P) ExternalGas.any))
    (st : EvmState) (A : U256) (hh : st.halted = none)
    (hA : (st.env.extCodeOf A).drop 1 = romBytes.toList) :
    (∃ V' st' o, Step (DG (ordinaryCalls P) ExternalGas.any) funs [("vk", A)] st
      (.stmt (.block (emitL romCode))) (.sres V' st' o) ∧
        st'.halted = some (.ret, Bytes.wordBytes 22)) ∧
    ∀ V' st' o, Step (DG (ordinaryCalls P) ExternalGas.any) funs [("vk", A)] st
      (.stmt (.block (emitL romCode))) (.sres V' st' o) →
        st'.halted = some (.ret, Bytes.wordBytes 22) := by
  -- Strategy: (1) the check's result; (2) the block's triple from `holds_block_any`; (3) the
  -- meaning returns 22, by evaluation; (4) `block_returns_iff` in both directions.
  obtain ⟨R, hR⟩ : ∃ R, checkL romC none romS0 0 romCode = .ok R := by
    have h := romCode_accepted
    cases hc : checkL romC none romS0 0 romCode with
    | ok R => exact ⟨R, rfl⟩
    | error e => rw [hc] at h; cases h
  have T := holds_block_any P romC romCode _ (isBlockOf_append romC.F romCode) romS0 R hR 0 rfl
    st.env funs _ _ st (romS0_inv st A hh hA)
  have hm : ∃ σ', semL romC st.env (Oracle.ordinary P) romCode [("vk", A)]
      (Store.ofMem romLayout st.memory) = .returned 22 σ' := ⟨_, rfl⟩
  have h := block_returns_iff T 22
  exact ⟨h.1.mp hm, h.2 hm⟩

/-! ### Memory safety with a read-only region -/

/-- **A block that loads the key and switches on it leaves a window alone.** Reading guide:
    * Statement: take any chain state in which the address in the verifier's immutable holds one
      byte and then the payload. Started there from the shell's variables, with anything in memory,
      the block never changes a byte of `[0x80, 0x100)`, and how it ends does not depend on those
      bytes.
    * Why it is here: it is the smallest case of `Statements.MemorySafe` for a contract with the
      embedded quotient program. The assumption on the chain state is needed: the check looked only
      at the arm that the payload selects, so nothing is known of a run on another payload.
    * Proof: `windowUntouched_of_check_kill`; the check is run from `Layout.entryD`. -/
theorem romCode_window :
    WindowUntouched
      (fun W => (W.extCodeOf (W.immutable Midfall.Spec.vkImmutableWord)).drop 1 = romBytes.toList)
      0x80 0x100 (emitL romCode) := by
  have hc : (checkL romC none
      { ns := ["vk", "shell_selector"], K := [], D := romLayout.entryD 0x80 0x100, clean := true,
        flags := [] } 0
      romCode).toOption.isSome = true := by decide +kernel
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hc
  have hR : checkL romC none
    { ns := ["vk", "shell_selector"], K := [], D := romLayout.entryD 0x80 0x100, clean := true,
      flags := [] } 0
      romCode = .ok R := by
    revert hR
    cases checkL romC none
      { ns := ["vk", "shell_selector"], K := [], D := romLayout.entryD 0x80 0x100, clean := true,
        flags := [] } 0
      romCode with
    | ok R' => intro h; cases h; rfl
    | error e => intro h; cases h
  refine windowUntouched_of_check_kill romC _ (fun W hW ro hr => ?_) (fun ro hr => ?_) romCode _
    (isBlockOf_append romC.F romCode) 0x80 0x100 R hR 0 rfl
    (footprint_ofRegions _ _ rfl 0x80 0x100 (by decide))
  · cases hr; exact hW
  · cases hr; rfl

end Midfall.Examples
