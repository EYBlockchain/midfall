import Midfall.Ir.PCode

/-!
# Midfall.Ir.Helpers: the Yul helper functions, as decorated values and as call instances

## Purpose
The helpers the deployed contract defines between `scalar_inv` and `squeeze_to` (lines 313–425
of `Halo2VerifierFee12345B8.sol`), each written once as a decorated helper definition (`PFn`:
what is printed, comments included), next to its call instance (`List ACode`: the body
annotated for one call site, what a helper call carries and the proofs read). The `rfl`
theorems say that dropping the decorations of the definition gives the instance, so the printed
body and the proved body cannot drift apart. Layer 2 (`Ir`) of SPEC §5.3.

The shorthands for annotated expressions and the contract's constants that the instances use
live here too, once; the examples (`Midfall.Examples`) use them.

## Main definitions
* `av`, `al`, `aadd`, `cio`: shorthands for annotated expressions and call frames.
* `bPHi`, `bPLo`, `frMod`, `mask128`: constants of the contract, as numbers.
* Call instances: `tiI` (`transcript_init`), `cwI i` (`common_word` at transcript word `i`),
  `rangeI` and `g1I i` (`common_uncompressed_g1` at word `i`), `siI s` (`scalar_inv`, its call
  at site `s`), `squeezeI` (`squeeze_to`).
* Decorated definitions: `scalarInvPF`, `transcriptInitPF`, `commonWordPF`, `g1PF` (with
  `rangeP`), `squeezePF`; `bar`, the banner rule.
* Helper-table entries: `siSig`, `g1Sig`, `sqSig tm`.

## Main statements
* `scalarInvPF_toACode`, `transcriptInitPF_toACode`, `commonWordPF_toACode`, `g1PF_toACode`,
  `squeezePF_toACode`: each definition's body, decorations dropped, is its call instance.

## Proof strategy
`rfl`: the instances are the erased bodies, term for term.

## Assumptions
None.

## References
SPEC §9 ("Text"), §5.3; PLAN §3 decision 42. Deployed contract lines 313–338 (`scalar_inv` and
the banner before it), 339–352 (`transcript_init`), 353–359 (`common_word`), 360–412
(`common_uncompressed_g1`), 414–425 (`squeeze_to`). The instances were transcribed in
`Midfall.Examples.Round3` and `Midfall.Examples.ExcC` (from prototype round 4a) and moved here.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-! ### Shorthands for annotated code -/

/-- A variable, as an annotated expression. -/
abbrev av (x : String) : AExpr := .var x
/-- A literal, as an annotated expression. -/
abbrev al (k : Nat) : AExpr := .lit k
/-- `add(a, b)`, as an annotated expression. -/
abbrev aadd (a b : AExpr) : AExpr := .op2 .add a b

/-- A call reading `inW` words at `inR[inI]` (address expression `inE`) and writing `outW` words
    at `outR[outI]` (address expression `outE`). -/
abbrev cio (A : Nat) (inE : AExpr) (inR : RegionName) (inI inW : Nat) (outE : AExpr)
    (outR : RegionName) (outI outW : Nat) : CallIO := ⟨A, inE, inR, inI, inW, outE, outR, outI,
        outW, none⟩

/-! ### Constants of the contract, as numbers -/

/-- `BLS_P_HI`: the high 128 bits of the BLS12-381 base field modulus `p`. -/
def bPHi : Nat := 0x1a0111ea397fe69a4b1ba7b6434bacd7
/-- `BLS_P_MINUS_ONE_LO`: the low 256 bits of `p - 1`. -/
def bPLo : Nat := 0x64774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa
/-- `FR_MODULUS`: the BLS12-381 scalar field modulus `r`. -/
def frMod : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
/-- The 128-bit mask `0xff…ff` (32 hex digits). -/
def mask128 : Nat := 0xffffffffffffffffffffffffffffffff

/-! ### Call instances -/

/-- `transcript_init`'s body: the transcript buffer starts at `tm` (`TRANSCRIPT_MPTR`'s value). No
    annotation is needed. -/
def tiI (tm : Nat) : List ACode := [.assign "buf_len" (al tm)]

/-- `common_word`'s body at a call site whose cursor is word `i` of the transcript. -/
def cwI (i : Nat) : List ACode :=
  [.store (av "buf_len") "tr" i (av "word"), .assign "ret" (aadd (av "buf_len") (al 32))]

/-- The range check of one coordinate: revert unless `hi ‖ lo < p`. -/
def rangeI (hi lo : String) : ACode :=
  .guard (.op1 .iszero (.op2 .or (.op2 .lt (av hi) (al bPHi))
    (.op2 .and (.op2 .eq (av hi) (al bPHi)) (.op1 .iszero (.op2 .gt (av lo) (al bPLo))))))

/-- `common_uncompressed_g1`'s body at a call site whose cursor is word `i` of the transcript:
    the `calldatacopy` writes `tr[i] … tr[i+3]`. -/
def g1I (i : Nat) : List ACode :=
  [.letE "x_hi_word" (.cd (av "cptr")),
   .letE "x_lo" (.cd (aadd (av "cptr") (al 0x20))),
   .letE "y_hi_word" (.cd (aadd (av "cptr") (al 0x40))),
   .letE "y_lo" (.cd (aadd (av "cptr") (al 0x60))),
   .guard (.op2 .shr (al 128) (av "x_hi_word")),
   .guard (.op2 .shr (al 128) (av "y_hi_word")),
   .letE "x_hi" (.op2 .and (av "x_hi_word") (al mask128)),
   .letE "y_hi" (.op2 .and (av "y_hi_word") (al mask128)),
   rangeI "x_hi" "x_lo",
   rangeI "y_hi" "y_lo",
   .copyCd (av "buf_len") "tr" i (av "cptr") 4,
   .assign "ret" (aadd (av "buf_len") (al 0x80))]

/-- `scalar_inv`'s body; its precompile call is site `s`. `A` is the address of its frame, region
    `fr` (Rust `scalar_inv_scratch_mptr`; the default is the deployed value). -/
def siI (s : Nat) (A : Nat := 0x2600) : List ACode :=
  [.guard (.op1 .iszero (av "x")),
   .letE "p" (al A),
   .store (aadd (av "p") (al 0x00)) "fr" 0 (al 0x20),
   .store (aadd (av "p") (al 0x20)) "fr" 1 (al 0x20),
   .store (aadd (av "p") (al 0x40)) "fr" 2 (al 0x20),
   .store (aadd (av "p") (al 0x60)) "fr" 3 (av "x"),
   .store (aadd (av "p") (al 0x80)) "fr" 4 (.op2 .sub (al frMod) (al 2)),
   .store (aadd (av "p") (al 0xa0)) "fr" 5 (al frMod),
   .callRevert s (cio 0x05 (av "p") "fr" 0 6 (av "p") "fr" 0 1),
   .assign "inv" (.load (av "p") "fr" 0)]

/-- `squeeze_to`'s body: the transcript buffer starts at `tm` (`TRANSCRIPT_MPTR`'s value) and the
    hash reads `tr[0] … tr[w-1]`; the challenge goes to `rc[ic]`. -/
def squeezeI (tm w : Nat) (rc : RegionName) (ic : Nat) : List ACode :=
  [.letE "h0" (.keccak (al tm) (.op2 .sub (av "buf_len") (al tm)) "tr" 0 w),
   .store (al tm) "tr" 0 (av "h0"),
   .letE "r" (al frMod),
   .store (av "mptr") rc ic (.op2 .mod (av "h0") (av "r")),
   .assign "ret" (aadd (al tm) (al 32))]

/-! ### Decorated definitions -/

/-- The banner rule of the main template (63 `=`). -/
def bar : String := "==============================================================="

/-- `scalar_inv`, with the banner of the helpers section before it (lines 313–338). Rust
    parameter: the scratch address `scratch` (`0x2600` in the deployed file); `s` is the site of
    its precompile call. -/
def scalarInvPF (scratch s : Nat) : PFn where
  pre := [c' bar, c' "Helpers: modexp, transcript, EIP-2537 calls", c' bar, .blank,
          .shifted 4 "Inverse of a Fr scalar via modexp(x, r-2, r). The verifier",
          c' "calls this only after transcript absorption is complete, so it",
          c' "reuses the dead transcript buffer just below VK_MPTR instead of",
          c' "a fixed post-VK address that can collide with live PCS scratch",
          c' "when the VK payload becomes smaller."]
  name := "scalar_inv"
  params := ["x"]
  rets := ["inv"]
  body :=
    [.pre [c' "Zero has no multiplicative inverse in Fr; callers rely on a",
           c' "revert here rather than a bogus modexp result."]
       (.ifNZ (.op1 .iszero (pv "x")) [.revert0] true),
     .letE "p" (ph scratch),
     .pre [c' "EIP-198 modexp frame:",
           c' "  [base_len, exp_len, mod_len, base, exponent, modulus]"]
       (.post 8 "base len" (.store (padd (pv "p") (ph 0x00)) "fr" 0 (ph 0x20))),
     .post 8 "exp len" (.store (padd (pv "p") (ph 0x20)) "fr" 1 (ph 0x20)),
     .post 8 "mod len" (.store (padd (pv "p") (ph 0x40)) "fr" 2 (ph 0x20)),
     .store (padd (pv "p") (ph 0x60)) "fr" 3 (pv "x"),
     .store (padd (pv "p") (ph 0x80)) "fr" 4 (.op2 .sub (pn "FR_MODULUS" frMod) (pd 2)),
     .store (padd (pv "p") (ph 0xa0)) "fr" 5 (pn "FR_MODULUS" frMod),
     .callRevert s { addr := 0x05, inE := pv "p", inR := "fr", inI := 0, inW := 6,
                     outE := pv "p", outR := "fr", outI := 0, outW := 1 },
     .assign "inv" (.load (pv "p") "fr" 0)]

/-- `scalar_inv`'s printed body erases to `siI`. -/
theorem scalarInvPF_toACode (A s : Nat) : toACodeL (scalarInvPF A s).body = siI s A := rfl

/-- `transcript_init`, with the section comment before it (lines 339–352); `tm` is
    `TRANSCRIPT_MPTR`'s value. -/
def transcriptInitPF (tm : Nat) : PFn where
  pre := [.blank, c' "---------- Streaming Keccak256 transcript helpers ----------", c' "",
          c' "The transcript buffer lives at",
          c' "memory[TRANSCRIPT_MPTR..buf_len). On verifier entry it starts",
          c' "empty. Each common(input) appends raw bytes. squeeze_*(buf_len)",
          c' "computes one Keccak digest, reseeds the buffer with that",
          c' "32-byte digest, and samples a Fq element as",
          c' "uint256(digest_be) mod r.", .blank]
  name := "transcript_init"
  params := []
  rets := ["buf_len"]
  body := [.pre [c' "Empty transcript buffer starts exactly at TRANSCRIPT_MPTR."]
    (.assign "buf_len" (pn "TRANSCRIPT_MPTR" tm))]

/-- `transcript_init` erases to `tiI`. -/
theorem transcriptInitPF_toACode (tm : Nat) : toACodeL (transcriptInitPF tm).body = tiI tm := rfl

/-- `common_word` at transcript word `i` (lines 353–359). -/
def commonWordPF (i : Nat) : PFn where
  pre := [.blank, c' "Append one 32-byte big-endian field/transcript word at the",
          c' "current end of the transcript buffer."]
  name := "common_word"
  params := ["buf_len", "word"]
  rets := ["ret"]
  body := [.store (pv "buf_len") "tr" i (pv "word"), .assign "ret" (padd (pv "buf_len") (pd 32))]

/-- `common_word` erases to `cwI`. -/
theorem commonWordPF_toACode (i : Nat) : toACodeL (commonWordPF i).body = cwI i := rfl

/-- The range check of one coordinate, as printed (an `if` on several lines). -/
def rangeP (hi lo : String) : PCode :=
  .ifNZ (.op1 .iszero (.op2 .or (.op2 .lt (pv hi) (pn "BLS_P_HI" bPHi))
    (.op2 .and (.op2 .eq (pv hi) (pn "BLS_P_HI" bPHi))
      (.op1 .iszero (.op2 .gt (pv lo) (pn "BLS_P_MINUS_ONE_LO" bPLo)))))) [.revert0] false

/-- `common_uncompressed_g1` at transcript word `i`, with its long comment (lines 360–412). -/
def g1PF (i : Nat) : PFn where
  pre := [.blank, c' "Absorb a BLS12-381 G1 point in EIP-2537 padded",
    c' "uncompressed form (4 calldata words = 128 bytes:",
    c' "x_hi || x_lo || y_hi || y_lo, each coord = 16 zero",
    c' "pad bytes + 48 big-endian field bytes) into the",
    c' "transcript buffer at `buf_len`.", c' "",
    c' "Matches the patched `Hashable<Keccak256> for",
    c' "midnight_curves::G1Projective::to_input` in",
    c' "midnight-proofs, which now emits the same 128-byte form",
    c' "(`midfall/proofs/src/transcript/implementors.rs`). The",
    c' "previous emitter hashed the 48-byte ZCash compressed",
    c' "encoding instead and ran a 384-bit `lex(y) > lex(p − y)`",
    c' "ladder + identity flag fixup to derive the sign bit on",
    c' "the fly; switching to the uncompressed form drops that",
    c' "ladder entirely.", c' "",
    c' "Canonicality: reject non-zero bytes in the top 16 bytes",
    c' "of each `_hi` calldata word and reject coordinates",
    c' "outside Fp. Normalizing those bytes before hashing would",
    c' "make multiple calldata encodings share one transcript.", c' "",
    c' "This helper does not run an independent curve/subgroup",
    c' "check. Instead, ProtocolPlan::validate rejects generated",
    c' "plans where an absorbed proof commitment would not later be",
    c' "consumed by an EIP-2537 G1MSM or pairing path, and those",
    c' "precompiles perform the curve/subgroup validation.", c' "",
    c' "The point's uncompressed form remains in calldata; the",
    c' "call site is responsible for `calldatacopy`-ing it into",
    c' "memory afterwards if it needs the on-curve coordinates."]
  name := "common_uncompressed_g1"
  params := ["buf_len", "cptr"]
  rets := ["ret"]
  body :=
    [.letE "x_hi_word" (.cd (pv "cptr")),
     .letE "x_lo" (.cd (padd (pv "cptr") (ph 0x20))),
     .letE "y_hi_word" (.cd (padd (pv "cptr") (ph 0x40))),
     .letE "y_lo" (.cd (padd (pv "cptr") (ph 0x60))),
     .ifNZ (.op2 .shr (pd 128) (pv "x_hi_word")) [.revert0] true,
     .ifNZ (.op2 .shr (pd 128) (pv "y_hi_word")) [.revert0] true,
     .pre [.blank] (.letE "x_hi" (.op2 .and (pv "x_hi_word") (ph mask128))),
     .letE "y_hi" (.op2 .and (pv "y_hi_word") (ph mask128)),
     rangeP "x_hi" "x_lo",
     rangeP "y_hi" "y_lo",
     .pre [.blank, c' "Memcpy the 4 calldata words (128 bytes) verbatim",
           c' "into the keccak buffer."]
       (.copyCd (pv "buf_len") "tr" i (pv "cptr") 4 .hexEven),
     .assign "ret" (padd (pv "buf_len") (ph 0x80))]

/-- `common_uncompressed_g1` erases to `g1I`. -/
theorem g1PF_toACode (i : Nat) : toACodeL (g1PF i).body = g1I i := rfl

/-- `squeeze_to`, with its comment (lines 414–425). No Rust parameter: `tm` is
    `TRANSCRIPT_MPTR`'s value, `w` the words hashed, `rc[ic]` where the challenge goes. -/
def squeezePF (tm w : Nat) (rc : RegionName) (ic : Nat) : PFn where
  pre := [c' "One Keccak finalization + reseed. Returns the new buffer",
          c' "cursor (= TRANSCRIPT_MPTR + 32) and stores the squeezed Fq at",
          c' "`mptr`."]
  name := "squeeze_to"
  params := ["buf_len", "mptr"]
  rets := ["ret"]
  body :=
    [.letE "h0" (.keccak (pn "TRANSCRIPT_MPTR" tm)
        (.op2 .sub (pv "buf_len") (pn "TRANSCRIPT_MPTR" tm)) "tr" 0 w),
     .pre [c' "Reseed: write the 32-byte digest at start of buffer."]
       (.store (pn "TRANSCRIPT_MPTR" tm) "tr" 0 (pv "h0")),
     .letE "r" (pn "FR_MODULUS" frMod),
     .pre [c' "Sample Fq as uint256(keccak_digest_be) mod r."]
       (.store (pv "mptr") rc ic (.op2 .mod (pv "h0") (pv "r"))),
     .assign "ret" (padd (pn "TRANSCRIPT_MPTR" tm) (pd 32))]

/-- `squeeze_to` erases to `squeezeI`. -/
theorem squeezePF_toACode (tm w : Nat) (rc : RegionName) (ic : Nat) :
    toACodeL (squeezePF tm w rc ic).body = squeezeI tm w rc ic := rfl

/-! ### Helper-table entries

The entry each printed helper contributes to a helper table (`PFn.sig`).
A block's triple is proved in the smallest table that has its helpers (PLAN §3,
decision 44) and its meaning takes the entry as a lookup hypothesis, so the entries are named
once, here, for the coverage and the algebra proofs alike. -/

/-- `scalar_inv`'s entry, `A` being the address of its frame. -/
abbrev siSig (A : Nat := 0x2600) : String × FnSig := PFn.sig (scalarInvPF A 0)

/-- `common_uncompressed_g1`'s entry. -/
abbrev g1Sig : String × FnSig := PFn.sig (g1PF 0)

/-- `squeeze_to`'s entry, `tm` being `TRANSCRIPT_MPTR`'s value (the other parameters of
    `squeezePF` are annotations, which the entry's printed body does not show). -/
abbrev sqSig (tm : Nat) : String × FnSig := PFn.sig (squeezePF tm 0 "ch" 0)

/-- **A guarded flag call**: `if x { x := staticcall(…)  x := and(x, eq(returndatasize(), n)) }` at
    call site `s`. If an earlier step failed (`x = 0`), the call is skipped and `x` stays 0. -/
def flagCallIfPC (x : String) (s : Nat) (io : PCallIO) (t : List Trivia := []) : PCode :=
  .ifNZ (pv x) [.pre t (.callFlag s x io)] false

end Midfall.Ir
