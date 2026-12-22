import Midfall.Ir.Blocks.Pairing
import Midfall.Ir.Names

/-!
# Midfall.Ir.Blocks.Accumulator: decoding the public accumulator

## Purpose
The helpers that read the two points of the recursive accumulator from the public inputs, check
them, and store them for the final pairing; and the two variables declared after the helpers. Each
helper is written once as a decorated definition (`PFn`), printed and checked. They call each other,
so the instance of one contains the instances of those it calls. Layer 2 (`Ir`) of SPEC §5.3.

## What they compute
Write `p` for the base field's modulus, `β` for the number of bits of a limb (56), `n` for the
number of limbs of a coordinate (7), and `q = ⌈n/4⌉` (2) for the words of one. The public inputs
hold the number `v = (c - 1) mod p` for a coordinate `c`, as `n` limbs of `β` bits, four to a word,
the lowest first.

| Helper | Result |
| --- | --- |
| `load_acc_coord_shifted` | `v` as `hi · 2²⁵⁶ + lo` |
| `is_bls_p_minus_one` | 1 if `v = p - 1` |
| `check_acc_coord_packing` | 1 if each word is below `2^(β · limbs in it)` |
| `load_acc_coord` | `c = (v + 1) mod p` as `hi, lo`; `ok` if the packing is right and `v < p` |
| `load_acc_point` | the point's four words at `dst`; `ok` if both coordinates are and the point is
  not `(0, 0)` |
| `validate_public_accumulator` | the two points at `ACC_LHS_MPTR`, `ACC_RHS_MPTR` |

The last one also sends each point through a multi-scalar multiplication (precompile `0x0c`), which
rejects a point off the curve or outside the subgroup. It returns a flag; the caller tests it
(`Midfall.Ir.accPrecheckPC`).

## The two encodings
Rust has two (`AccumulatorEncodingKind`, `src/api.rs:59-73`), and the template a branch for each.

* **Point pair** (the deployed contract): a point is `2 q` words. The point `(0, 0)`, EIP-2537's
  code for the identity, is rejected. The multiplications have the scalar 1.
* **Point and scalar** (the recursion example): a point is `2 q` words and a flag, 1 for the
  identity; a scalar follows each point. After the right side's there may be a *tail*: one scalar
  for each fixed base of the inner verifying key, whose products are added to the right point.

| Slot | Use | Meaning |
| --- | --- | --- |
| `data[ACC_LHS_MPTR …]`, 4 words | written, read, written by the call | the left point; then its
  multiple |
| `data[ACC_RHS_MPTR …]`, 4 words | written, read, written by the call | the right point; then the
  sum |
| `inv[a … a+4]` (from `acc_scratch`) | written, read | the pair (point, scalar) of the left call,
  then of the right one |
| `inv[a+5(t+1) … a+5(t+1)+4]`, `t < T` | written, read | the pairs of the tail |

The scratch is named `inv`: in the deployed contract it starts where that region does
(`acc_scratch = 0xa1e0 = BATCH_INV_SCRATCH_MPTR`), and `msm` starts later. For small circuits the
generator puts it higher, at `0x7000` (`max(after_comms, 0x7000)`, `layout/memory.rs:821-822`). So
`a = (acc_scratch - BATCH_INV_SCRATCH_MPTR) / 32`: 0 in the deployed contract.

## Main definitions
* `AccKind`: the two encodings. `AccPlan`: the values the validator is generated from.
* `accShiftedPF`, `accIsPm1PF`, `accPackingPF`, `accCoordPF`, `accPointPF`, `accValidatePF`: the
  helpers.
* `accHelpersPF`: the helpers a contract prints, in order, with or without an accumulator.
* `accValidateI`: the instance for the call site `accPrecheckPC`.
* `rAndSuccessPC`, `keyGap`: `let r`, `let success`, and the lines around them.

## Main statements
* `accValidatePF_sig`: the validator's helper-table entry does not depend on the call number.

## Proof strategy
Split the printed body where lists are joined; each part with a call number then computes (`rfl`).

## Assumptions
None. What the check does not accept:

**Two limits of the check**, both in the point-and-scalar encoding only.
* *The tail.* With a tail (`fixedBases` not empty) the check refuses the code. A zero scalar's pair
  is skipped, so the address of every pair after the first depends on the public inputs; so does the
  length of the last call. The check needs both at generation. The annotations are those of the case
  where no scalar is 0.
* *The flag.* `load_acc_point` writes the point under `if is_id` and under `if iszero(is_id)`. The
  check joins each `if` with the path around it and does not see that one of the two runs. So it
  accepts the code only from a state in which the point's words are meaningful already, that is, in
  which no other region has been written over them. The state at the start of the main block is one
  (`Midfall.Ir.Layout.entryD` leaves out the key's words and those below the layout, not `data`'s),
  and the key's load, the only write before, misses them.

Not covered: the branch with a tail and no carried scalars (template lines 372–376). It uses a
variable that is not declared, and the generator excludes the combination (`src/api.rs:201-211`;
`docs/generator-inventory.md`, H4). A plan with `kind = .pointPair` and a tail prints no tail. The
helpers of the diagnostic options `trace` and `gas_checkpoints`, which stand between the validator
and `let r`, are not covered either.

## References
Template `proofs/solidity-verifier/templates/partials/verifier/AccumulatorHelpers.yul` (whole file)
and `templates/contracts/Halo2Verifier.sol:102-111`; constants `src/lowering/layout/mod.rs:128-144`;
the encodings `src/api.rs:45-240`; the tail's bases `src/lowering/artifacts.rs:143-189`. Deployed
contract lines 549–809. What the words mean, and Rust's side of it: `docs/accumulator-study.md`.
SPEC §2.3 (the accumulator's verdict), §9 ("Text").
-/
set_option autoImplicit false

namespace Midfall.Ir

/-! ### The plan -/

/-- The encoding of the accumulator in the public inputs (Rust `AccumulatorEncodingKind`,
    `src/api.rs:59-73`). -/
inductive AccKind
  /-- A point, a flag for the identity and a scalar for each side, then the tail. -/
  | pointAndScalar
  /-- Two points, neither the identity; no flag, no scalar, no tail. -/
  | pointPair
  deriving DecidableEq, Repr

/-- Limbs in one public input: Rust `LIMBS_PER_WORD` (`layout/mod.rs:138-139`). The template prints
    it as a number. -/
def limbsPerWord : Nat := 4

/-- The words of one coordinate of `n` limbs, `⌈n/4⌉`. -/
def coordWords (n : Nat) : Nat := (n + (limbsPerWord - 1)) / limbsPerWord

/-- **What `validate_public_accumulator` is generated from.** -/
structure AccPlan where
  /-- Rust `acc_encoding.kind` (`src/api.rs:53`): decides `expected_acc_has_carried_scalars` and
      `expected_acc_non_identity_points` (`render/models.rs:537`, `:546`). -/
  kind : AccKind
  /-- Rust `expected_acc_offset` (`render/models.rs:525`): the index of the first public input of
      the accumulator. -/
  offset : Nat
  /-- Rust `expected_num_acc_limbs` (`render/models.rs:526`): the limbs of a coordinate. -/
  limbs : Nat
  /-- Rust `expected_num_acc_limb_bits` (`render/models.rs:527`): the bits of a limb. -/
  limbBits : Nat
  /-- Rust `acc_fixed_bases` (`render/models.rs:554`): for each scalar of the tail, the address of
      its base in the key's payload, and whether the scalar is negated. -/
  fixedBases : List (Nat × Bool)
  /-- Rust `memory.acc_msm_scratch` (`layout/memory.rs:497`): the input of the two
      multiplications. -/
  scratchPtr : Nat
  /-- Rust `memory.batch_invert_scratch_mptr` (`layout/memory.rs:488`): the address of `inv[0]`. -/
  invMptr : Nat
  /-- Rust `instance_cptr` (`render/models.rs:460`): `INSTANCE_CPTR`. -/
  instanceCptr : Nat
  /-- Rust `memory.vk_mptr` (`layout/memory.rs:435`): `VK_MPTR`, the address of `vk[0]`. -/
  vkMptr : Nat
  /-- Rust `challenge_mptr` (`render/models.rs:446`): `CHALLENGE_MPTR`, the address of `data[0]`. -/
  challengeMptr : Nat
  /-- Rust `theta_mptr` (`render/models.rs:447`): `THETA_MPTR`. -/
  thetaMptr : Nat
  deriving Repr

/-! ### Decoding a coordinate -/

/-- The comment before the decoders (template lines 1–34); the first line is shifted by the include
    tag's four spaces. -/
def accDecodeNote (kind : AccKind) : List Trivia :=
  [.blank, .shifted 4 "---------- IVC accumulator public-input decoding ----------", c' ""] ++
  (match kind with
    | .pointPair =>
      [c' "The Moonlight wrap circuit constrains both accumulator points to",
       c' "be non-identity and exposes each one as its x and y coordinates,",
       c' "each through `AssignedField::as_public_input`: seven radix-2^56",
       c' "limbs of (coord - 1) are packed four-at-a-time into native field",
       c' "elements. There is no identity-flag word. Rebuild EIP-2537",
       c' "padded (x_hi, x_lo, y_hi, y_lo) words from that encoding."]
    | .pointAndScalar =>
      [c' "`AssignedForeignPoint<BLS12-381>` exposes each base-field coordinate",
       c' "through `AssignedField::as_public_input`: seven radix-2^56 limbs of",
       c' "(coord - 1) are packed four-at-a-time into native field elements.",
       c' "The point's identity flag follows the y coordinate as its own",
       c' "public-input word. Rebuild EIP-2537 padded",
       c' "(x_hi, x_lo, y_hi, y_lo) words from that encoding."]) ++
  [c' "", c' "Public-input layout for one coordinate:",
   c' "  word 0: limb_0 | limb_1 << bits | ... up to limbs_per_word",
   c' "  word 1: next limbs, if any", c' "",
   c' "Public-input layout for one point:",
   c' (match kind with
    | .pointPair => "  x coordinate words, y coordinate words"
    | .pointAndScalar => "  x coordinate words, y coordinate words, identity flag word"),
   c' "", c' "The limbs are little-endian in the represented integer even",
   c' "though calldata words are loaded as big 256-bit values. The loop",
   c' "below extracts each limb by shifting inside the packed word and",
   c' "reconstructs the full coordinate into the two-word EIP-2537",
   c' "representation expected by the BLS12-381 precompiles."]

/-- **`load_acc_coord_shifted`** (template lines 35–64): `hi · 2²⁵⁶ + lo` is the sum of the limbs
    `limb_i · 2^(β i)`. `n` is the number of limbs, the loop's count. Limb `i` is in word `i / 4`;
    one that crosses bit 256 is split. No memory is touched. -/
def accShiftedPF (kind : AccKind) (n : Nat) : PFn where
  pre := accDecodeNote kind
  name := "load_acc_coord_shifted"
  params := ["src", "bits", "n", "base", "limbs_per_word"]
  rets := ["hi", "lo"]
  body :=
    [.pre [c' "Mask for one radix limb, e.g. 2^56 - 1 for the current",
           c' "BLS12-381 self-emulation parameters."]
       (.letE "mask" (.op2 .sub (pv "base") (pd 1))),
     .forN n [.letE "i" (pd 0)] (.op2 .lt (pv "i") (pv "n"))
       (fun _ => [.assign "i" (padd (pv "i") (pd 1))])
       (fun _ =>
        [.pre [c' "Limb words are little-endian packed inside each Fr", c' "public input."]
           (.letE "packed" (.cd (padd (pv "src")
             (.op2 .mul (.op2 .div (pv "i") (pv "limbs_per_word")) (ph 0x20))))),
         .pre [c' "Select limb i from its packed field word. The mod/div",
               c' "pair maps a limb index to an intra-word limb slot and",
               c' "the calldata word containing it."]
           (.letE "limb" (.op2 .and
             (.op2 .shr (.op2 .mul (.op2 .mod (pv "i") (pv "limbs_per_word")) (pv "bits"))
               (pv "packed")) (pv "mask"))),
         .pre [.blank] (.letE "shift" (.op2 .mul (pv "i") (pv "bits"))),
         .pre [c' "Split the reconstructed 384-bit coordinate into the",
               c' "EIP-2537 high/low words expected by the precompiles."]
           (.ifNZ (.op2 .lt (pv "shift") (pd 256))
             [.assign "lo" (padd (pv "lo") (.op2 .shl (pv "shift") (pv "limb"))),
              .ifNZ (.op2 .gt (padd (pv "shift") (pv "bits")) (pd 256))
                [.pre [c' "A limb can straddle the 256-bit low/high split.",
                       c' "Move the overflow bits into hi."]
                   (.assign "hi" (padd (pv "hi")
                     (.op2 .shr (.op2 .sub (pd 256) (pv "shift")) (pv "limb"))))] false] false),
         .ifNZ (.op1 .iszero (.op2 .lt (pv "shift") (pd 256)))
           [.pre [c' "Once shift >= 256 the whole limb belongs to hi."]
              (.assign "hi" (padd (pv "hi")
                (.op2 .shl (.op2 .sub (pv "shift") (pd 256)) (pv "limb"))))] false]) .line]

/-- **`is_bls_p_minus_one`** (template lines 66–70): whether `hi, lo` is `p - 1`. The low word of
    `p - 1` is `BLS_P_MINUS_ONE_LO`; its high word is `p`'s. -/
def accIsPm1PF : PFn where
  pre := [.blank, c' "The shifted coordinate codec represents zero as p-1 before the",
          c' "final +1 below, so keep this sentinel explicit."]
  name := "is_bls_p_minus_one"
  params := ["hi", "lo"]
  rets := ["yes"]
  body := [.assign "yes" (.op2 .and (.op2 .eq (pv "hi") (pn "BLS_P_HI" bPHi))
    (.op2 .eq (pv "lo") (pn "BLS_P_MINUS_ONE_LO" bPLo)))]

/-- **`check_acc_coord_packing`** (template lines 72–96): each of the `w` words of a coordinate has
    no bit above its limbs. `w` is the loop's count, `coordWords n`. -/
def accPackingPF (w : Nat) : PFn where
  pre := [.blank, c' "Reject unused high bits in the packed public-input words. This",
          c' "makes each accumulator point encoding canonical before it reaches",
          c' "the precompile-based curve/subgroup validation."]
  name := "check_acc_coord_packing"
  params := ["src", "bits", "n", "limbs_per_word"]
  rets := ["ok"]
  body :=
    [.assign "ok" (pd 1),
     .pre [c' "Number of packed native-field public-input words occupied by", c' "one coordinate."]
       (.letE "coord_words" (.op2 .div
         (padd (pv "n") (.op2 .sub (pv "limbs_per_word") (pd 1))) (pv "limbs_per_word"))),
     .forN w [.letE "word_idx" (pd 0)] (.op2 .lt (pv "word_idx") (pv "coord_words"))
       (fun _ => [.assign "word_idx" (padd (pv "word_idx") (pd 1))])
       (fun _ =>
        [.pre [c' "The final word may contain fewer than limbs_per_word",
               c' "limbs. Any unused high bits must be zero, otherwise the",
               c' "same coordinate would have multiple calldata encodings."]
           (.letE "remaining" (.op2 .sub (pv "n")
             (.op2 .mul (pv "word_idx") (pv "limbs_per_word")))),
         .letE "limbs_in_word" (pv "limbs_per_word"),
         .ifNZ (.op2 .lt (pv "remaining") (pv "limbs_per_word"))
           [.assign "limbs_in_word" (pv "remaining")] false,
         .letE "used_bits" (.op2 .mul (pv "limbs_in_word") (pv "bits")),
         .ifNZ (.op2 .lt (pv "used_bits") (pd 256))
           [.pre [c' "shl(used_bits, 1) == 2^used_bits. The packed word",
                  c' "must be strictly less than that bound."]
              (.assign "ok" (.op2 .and (pv "ok") (.op2 .lt
                (.cd (padd (pv "src") (.op2 .mul (pv "word_idx") (ph 0x20))))
                (.op2 .shl (pv "used_bits") (pd 1)))))] false]) .line]

/-- **`load_acc_coord`** (template lines 98–127): the packing
    check, the number `v`, `v ≤ p - 1`, and the coordinate `v + 1`, or 0 when `v = p - 1`. `n` is
    the number of limbs. -/
def accCoordPF (kind : AccKind) (n : Nat) : PFn where
  pre := [.blank, c' "Decode one shifted coordinate of a non-identity point."]
  name := "load_acc_coord"
  params := ["src", "bits", "n", "base", "limbs_per_word"]
  rets := ["ok", "hi", "lo"]
  body :=
    let pHi := pn "BLS_P_HI" bPHi
    [.call false ["ok"] "check_acc_coord_packing"
       [pv "src", pv "bits", pv "n", pv "limbs_per_word"]
       (toACodeL (accPackingPF (coordWords n)).body),
     .call false ["hi", "lo"] "load_acc_coord_shifted"
       [pv "src", pv "bits", pv "n", pv "base", pv "limbs_per_word"]
       (toACodeL (accShiftedPF kind n).body),
     .assign "ok" (.brk (.op2 .and (pv "ok")
       (.note ["Coordinate must be in the BLS12-381 base field, i.e.",
               "<= p - 1 in split hi/lo form."]
         (.op2 .or (.op2 .lt (pv "hi") pHi) (.op2 .and (.op2 .eq (pv "hi") pHi)
           (.op1 .iszero (.op2 .gt (pv "lo") (pn "BLS_P_MINUS_ONE_LO" bPLo)))))))),
     .pre [.blank] (.call true ["was_p_minus_one"] "is_bls_p_minus_one" [pv "hi", pv "lo"]
       (toACodeL accIsPm1PF.body)),
     .ifNZ (pv "was_p_minus_one")
       [.pre [c' "Shifted encoding maps p-1 back to zero."] (.assign "hi" (pd 0)),
        .assign "lo" (pd 0)] false,
     .ifNZ (.op1 .iszero (pv "was_p_minus_one"))
       [.pre [c' "All other coordinates are encoded as coord - 1, so add",
              c' "one back with carry into the high word."]
          (.letE "next_lo" (padd (pv "lo") (pd 1))),
        .assign "hi" (padd (pv "hi") (.op2 .lt (pv "next_lo") (pv "lo"))),
        .assign "lo" (pv "next_lo")] false,
     .pre [.blank, c' "EIP-2537 pads each 48-byte Fp coordinate to 64 bytes,",
           c' "so the high word must fit in its low 128 bits.",
           c' "This also catches impossible reconstructions above 384 bits."]
       (.assign "ok" (.op2 .and (pv "ok") (.op2 .lt (pv "hi") (.op2 .shl (pd 128) (pd 1)))))]

/-! ### Decoding a point -/

/-- The two coordinates, their joint check, and the stores, for a point at `data[i …]`. Printed by
    both variants of `load_acc_point` (template lines 141–159 and 188–209), with other comments
    (`t`) and another formula for `ok` (`ok2`). -/
def accPointCorePC (kind : AccKind) (n i : Nat) (ok2 : PExpr) (t : List Trivia) : List PCode :=
  let inst := toACodeL (accCoordPF kind n).body
  let rest := [pv "bits", pv "n", pv "base", pv "limbs_per_word"]
  [.call true ["x_ok", "x_hi", "x_lo"] "load_acc_coord" (pv "src" :: rest) inst,
   .brkRhs (.call true ["y_ok", "y_hi", "y_lo"] "load_acc_coord"
     (padd (pv "src") (.op2 .mul (pv "coord_words") (ph 0x20)) :: rest) inst),
   .assign "ok" ok2,
   .pre t (.letE "decoded_zero" (.op1 .iszero (.op2 .or (.op2 .or (pv "x_hi") (pv "x_lo"))
     (.op2 .or (pv "y_hi") (pv "y_lo"))))),
   .assign "ok" (.op2 .and (pv "ok") (.op1 .iszero (pv "decoded_zero"))),
   .pre [c' "Store the affine point in the exact precompile input",
         c' "layout: x_hi, x_lo, y_hi, y_lo."]
     (.store (pv "dst") "data" i (pv "x_hi")),
   .store (padd (pv "dst") (ph 0x20)) "data" (i + 1) (pv "x_lo"),
   .store (padd (pv "dst") (ph 0x40)) "data" (i + 2) (pv "y_hi"),
   .store (padd (pv "dst") (ph 0x60)) "data" (i + 3) (pv "y_lo")]

/-- The two lines both variants start with. -/
def accPointWordsPC (t : List Trivia) : List PCode :=
  [.pre t (.letE "limbs_per_word" (pd limbsPerWord)),
   .letE "coord_words" (.op2 .div (padd (pv "n") (.op2 .sub (pv "limbs_per_word") (pd 1)))
     (pv "limbs_per_word"))]

/-- **`load_acc_point`** (template lines 129–212), annotated for a point of `n` limbs per coordinate
    stored at `data[i …]`. For a point pair it returns `ok` alone. For a point and scalar it reads
    the flag first and also returns it: with the flag 1 the point is the identity, four zero words,
    and its coordinate words are not looked at. -/
def accPointPF (kind : AccKind) (n i : Nat) : PFn :=
  match kind with
  | .pointPair =>
    { pre := [.blank, c' "Decode a public accumulator point into an EIP-2537 4-word G1",
              c' "slot. This layout has no identity flag: the circuit constrains",
              c' "the point to be non-identity, so both coordinates are always",
              c' "decoded and the EIP-2537 infinity encoding is rejected. Points",
              c' "are curve/subgroup checked later by routing them through G1MSM."]
      name := "load_acc_point"
      params := ["dst", "src", "bits", "n", "base"]
      rets := ["ok"]
      body :=
        accPointWordsPC [c' "x and y occupy coord_words packed public-input words each."] ++
        accPointCorePC kind n i (.op2 .and (pv "x_ok") (pv "y_ok"))
          [c' "The coordinate codec maps encoded p-1 to decoded zero.",
           c' "EIP-2537 reserves affine (0,0) for the point at infinity,",
           c' "which the circuit never exposes here, so reject it rather",
           c' "than let G1MSM accept it as the identity."] }
  | .pointAndScalar =>
    { pre := [.blank, c' "Decode a public accumulator point into an EIP-2537 4-word G1",
              c' "slot. Non-identity points are curve/subgroup checked later by",
              c' "routing them through G1MSM."]
      name := "load_acc_point"
      params := ["dst", "src", "bits", "n", "base"]
      rets := ["ok", "is_id"]
      body :=
        accPointWordsPC [c' "x and y occupy coord_words packed public-input words each;",
                         c' "the identity flag word immediately follows y."] ++
        [.letE "flag" (.cd (padd (pv "src")
           (.op2 .mul (.op2 .mul (pd 2) (pv "coord_words")) (ph 0x20)))),
         .pre [c' "The circuit constrains the flag as a bit. Anything else is a",
               c' "malformed public input rather than a non-identity point."]
           (.assign "ok" (.op2 .lt (pv "flag") (pd 2))),
         .assign "is_id" (.op2 .eq (pv "flag") (pd 1)),
         .pre [.blank] (.ifNZ (pv "is_id")
           [.pre [c' "When the flag is set the circuit leaves x and y",
                  c' "unconstrained (\"can be anything\"), so they carry no",
                  c' "meaning and must not be decoded or range-checked here.",
                  c' "The proof itself still binds whatever words were",
                  c' "supplied. EIP-2537 encodes G1 identity as four zero",
                  c' "words: x_hi = x_lo = y_hi = y_lo = 0."]
              (.store (pv "dst") "data" i (pd 0)),
            .store (padd (pv "dst") (ph 0x20)) "data" (i + 1) (pd 0),
            .store (padd (pv "dst") (ph 0x40)) "data" (i + 2) (pd 0),
            .store (padd (pv "dst") (ph 0x60)) "data" (i + 3) (pd 0)] false),
         .ifNZ (.op1 .iszero (pv "is_id"))
           (accPointCorePC kind n i
             (.op2 .and (pv "ok") (.op2 .and (pv "x_ok") (pv "y_ok")))
             [c' "The coordinate codec maps encoded p-1 to decoded",
              c' "zero. EIP-2537 reserves affine (0,0) for the point at",
              c' "infinity, so a decoded infinity is only valid when the",
              c' "identity flag word is set."]) false] }

/-! ### The validator -/

namespace AccPlan

variable (P : AccPlan)

/-- The left point's slot. -/
def lhs : G1Slot := accLhsSlot P.challengeMptr P.thetaMptr

/-- The right point's slot. -/
def rhs : G1Slot := accRhsSlot P.challengeMptr P.thetaMptr

/-- The index in `inv` of the scratch's first word. -/
def scratchIx : Nat := (P.scratchPtr - P.invMptr) / 32

/-- The tail that is printed: none for a point pair, where the generator allows none
    (`src/api.rs:201-211`). -/
def tail : List (Nat × Bool) := match P.kind with
  | .pointPair => []
  | .pointAndScalar => P.fixedBases

end AccPlan

/-- `let [ok, is_id] := load_acc_point(slot, src, bits, n, limb_base)` for one side (`lhs` or
    `rhs`), and `out := and(out, ok)`. The flag is returned only in the point-and-scalar
    encoding. -/
def accLoadPC (P : AccPlan) (side : String) (slot : G1Slot) (src : String) : List PCode :=
  let rets := match P.kind with
    | .pointPair => [side ++ "_ok"]
    | .pointAndScalar => [side ++ "_ok", side ++ "_is_id"]
  [.call true rets "load_acc_point"
     [slot.e, pv src, pv "bits", pv "n", pv "limb_base"]
     (toACodeL (accPointPF P.kind P.limbs slot.ix).body),
   .assign "out" (.op2 .and (pv "out") (pv (side ++ "_ok")))]

/-- The first part of the validator (template lines 228–264): the sizes, the pointers, and the left
    point. -/
def accSetupPC (P : AccPlan) : List PCode :=
  [.assign "out" (pv "success"),
   .letE "bits" (pd P.limbBits),
   .letE "n" (pd P.limbs),
   .pre [c' "The BLS12-381 self-emulation currently exposes Fp",
         c' "coordinates as 7 radix-2^56 limbs."]
     (.letE "limb_base" (.op2 .shl (pv "bits") (pd 1))),
   .letE "limbs_per_word" (pd limbsPerWord),
   .letE "coord_words" (.op2 .div (padd (pv "n") (.op2 .sub (pv "limbs_per_word") (pd 1)))
     (pv "limbs_per_word")),
   (match P.kind with
    | .pointPair =>
      .pre [c' "One public point is its x and y coordinate words. This",
            c' "layout carries no identity flag word."]
        (.letE "point_words" (.op2 .mul (pd 2) (pv "coord_words")))
    | .pointAndScalar =>
      .pre [c' "One public point is its x and y coordinate words followed",
            c' "by the identity flag word."]
        (.letE "point_words" (padd (.op2 .mul (pd 2) (pv "coord_words")) (pd 1)))),
   .pre [c' "acc_offset is generated from the VK/protocol shape and",
         c' "points into the ABI `instances` array."]
     (.letE "acc_instance_ptr" (padd (pn "INSTANCE_CPTR" P.instanceCptr) (ph (32 * P.offset)))),
   .pre ([.blank] ++ (match P.kind with
      | .pointPair =>
        [c' "LHS layout: point limbs (x,y) only. Point pairs carry no",
         c' "scalar word; the LHS scalar is an implicit one."]
      | .pointAndScalar =>
        [c' "LHS layout: point limbs (x,y), identity flag, then the",
         c' "explicit LHS scalar word."]) ++
      [c' "The scalar pointer is computed unconditionally; the rendered",
       c' "branch below decides whether to read it or use scalar 1."])
     (.letE "lhs_scalar_ptr" (padd (pv "acc_instance_ptr") (.op2 .mul (pv "point_words")
       (ph 0x20))))] ++
  accLoadPC P "lhs" P.lhs "acc_instance_ptr"

/-- The left point's multiplication (template lines 268–302), with the call number `s`: the pair is
    written to the scratch, the product over the point. -/
def accLhsMsmPC (P : AccPlan) (s : Nat) : PCode :=
  let a := P.scratchIx
  .block <|
    (match P.kind with
      | .pointAndScalar =>
        [.pre [c' "Carried-scalar layout: the circuit exposes the scalar",
               c' "that multiplies the carried LHS point."]
           (.letE "lhs_scalar" (.cd (pv "lhs_scalar_ptr"))),
         .pre [c' "Identity status is useful for decoding checks above, but",
               c' "validation still goes through G1MSM for all points."] (.pop (pv "lhs_is_id")),
         .pre [c' "Always route the decoded carried point through G1MSM,",
               c' "even for identity points and zero/one scalars. The",
               c' "precompile is the on-curve/subgroup validator for this",
               c' "public-input point; skipping it would let a malformed",
               c' "non-identity point hide behind scalar 0."]
           (P.lhs.copyTo (pv "acc_scratch") "inv" a)]
      | .pointPair =>
        [.pre [c' "Already-collapsed point-pair layout: carried scalars are", c' "implicit one."]
           (.letE "lhs_scalar" (pd 1)),
         .pre [c' "Route the decoded LHS point through G1MSM with its",
               c' "implicit unit scalar; the precompile is the",
               c' "on-curve/subgroup validator for this public-input point.",
               c' "Identity points were already rejected by load_acc_point."]
           (P.lhs.copyTo (pv "acc_scratch") "inv" a)]) ++
    [.store (padd (pv "acc_scratch") (ph 0x80)) "inv" (a + 4) (pv "lhs_scalar"),
     flagCallIfPC "out" s
       { addr := 0x0c, inE := pv "acc_scratch", inR := "inv", inI := a, inW := 5,
         outE := P.lhs.e, outR := "data", outI := P.lhs.ix, outW := 4 }
       [c' "Single-pair MSM output overwrites ACC_LHS_MPTR with",
        c' "lhs_scalar * decoded_lhs. If lhs_scalar is one, this",
        c' "is also a curve/subgroup validation round-trip."]]

/-- The comment on the right side's layout (template lines 304–323): by the encoding, and by
    whether there is a tail. -/
def accRhsNote (P : AccPlan) : List Trivia :=
  match P.kind with
  | .pointPair =>
    [c' "RHS layout for this generated verifier is an already",
     c' "collapsed point pair: lhs point (x,y), rhs point (x,y).",
     c' "Neither point carries an identity flag, both carried scalars",
     c' "are implicit one, and there is no fixed-base scalar tail."]
  | .pointAndScalar =>
    if P.tail.isEmpty then
      [c' "RHS layout for this generated verifier is fully collapsed:",
       c' "point limbs (x,y), identity flag, scalar. There is no",
       c' "fixed-base scalar tail; fixed-base contributions were",
       c' "already folded into ACC_RHS by the circuit/native",
       c' "accumulator construction."]
    else
      [c' "RHS layout for this generated verifier is partially",
       c' "collapsed: point limbs (x,y), identity flag, scalar, then",
       c' "fixed-base scalars in BTreeMap key order (`-G`, fixed_i, perm_i",
       c' "lexicographically by name). Each tail scalar is consumed",
       c' "below and appended to the RHS MSM with its generated base."]

/-- The right point (template lines 324–340). -/
def accRhsPC (P : AccPlan) : List PCode :=
  (match P.kind with
    | .pointAndScalar =>
      [.pre (accRhsNote P) (.letE "rhs_instance_ptr" (padd (pv "lhs_scalar_ptr") (ph 0x20))),
       .pre [c' "RHS scalar, when present, immediately follows the RHS point",
             c' "limbs and identity flag. The fixed-base scalar tail starts",
             c' "after it."]
         (.letE "rhs_scalar_ptr" (padd (pv "rhs_instance_ptr")
           (.op2 .mul (pv "point_words") (ph 0x20))))]
    | .pointPair => [.pre (accRhsNote P) (.letE "rhs_instance_ptr" (pv "lhs_scalar_ptr"))]) ++
  accLoadPC P "rhs" P.rhs "rhs_instance_ptr"

/-- `acc_pair_ptr := add(acc_pair_ptr, 0xa0)`: past one pair of the multiplication's input. -/
def nextPairPC : PCode := .assign "acc_pair_ptr" (padd (pv "acc_pair_ptr") (ph 0xa0))

/-- The first pair of the right side's multiplication, the point itself (template lines
    344–367). -/
def accRhsPairPC (P : AccPlan) : PCode :=
  let a := P.scratchIx
  .block <|
    (match P.kind with
      | .pointAndScalar =>
        [.pre [c' "Explicit carried RHS scalar."] (.letE "rhs_scalar" (.cd (pv "rhs_scalar_ptr"))),
         .pop (pv "rhs_is_id"),
         .pre [c' "Keep the carried RHS point in the MSM input even when",
               c' "it is encoded as identity or has scalar 0/1, so EIP-2537",
               c' "validates every decoded public accumulator point before",
               c' "it can affect, or be erased from, the pairing batch."]
           (P.rhs.copyTo (pv "acc_pair_ptr") "inv" a)]
      | .pointPair =>
        [.pre [c' "Implicit unit scalar for already-collapsed point pairs."]
           (.letE "rhs_scalar" (pd 1)),
         .pre [c' "Add the carried RHS point to the MSM input with its",
               c' "implicit unit scalar so EIP-2537 validates it before it",
               c' "reaches the pairing batch."]
           (P.rhs.copyTo (pv "acc_pair_ptr") "inv" a)]) ++
    [.store (padd (pv "acc_pair_ptr") (ph 0x80)) "inv" (a + 4) (pv "rhs_scalar"),
     .pre [c' "Move to the next (G1, scalar) pair slot."] nextPairPC]

/-- An address in a comment, as the template's `hex` filter writes it: lowercase, an even number of
    digits (`render/models.rs:907-916`). The text of the literal format `NumFmt.hexEven`. -/
def hexText (n : Nat) : String :=
  let d := String.ofList (Nat.toDigits 16 n)
  "0x" ++ (if d.length % 2 = 0 then d else "0" ++ d)

/-- Scalar `t` of the tail, for the base at `base` in the key (template lines 378–396): read,
    negated modulo `r` if asked, and appended with its base unless it is 0. Annotated as if no
    earlier scalar were 0. -/
def accTailPC (P : AccPlan) (t base : Nat) (neg : Bool) : List PCode :=
  let x := idxName "fixed_scalar_" t
  let a := P.scratchIx + 5 * (t + 1)
  [.pre [c' s!"Generated fixed-base scalar {t}. The",
         c' "corresponding base point is embedded in verifier memory at",
         c' (hexText base ++ ".")]
     (.letE x (.cd (pv "fixed_scalar_ptr")))] ++
  (if neg then
    [.pre [c' "Some accumulator bases are represented with a negated scalar",
           c' "so the MSM can reuse the generated positive base point."]
       (.assign x (.op2 .mod (.op2 .sub (pv "r") (pv x)) (pv "r")))] else []) ++
  [.ifNZ (pv x)
     [.pre [c' "Zero scalars do not need a pair in the RHS MSM. Nonzero",
            c' "tail scalars append their generated fixed base."]
        (.copyM (pv "acc_pair_ptr") "inv" a (ph base) "vk" ((base - P.vkMptr) / 32) 4 .hexEven),
      .store (padd (pv "acc_pair_ptr") (ph 0x80)) "inv" (a + 4) (pv x),
      nextPairPC] false,
   .pre [c' "Advance to the next public tail scalar regardless of whether",
         c' "this one was zero and omitted from the MSM input."]
     (.assign "fixed_scalar_ptr" (padd (pv "fixed_scalar_ptr") (ph 0x20)))]

/-- The whole tail (template lines 368–398); nothing when there is none. -/
def accTailsPC (P : AccPlan) : List PCode :=
  if P.tail.isEmpty then [] else
    .pre [c' "Fixed-base tail starts after the explicit RHS scalar."]
      (.letE "fixed_scalar_ptr" (padd (pv "rhs_scalar_ptr") (ph 0x20))) ::
    (List.range P.tail.length).flatMap fun t =>
      let b := P.tail.getD t (0, false)
      accTailPC P t b.1 b.2

/-- The right side's multiplication (template lines 399–424), with the call number `s`: all the
    pairs, whose length in bytes is the variable `acc_msm_len`; the sum goes over the point. It is
    the last statement of the validator, so the comment that ends the function comes after it. -/
def accRhsMsmPC (P : AccPlan) (s : Nat) : List PCode :=
  [.pre [c' "Total byte length of the appended RHS MSM input pairs. This",
         c' "is at least one pair because the carried RHS point is always",
         c' "appended; keep the guard for synthetic render configurations."]
     (.letE "acc_msm_len" (.op2 .sub (pv "acc_pair_ptr") (pv "acc_scratch"))),
   .after (.ifNZ (pv "acc_msm_len")
     [.pre [c' "Fold the carried RHS point and any generated fixed-base",
            c' "tail into ACC_RHS_MPTR. The later final pairing block",
            c' "randomizes this equation together with the KZG pairing."]
        (.ifNZ (pv "out")
          [.pre [c' "Output overwrites ACC_RHS_MPTR with:",
                 c' "  rhs_scalar * carried_rhs",
                 c' "+ sum_i fixed_scalar_i * fixed_base_i", c' "",
                 c' "The precompile also validates every nonzero fixed",
                 c' "base embedded by codegen and the carried RHS point."]
             (.brkRhs (.callFlag s "out"
               { addr := 0x0c, inE := pv "acc_scratch", inR := "inv", inI := P.scratchIx,
                 inW := 5 * (P.tail.length + 1), inL := some (pv "acc_msm_len"),
                 outE := P.rhs.e, outR := "data", outI := P.rhs.ix, outW := 4 }))] false)] false)
     [c' "The caller checks `out` and reverts before transcript work if",
      c' "any decode, canonicality, or precompile validation failed."]]

/-- **`validate_public_accumulator`** (template lines 214–427), for the plan `P`. Its two precompile
    calls have the numbers `s` and `s + 1`. -/
def accValidatePF (P : AccPlan) (s : Nat) : PFn where
  pre := [c' "Validate and prepare the public accumulator equation before the",
    c' "main transcript starts. This fails malformed public inputs early",
    c' "and writes ACC_LHS_MPTR / ACC_RHS_MPTR for final pairing batching.", c' "",
    c' "The accumulator public input represents an equality of two G1",
    c' "commitments used by the recursive KZG accumulator. This helper:",
    c' "  1. decodes carried public G1 points from shifted limbs;",
    c' "  2. forces every decoded point through EIP-2537 G1MSM so the",
    c' "     precompile validates curve/subgroup membership;",
    c' "  3. folds the RHS carried point and fixed-base scalar tail into",
    c' "     ACC_RHS_MPTR, leaving ACC_LHS_MPTR / ACC_RHS_MPTR ready for",
    c' "     randomized batching in FinalPairing.yul."]
  name := "validate_public_accumulator"
  params := ["success", "r"]
  rets := ["out"]
  body :=
    accSetupPC P ++
    [.pre [c' "Shared scratch for one-pair LHS validation and the later",
           c' "variable-length RHS MSM."] (.letE "acc_scratch" (ph P.scratchPtr)),
     accLhsMsmPC P s] ++
    accRhsPC P ++
    [.pre [c' "acc_pair_ptr appends (G1, scalar) pairs into acc_scratch for",
           c' "one final RHS MSM."] (.letE "acc_pair_ptr" (pv "acc_scratch")),
     accRhsPairPC P] ++
    accTailsPC P ++ accRhsMsmPC P (s + 1)

/-- **The instance for the call site** `success := validate_public_accumulator(success, r)`
    (`Midfall.Ir.accPrecheckPC`): the body, decorations dropped, with the call numbers `s` and
    `s + 1`. -/
def accValidateI (P : AccPlan) (s : Nat) : List ACode := toACodeL (accValidatePF P s).body

/-- **The helper-table entry of the validator does not depend on the call numbers**: for one plan,
    the printed function is the same whatever `s`. Used by the check, which has one table and
    compares each instance with it. It says nothing on whether an instance is accepted. -/
theorem accValidatePF_sig (P : AccPlan) (s s' : Nat) :
    (accValidatePF P s).sig = (accValidatePF P s').sig := by
  -- The number occurs in the two flag calls only, and their Yul does not have it. The lists around
  -- them depend on the encoding and on the tail, so the body is split before it computes.
  have app (p q : List ACode) : emitL (p ++ q) = emitL p ++ emitL q := by
    induction p with
    | nil => rfl
    | cons x p ih => simp only [List.cons_append, emitL, ih, List.append_assoc]
  have hL (x : PCode) : emitL (toACodeL [x, accLhsMsmPC P s]) =
      emitL (toACodeL [x, accLhsMsmPC P s']) := by
    rcases P with ⟨_ | _⟩ <;> rfl
  have hR : emitL (toACodeL (accRhsMsmPC P (s + 1))) =
      emitL (toACodeL (accRhsMsmPC P (s' + 1))) := rfl
  simp only [PFn.sig, accValidatePF, toACodeL_append, app, hL, hR]

/-! ### What a contract prints -/

/-- The decoders, in order, for a coordinate of `n` limbs and a point at `data[i …]`. -/
def accDecodersPF (kind : AccKind) (n i : Nat) : List PFn :=
  [accShiftedPF kind n, accIsPm1PF, accPackingPF (coordWords n), accCoordPF kind n,
   accPointPF kind n i]

/-- **The helpers a contract prints**, in order (template, whole file). Without an accumulator the
    generator still prints the decoders, in the point-and-scalar variant (the template tests only
    `expected_acc_non_identity_points`, which is then false), and no validator. Nothing calls them,
    so their annotations do not matter; the call number of the validator's entry does not either
    (`accValidatePF_sig`). -/
def accHelpersPF : Option AccPlan → List PFn
  | none => accDecodersPF .pointAndScalar 0 0
  | some P => accDecodersPF P.kind P.limbs P.lhs.ix ++ [accValidatePF P 0]

/-- The lines printed for an include tag whose partial prints nothing: a blank line, the tag's four
    spaces, a blank line. After the helpers it is the partial of the trace and gas helpers
    (deployed lines 802–804). -/
def emptyInclude : List Trivia := [.blank, .spaces 4, .blank]

/-- **The first two variables of the main block**: `let r := FR_MODULUS`, `let success := true`
    (`Halo2Verifier.sol:110-111`, deployed lines 802–806). `true` is Yul's name for 1. -/
def rAndSuccessPC (gap : List Trivia := emptyInclude) : List PCode :=
  [.pre gap (.letE "r" (pn "FR_MODULUS" frMod)), .letE "success" (pn "true" 1)]

/-- The lines between `let success` and the key section (deployed lines 807–809): the blank line,
    then the include tag's four spaces, on a line of their own because the partial starts with a
    line break; then a blank line. To be put before the key section's first statement. -/
def keyGap : List Trivia := [.blank, .spaces 4, .blank]

end Midfall.Ir
