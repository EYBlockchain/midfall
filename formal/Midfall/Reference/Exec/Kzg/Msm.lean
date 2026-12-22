import Midfall.Reference.Common.Curve
import Midfall.Reference.Exec.Error
import Midfall.Reference.Exec.Query
import Midfall.Reference.Exec.Kzg.Params

/-!
# Midfall.Reference.Exec.Kzg.Msm: multi-scalar multiplications and the final pairing check

## Purpose
Ports `proofs/src/poly/kzg/msm.rs`: the multi-scalar multiplication `MSMKZG`, the pair of them
`DualMSM` that the KZG multi-open builds, and the final pairing check. This is the end of the
verifier: everything `Exec/Verifier.lean` builds feeds `DualMSM.check`. Layer: Reference, the
Rust verifier written as Lean functions (docs/SPEC.md §2.3, §3). Used by
`Exec/Kzg/MultiOpen.lean`, `Exec/Pcs.lean`, `Exec/Verifier.lean`, `Exec/Native.lean`,
`Exec/Accumulator.lean`, `Exec/Kzg/GSMul.lean` and `Midfall/Spec/Assumptions/Eip2537.lean`.

The Rust MSM back ends (blstrs `multi_exp`, `msm_best`, the `2 << 18` size threshold) are
performance machinery. An MSM is a sum of scalar multiples, which is what the port computes;
the proofs only need the value. The observable details of the back end are kept: `msm_specific`
drops zero coefficients, and the `zip` that pairs coefficients with bases truncates to the
shorter input (port convention R3).

## Main definitions
* `gsmul`: a scalar times a point, the groups being written multiplicatively.
* `decideBool`: a decision of an equality as a `Bool`.
* `msmSpecific`: `msm_specific` (`msm.rs:163-191`).
* `MSMKZG` and its operations `init`, `fromMany`, `fromBase`, `appendTerm`, `addMsm`, `scale`,
  `eval`, `evalChecked`, `check`, `collapse` (`msm.rs:29-159`); `MSMKZG.Wf`, the three vectors
  have the same length.
* `msmInnerProduct`: `msm_inner_product` (`proofs/src/utils/arithmetic.rs:275-299`).
* `DualMSM` and its operations `init`, `new`, `scale`, `addMsm`, `split` (`msm.rs:194-280`).
* `DualMSM.check`: the pairing equation `e(left, s_g2) · e(right, -g2) = 1`
  (`msm.rs:284-308`).
* `DualMSM.verify`: the `Guard` implementation, `check` or `Error::Opening`, with the panics of
  Rust's `check` (`msm.rs:223-234`).

## Main statements
None (definitions only). The laws of `gsmul` are in `Exec/Kzg/GSMul.lean`.

## Proof strategy
Not applicable.

## Assumptions
The pairing is abstract (`AdmissiblePairing`), and the G2 points of the check come from the
parameters as given (docs/port-audit.md F4). Rust's `debug_assert!` in `collapse` is not
modelled (a release build compiles it out; docs/port-audit.md F8).

## References
docs/SPEC.md §2.3. Rust: `proofs/src/poly/kzg/msm.rs`, `proofs/src/utils/arithmetic.rs:275-344`.
docs/port-audit.md, review table "Exec/Kzg/Params.lean, Msm.lean, …", and F4, F8, F11. Port
conventions R1 to R10: module docstring of `Midfall/Reference/Exec/Arith.lean`.
-/

namespace Midfall.Halo2

-- Only p is a file-level variable: it is determined by every signature that
-- mentions Fr p. The group binders are written out per declaration on purpose.
-- Gₜ in particular cannot be a file-level variable for DualMSM.check, because
-- Lean only threads a variable into a declaration when the *signature* pins it,
-- and the pairing target appears in no signature unless DualMSM carries it as a
-- phantom parameter (which it does, and which is why it is a phantom).
variable {p : ℕ} [Fact (Nat.Prime p)]


/-- Scalar multiplication on a point. The port writes the groups
    multiplicatively (as the Rust does) while the scalar action is the
    `Module (ZMod p)` instance on the additive form. -/
def gsmul {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] (s : Fr p) (Q : G₁) : G₁ :=
  Additive.toMul (s • Additive.ofMul Q)

/-- A Decidable witness as a Bool: the bridge from an equation over an
    abstract group to the Bool-typed checks of the port (`MSMKZG.check`,
    `DualMSM.check`). -/
def decideBool {α : Type} {a b : α} (d : Decidable (a = b)) : Bool :=
  match d with
  | .isTrue _ => true
  | .isFalse _ => false

/-- rust: proofs/src/poly/kzg/msm.rs:163-191 (msm_specific).

    coeffs.iter().zip(bases) truncates to the shorter input, then zero
    coefficients are dropped (the Rust comment says so), then the empty case
    returns the identity. Dropping zeros is a semantic no-op in a group -
    0 • B is the identity - but the truncation is not: a length mismatch
    silently ignores the tail, and the port must ignore the same tail. -/
def msmSpecific {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (coeffs : Array (Fr p)) (bases : Array G₁) : G₁ :=
  ((List.zip coeffs.toList bases.toList).filterMap
    fun (s, b) => if s = 0 then none else some (s, b)).foldl
    (fun acc (s, b) => acc * gsmul s b) 1

/-- rust: proofs/src/poly/kzg/msm.rs:29-34 (struct MSMKZG). The three vectors
    are kept in lockstep by every constructor below: that is the invariant Wf. -/
structure MSMKZG (F G : Type) where
  scalars : Array F
  bases : Array G
  labels : Array CommitmentLabel

/-- The three vectors have the same length. Every Rust constructor
    establishes it; it is what makes the Rust bases[0] in eval unreachable
    as a panic. -/
def MSMKZG.Wf {F G : Type} (m : MSMKZG F G) : Prop :=
  m.scalars.size = m.bases.size ∧ m.bases.size = m.labels.size

namespace MSMKZG

/-- rust: msm.rs:119-128 (add_msm): extend each vector with the other MSM. -/
def addMsm {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] (m other : MSMKZG (Fr p) G₁) : MSMKZG (Fr p) G₁ :=
  { scalars := m.scalars ++ other.scalars
    bases := m.bases ++ other.bases
    labels := m.labels ++ other.labels }

/-- rust: msm.rs:38-44 (init). -/
def init {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] : MSMKZG (Fr p) G₁ :=
  { scalars := #[], bases := #[], labels := #[] }

/-- rust: msm.rs:47-65 (from_many): concatenate a list of MSMs, in order. The
    Rust appends with Vec::append, which is order-preserving. -/
def fromMany {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] (msms : Array (MSMKZG (Fr p) G₁)) : MSMKZG (Fr p) G₁ :=
  msms.foldl (fun acc m => acc.addMsm m) init

/-- rust: msm.rs:68-74 (from_base): one term, scalar 1, NoLabel. -/
def fromBase {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] (base : G₁) : MSMKZG (Fr p) G₁ :=
  { scalars := #[1], bases := #[base], labels := #[CommitmentLabel.noLabel] }

/-- rust: msm.rs:113-117 (append_term). -/
def appendTerm {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (m : MSMKZG (Fr p) G₁) (scalar : Fr p) (point : G₁)
    (label : CommitmentLabel) : MSMKZG (Fr p) G₁ :=
  { m with
      scalars := m.scalars.push scalar
      bases := m.bases.push point
      labels := m.labels.push label }

/-- rust: msm.rs:130-134 (scale): multiply every scalar by factor. The Rust
    maps in parallel; order is irrelevant. -/
def scale {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] (m : MSMKZG (Fr p) G₁) (factor : Fr p) : MSMKZG (Fr p) G₁ :=
  { m with scalars := m.scalars.map (fun s => s * factor) }

/-- rust: msm.rs:140-146 (eval), as a VALUE.

    The Rust shortcut compares the whole scalars vector with vec![ONE], not
    just its length, and then indexes bases[0]. That index is a panic site in
    Rust when bases is empty (msm.rs:142). This function is the value where Rust
    does not panic; it uses getD with the identity only to stay total, and
    `evalChecked` below is the Rust function with the panic (docs/port-audit.md
    F11, item 2). Under Wf the panic cannot happen. -/
def eval {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] (m : MSMKZG (Fr p) G₁) : G₁ :=
  if m.scalars.toList = [1] then
    m.bases.getD 0 1
  else
    msmSpecific m.scalars m.bases

/-- rust: msm.rs:140-146 (eval) with its panic (docs/port-audit.md F11, item 2):
    `bases[0]` at msm.rs:142
    panics when the scalars are exactly `[1]` and there is no base. Otherwise the result is
    the value `eval`. -/
def evalChecked {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (m : MSMKZG (Fr p) G₁) : Except Fault G₁ :=
  if m.scalars.toList = [1] ∧ m.bases.size = 0 then
    .error (Fault.panic "proofs/src/poly/kzg/msm.rs:142")
  else .ok m.eval

/-- rust: msm.rs:136-138 (check): the MSM evaluates to the identity. -/
def check {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ] (m : MSMKZG (Fr p) G₁) : Bool :=
  decideBool (P.decEqG₁ (eval m) 1)

/-- rust: msm.rs:94-106 (collapse): evaluate and replace the terms with the
    single result. The Rust debug_assert (msm.rs:95-101) that every label is
    NoLabel or Advice is compiled out of a release build, and the port does not
    enforce it: a debug build would panic where a release build silently
    collapses (docs/port-audit.md F8 on which profile the reference models). The
    evaluation at msm.rs:102 is Rust's `eval`, so it is `evalChecked` here and
    keeps its panic (docs/port-audit.md F11, item 2). -/
def collapse {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (m : MSMKZG (Fr p) G₁) : Except Fault (MSMKZG (Fr p) G₁) := do
  pure (fromBase (← evalChecked m))

end MSMKZG

/-- rust: proofs/src/utils/arithmetic.rs:275-299 (msm_inner_product).
    Verifier-reachable at poly/kzg/mod.rs:401 and :507, both inside
    multi_prepare. It lives here rather than in Exec/Arith because its
    domain and codomain are MSMKZG.

    The Rust zips msms.iter_mut() against scalars.iter(), so a shorter
    scalar slice silently drops the *tail of the MSMs* - and a dropped MSM
    is never scaled and never contributes, rather than being an error. The
    port keeps that truncation exactly (rule R3). Each retained MSM is
    scaled in place and then concatenated, which is addMsm of scale. -/
def msmInnerProduct {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p]
    [Module (ZMod p) (Additive G₁)]
    (msms : Array (MSMKZG (Fr p) G₁)) (scalars : Array (Fr p)) :
    MSMKZG (Fr p) G₁ :=
  (List.zip msms.toList scalars.toList).foldl
    (fun acc (msm, s) => acc.addMsm (msm.scale s)) MSMKZG.init

/-! rust: proofs/src/utils/arithmetic.rs:320-344 (trait MSM). Not ported as a
    structure of functions (an exception to R9), and that is a decision rather
    than an omission. The verifier uses exactly one implementation, MSMKZG,
    and the eight methods of the trait are the definitions above
    (appendTerm, addMsm, scale, check, eval, init/fromMany, and the structure
    projections for bases/scalars/labels). A record of function pointers
    would be a second name for every call site, free to drift from the first. -/
/-- rust: msm.rs:194-198 (struct DualMSM): a left and a right channel.

    The Rust is DualMSM<E> with only G1 components; G₂ and Gₜ are phantom
    parameters here. They are not decoration: the final check needs the
    pairing, and the pairing target group appears in no data-carrying type, so
    without a phantom parameter there is nothing to pin it and the instance
    cannot be resolved at the call site in Exec/Native. -/
structure DualMSM (F G₁ G₂ Gₜ : Type) where
  left : MSMKZG F G₁
  right : MSMKZG F G₁

namespace DualMSM

/-- rust: msm.rs:241-246 (init), and the Default impl at 214-221. -/
def init {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] {G₂ Gₜ : Type} : DualMSM (Fr p) G₁ G₂ Gₜ :=
  { left := MSMKZG.init, right := MSMKZG.init }

/-- rust: msm.rs:249-251 (new). -/
def new {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] {G₂ Gₜ : Type}
    (left right : MSMKZG (Fr p) G₁) : DualMSM (Fr p) G₁ G₂ Gₜ :=
  { left, right }

/-- rust: msm.rs:271-274 (scale): both channels. -/
def scale {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] {G₂ Gₜ : Type}
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) (e : Fr p) : DualMSM (Fr p) G₁ G₂ Gₜ :=
  { g with left := g.left.scale e, right := g.right.scale e }

/-- rust: msm.rs:277-280 (add_msm). -/
def addMsm {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] {G₂ Gₜ : Type}
    (g other : DualMSM (Fr p) G₁ G₂ Gₜ) : DualMSM (Fr p) G₁ G₂ Gₜ :=
  { g with left := g.left.addMsm other.left, right := g.right.addMsm other.right }

/-- rust: msm.rs:254-268 (split): the labelled terms of both channels, for the
    trace and for the contract lowering. izip! truncates to the shortest of
    the three vectors, like the zip in msm_specific. -/
def split {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] {G₂ Gₜ : Type}
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) :
    Array (CommitmentLabel × Fr p × G₁) × Array (CommitmentLabel × Fr p × G₁) :=
  let one (m : MSMKZG (Fr p) G₁) :=
    ((List.zip (List.zip m.labels.toList m.scalars.toList) m.bases.toList).map
      fun ((l, s), b) => (l, s, b)).toArray
  (one g.left, one g.right)

/-- rust: msm.rs:284-308 (check), the final pairing equation
    e(left, sG2) * e(right, -G2) = 1.

    AdmissiblePairing.e is a curried LinearMap, so the two terms are added in
    the additive form of Gₜ and converted back with Additive.toMul, which is
    the multiplicative product written above; the identity of Gₜ is 1 in
    that notation and 0 in the additive one, and the Rust tests
    final_exponentiation().is_identity().

    The Rust repeats the left-channel one-scalar shortcut before calling
    eval (msm.rs:285-289); that shortcut is already inside eval, so the port
    keeps one copy instead of duplicating a branch with the same value. Its
    panic is raised by `verify` below. -/
def check {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂) : Bool :=
  let left := g.left.eval
  let right := g.right.eval
  decideBool (P.decEqGₜ
    (Additive.toMul
      (P.e (Additive.ofMul left) (Additive.ofMul params.sG2Prepared) +
       P.e (Additive.ofMul right) (Additive.ofMul params.nG2Prepared))) 1)

/-- rust: msm.rs:223-234 (impl Guard<F, KZGCommitmentScheme<E>> for DualMSM):
    verify = check or Error::OpeningError. This is where the Guard trait
    (`Exec/Pcs.lean`) is instantiated for KZG.

    Rust's `check` evaluates both sides (msm.rs:285-290), and either evaluation
    panics on a side whose scalars are `[1]` and which has no base (the index
    `self.left.bases[0]` of the left shortcut at msm.rs:286, and msm.rs:142
    inside `eval`). `check` above
    is a `Bool` and cannot fail, so the Guard raises those panics before it
    (docs/port-audit.md F11, item 2).
    `Reference.verify` inlines `check`, not this function; on the `DualMSM` that
    `multiPrepare` builds neither panic can happen (the left side has the base `π`,
    the right side at least two scalars). -/
def verify {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂) :
    Except Fault Unit := do
  if g.left.scalars.toList = [1] ∧ g.left.bases.size = 0 then
    throw (Fault.panic "proofs/src/poly/kzg/msm.rs:286")
  let _ ← g.right.evalChecked
  if check g params then .ok () else .error (Fault.error Error.opening)

end DualMSM

end Midfall.Halo2
