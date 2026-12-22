import Proto.Call.Bytes

/-!
# Proto.Call.World: precompiles, call sites, and the two worlds

## Purpose
The two readings of a precompile call that SPEC §2.2 defines verdicts in, on the vendored Yul
semantics, and the WP transformer for the second. Layer: Code (SPEC §3, §4).

* The **ordinary world**: a precompile is a function `P` of address and input; gas is a function
  of the state. One permitted response per call. The prototype's `Oracles` at `ordinary P gf`.
* The **may-fail world**: every call may fail as the EVM makes it fail, or answer as `P`; `gas()`
  may report any word. Two permitted responses per call (SPEC §2.2 `mayFail`).

## Main definitions
* `Precompiles`: address and input bytes to output bytes or failure.
* `Site`, `Oracle`: a static call-site identifier (construct, loop index), and precompile
  answers given by site. `Oracle.ordinary P` ignores the site; `Oracle.chosen P c` fails at the
  sites `c` marks and answers as `P` elsewhere.
* `failedResponse`, `responseOf`: the caller-visible response of a failed call and of an answer.
* `ordinary P gf`: the functional oracles of the ordinary world.
* `mayFail P`, `MF P`: the may-fail call relation and its Yul dialect.
* `Bmf P`: the demonic built-in transformer of `MF P`: a `staticcall` must satisfy the
  post-condition for BOTH permitted responses, `gas()` for EVERY word.

## Main statements
* `Bmf_sound`: `Bmf P` is sound for the dialect `MF P` (every permitted result satisfies `Q`).
* `ordinary_le_mayFail`: every response of the ordinary world is permitted in the may-fail world.

## Proof strategy
`Bmf_sound` is the earlier project's `Bopen_sound` (`Midfall/Yul/WpBridge.lean`) at the relation
`mayFail P`, with the quantifier over responses replaced by the two cases of the relation, so that
`wp_run` splits the two responses with an `∧` instead of leaving an unknown response.

## Assumptions
None. What the vendored semantics does at a call, checked against the EVM (see `finishCall`):
* failure: flag 0, `returndata := []`, memory unchanged (`copyReturn` copies `min size 0 = 0`
  bytes), world unchanged for `staticcall`. EVM: a precompile that fails (bad input or out of
  gas) halts exceptionally, so its return data is empty and the output area is not written.
  Matches.
* success: flag 1, `returndata := out`, the first `min outSize out.length` bytes of the output area
  are `out`, the rest of the area keeps its old bytes. EVM (CALL family, `RETURNDATACOPY`-free
  copy on return): the same `min`. Matches.
* `touchMemory2` grows `activeWords` for both areas, as the EVM's memory expansion does.
* Not modelled: the 63/64 gas rule and the caller running out of gas because of the call. Running
  out in the caller reverts the whole call, which is a rejection and never returns `true`, so the
  theorems about returning `true` are not affected.

## References
SPEC §2.2 (`mayFail`, `Contract.AcceptsDespiteFailures`), §3.3 step 1 (sites), §4 (`Bfun`,
`Bopen`). Vendored `externalCall`, `finishCall`, `copyReturn`, `ExternalGas.any` in
`vendor/yul-semantics/YulSemantics/Dialect/EVMExec.lean`.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge

/-- A precompile model: address and input bytes to output bytes, or `none` when the call fails
    (EIP-2537: invalid encoding, point not on the curve, …). -/
abbrev Precompiles := U256 → List UInt8 → Option (List UInt8)

/-- A static call site: the construct's number, and the loop index when the call sits in a
    loop (0 otherwise). Fixed when the generator runs, never computed at run time. -/
abbrev Site := Nat × Nat

/-- Precompile answers given by call site (SPEC §3.3 step 1). Two calls with the same input at
    different sites may get different answers. -/
abbrev Oracle := Site → Precompiles

/-- The ordinary world's oracle: every site answers as `P`. -/
def Oracle.ordinary (P : Precompiles) : Oracle := fun _ => P

/-- The oracle in which the sites marked by `c` fail and every other site answers as `P`. -/
def Oracle.chosen (P : Precompiles) (c : Site → Bool) : Oracle :=
  fun s => if c s then fun _ _ => none else P

/-- With no site marked, the chosen oracle is the ordinary one. *Used in:* the toy
    `failure_monotone`, after the meaning lemma has shown no reached site failed. -/
theorem Oracle.chosen_false (P : Precompiles) :
    Oracle.chosen P (fun _ => false) = Oracle.ordinary P := rfl

/-- The response of a failed call, as the EVM makes it: flag 0, no return data, world unchanged. -/
def failedResponse (st : EvmState) : CallResponse := ⟨false, [], CallWorld.ofState st⟩

/-- The response of a precompile: a failure, or success with the output as return data. -/
def responseOf (o : Option (List UInt8)) (st : EvmState) : CallResponse :=
  match o with
  | none => failedResponse st
  | some out => ⟨true, out, CallWorld.ofState st⟩

/-- **The ordinary world**: every external call is answered by `P` at its target and input, and
    `gas()` is `gf`. This is SPEC §2.2's `callsOf P` / `gasOf`, as the prototype's `Oracles`. -/
def ordinary (P : Precompiles) (gf : EvmState → U256) : Oracles :=
  ⟨fun req st => some (responseOf (P req.target req.input) st), gf⟩

/-- **SPEC §2.2 `mayFail`, verbatim**: a call either fails as the EVM makes it fail, or answers
    as `P`. -/
def mayFail (P : Precompiles) : ExternalCalls where
  Call req st resp := resp = failedResponse st ∨ resp = responseOf (P req.target req.input) st

/-- The Yul dialect of the may-fail world: calls by `mayFail P`, `gas()` any word. -/
abbrev MF (P : Precompiles) : Dialect := Bridge.Dialect (mayFail P) ExternalGas.any

/-- Every ordinary response is a may-fail response. So every run in the ordinary world is a run
    in the may-fail world; this is the converse of `failure_monotone` and needs no proof beyond
    this line and a simulation (not done here, see the report). -/
theorem ordinary_le_mayFail (P : Precompiles) (gf : EvmState → U256) (req : CallRequest)
    (st : EvmState) (resp : CallResponse) (h : (ordinary P gf).calls.Call req st resp) :
    (mayFail P).Call req st resp :=
  Or.inr (Option.some.inj h).symm

/-- **The demonic transformer of the may-fail world.** `staticcall`: the post-condition must hold
    for the failed response AND for `P`'s response. `gas()`: for every word. `call`, `callcode`,
    `delegatecall`, `create`, `create2`: refused (`False`); the verifier does not use them.
    Every other op: one step of the executable `stepOp`, `False` if stuck. -/
def Bmf (P : Precompiles) : BT (MF P) := fun op args st Q =>
  match op with
  | .staticcall =>
      match args with
      | [_, target, io, is, oo, os] =>
          Q (.ok [(failedResponse st).flag]
              (finishCall .staticcall st (failedResponse st) io.toNat is.toNat oo.toNat os.toNat)) ∧
          Q (.ok [(responseOf (P target (readBytes st.memory io.toNat is.toNat)) st).flag]
              (finishCall .staticcall st (responseOf (P target (readBytes st.memory io.toNat is.toNat)) st)
                io.toNat is.toNat oo.toNat os.toNat))
      | _ => False
  | .gas =>
      match args with
      | [] => ∀ w, Q (.ok [w] st)
      | _ => False
  | .call | .callcode | .delegatecall | .create | .create2 => False
  | _ =>
      match stepOp op args st with
      | some r => Q r
      | none => False

/-- **Soundness of `Bmf`.** If `Bmf P op args st Q` holds, every result the dialect `MF P` permits
    for this built-in satisfies `Q`.
    * No hypothesis: the transformer is demonic, so soundness holds for every `P`.
    * Does not say: that a result exists (`Bmf` is not live for the refused ops; liveness is not
      needed, the may-fail statements are all-runs only).
    * Used in: every may-fail block statement, through `wpSS_sound`. -/
theorem Bmf_sound (P : Precompiles) : BSound (MF P) (Bmf P) := by
  -- Strategy: case on the op. Local ops: the relation is `stepOp … = some r` by definition.
  -- `staticcall`: the relation gives a response that is one of the two `Bmf` covers. `gas`:
  -- the relation gives a word, `Bmf` covers every word.
  intro op args st Q h r hr
  cases op
  all_goals try (
    have hr' : stepOp _ args st = some r := hr
    simp only [Bmf, hr'] at h
    exact h)
  case staticcall =>
    rcases args with _|⟨a,_|⟨b,_|⟨io,_|⟨is,_|⟨oo,_|⟨os,_|⟨x7,xs⟩⟩⟩⟩⟩⟩⟩
    all_goals simp only [Bmf] at h
    all_goals try exact h.elim
    simp only [builtinWithExternal] at hr
    obtain ⟨resp, hcall, rfl⟩ := hr
    rcases hcall with rfl | rfl
    · exact h.1
    · exact h.2
  case gas =>
    cases args with
    | cons a as => simp only [Bmf] at h
    | nil =>
        simp only [builtinWithExternal] at hr
        obtain ⟨w, _, rfl⟩ := hr
        exact h w
  all_goals (simp only [Bmf] at h)

end Proto
