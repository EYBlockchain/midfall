import Midfall.Ir.Code

/-!
# Midfall.Ir.Sem: the meaning of annotated code

## Purpose
What the code computes, as a total function on the Yul variables and the store, with no Yul in it
(SPEC §5.4). It never evaluates a memory address and never evaluates a loop condition: a memory
access reads or writes the slot its annotation names, a loop runs exactly its annotated count. The
copy of the key contract's code takes the bytes from the layout, not from the chain; only the checks
of that code's size and hash read the chain. That code and annotations agree is what `Lowering`
proves. A precompile call at site `s` asks the oracle `ω s`; a failed flag call sets its variable to
0 and the failure ghost to 1.

## Main definitions
* `Res`: the four ways a piece of code ends (normally, by `leave`, rejecting, returning).
* `ghost`: the failure ghost cell of the store.
* `Precompiles`, `Oracle`, `Oracle.ordinary`, `Oracle.chosen`: precompile behaviour per site.
* `restoreV`, `blockRes`, `vsetMany`, `fnEnv`: Yul's scoping, on variable lists.
* `forIter`, `iterStep`: the loop of the meaning.
* `Store.setCd`, `Store.setM`, `Store.setOut`: the store after the copy built-ins and a call.
* `ACode.sem`, `semL`: the meaning.

## Main statements
None (definitions only). Rules for proving closed forms of the meaning are in
`Midfall.Proofs.Algebra.Rules`.

## Proof strategy
Not applicable. `sem` is defined by structural recursion on the code.

## Assumptions
The hash function is `env.keccakOf` (a parameter, ADR 0004).

## References
SPEC §5.4 (the meaning), §5.6 (the ghost cell). Transcribed from prototype round 4a,
`Proto/Code/Code.lean` and `Proto/Code/World.lean`.
-/
set_option autoImplicit false

namespace Midfall.Ir
open YulSemantics YulSemantics.EVM

/-- Result of the meaning. -/
inductive Res
  /-- Normal end with variables and store. -/
  | next (V : Vars) (σ : Store)
  /-- `leave` with variables and store. -/
  | leave (V : Vars) (σ : Store)
  /-- The proof is rejected: the code must revert with empty data. -/
  | reject
  /-- The code returns the word `w` (and halts); `σ` is the store at that point, kept so that the
      failure ghost can be read (`Midfall.Proofs.Lowering.MayFail`). -/
  | returned (w : U256) (σ : Store)

/-- **The failure ghost**: a store slot that no Yul variable or memory word names. The meaning sets
    it to 1 when a `callFlag` call fails; nothing else writes it. -/
def ghost : Slot := .var "#fail"

/-- A precompile model: address and input bytes to output bytes, or `none` when the call fails
    (round 2, verbatim). -/
abbrev Precompiles := U256 → List UInt8 → Option (List UInt8)

/-- Precompile answers given by call site. The site of a call is a number the check assigns
    (`ACode.sites`); two calls with the same input at different sites may get different answers. -/
abbrev Oracle := Nat → Precompiles

/-- The ordinary world's oracle: every site answers as `P`. -/
def Oracle.ordinary (P : Precompiles) : Oracle := fun _ => P

/-- The oracle in which the sites marked by `c` fail and every other site answers as `P`. -/
def Oracle.chosen (P : Precompiles) (c : Nat → Bool) : Oracle :=
  fun s => if c s then fun _ _ => none else P

/-- The store after the answer `out`: the output words as `answer` says, the rest unchanged. -/
def Store.setOut (σ : Store) (io : CallIO) (out : List UInt8) : Store := fun
  | .mem q j => if q = io.outR ∧ io.outI ≤ j ∧ j < io.outI + io.outW then io.answer σ out (j -
      io.outI)
      else σ (.mem q j)
  | s => σ s

/-! ### Meaning -/

/-- Leaving a scope opened at `V` (Yul's `restore`). -/
def restoreV (V V' : Vars) : Vars := V'.drop (V'.length - V.length)

/-- The result of a block opened at `V`: the environment is restored on every exit. -/
def blockRes (V : Vars) : Res → Res
  | .next V' σ => .next (restoreV V V') σ
  | .leave V' σ => .leave (restoreV V V') σ
  | .reject => .reject
  | .returned w σ => .returned w σ

/-- Sequential multi-assignment (as the vendored `VEnv.setMany`). -/
def vsetMany (V : Vars) (xs : List String) (vs : List U256) : Vars :=
  (xs.zip vs).foldl (fun acc p => vset acc p.1 p.2) V

/-- `k` more iterations from iteration `i`: each is `step i`, the first non-normal result stops. -/
def forIter (step : Nat → Vars → Store → Res) : Nat → Nat → Vars → Store → Res
  | 0, _, V, σ => .next V σ
  | k + 1, i, V, σ => match step i V σ with
      | .next V' σ' => forIter step k (i + 1) V' σ'
      | r => r

/-- One iteration: the body block, then (after a normal end) the post block. -/
def iterStep (bodyR postR : Nat → Vars → Store → Res) (i : Nat) (V : Vars) (σ : Store) : Res :=
  match bodyR i V σ with
  | .next Vb σb => postR i Vb σb
  | r => r

/-- The store after `calldatacopy` of `w` words from calldata offset `src` to `r[i…]`. -/
def Store.setCd (σ : Store) (r : RegionName) (i w src : Nat) (cd : List UInt8) : Store := fun
  | .mem r' j => if r' = r ∧ i ≤ j ∧ j < i + w then wordFrom cd (src + 32 * (j - i)) else σ (.mem
      r' j)
  | s => σ s

/-- The store after `mcopy` of `w` words from `r'[i'…]` to `r[i…]` (all reads before writes). -/
def Store.setM (σ : Store) (r : RegionName) (i : Nat) (r' : RegionName) (i' w : Nat) : Store := fun
  | .mem q j => if q = r ∧ i ≤ j ∧ j < i + w then σ (.mem r' (i' + (j - i))) else σ (.mem q j)
  | s => σ s

/-- The helper environment: parameters bound to the arguments, results to zero. -/
def fnEnv (sig : FnSig) (vs : List U256) : Vars := sig.params.zip vs ++ sig.rets.map (·, 0)

mutual
/-- **Meaning** of one statement on call environment, precompile answers by site `ω`, variables and
    store. Never looks at an address: memory accesses read and write the slots their annotations
    name. A call at site `s` sends the input words to `ω s`; a failed `callFlag` sets its variable
    to 0 and the failure ghost to 1. -/
def ACode.sem (C : Ctx) (env : ExecEnv) (ω : Oracle) : ACode → Vars → Store →
    Res
  | .letE x e, V, σ => .next ((x, e.eval env V σ) :: V) σ
  | .let0 x, V, σ => .next ((x, 0) :: V) σ
  | .assign x e, V, σ => .next (vset V x (e.eval env V σ)) σ
  | .store _ r i e, V, σ => .next V (σ.set (.mem r i) (e.eval env V σ))
  | .copyCd _ r i src w, V, σ => .next V (Store.setCd σ r i w (src.eval env V σ).toNat env.calldata)
  | .copyM _ r i _ r' i' w, V, σ => .next V (Store.setM σ r i r' i' w)
  | .revert0, _, _ => .reject
  | .block b, V, σ => blockRes V (semL C env ω b V σ)
  | .ifNZ c b, V, σ => if c.eval env V σ ≠ 0 then blockRes V (semL C env ω b V σ) else .next V σ
  | .forN n init _ post body, V, σ =>
      match semL C env ω init V σ with
      | .next Vi σi => blockRes V (forIter (iterStep
          (fun i W τ => blockRes W (semL C env ω (body i) W τ))
          (fun i W τ => blockRes W (semL C env ω (post i) W τ))) n 0 Vi σi)
      | r => blockRes V r
  | .call decl rets f args inst, V, σ =>
      match C.F.lookup f with
      | none => .reject
      | some sig =>
          let Vf := fnEnv sig (args.map (AExpr.eval env V σ))
          match blockRes Vf (semL C env ω inst Vf σ) with
          | .next Ve σ' | .leave Ve σ' =>
              let rvs := sig.rets.map fun x => (look Ve x).getD 0
              .next (if decl then rets.zip rvs ++ V else vsetMany V rets rvs) σ'
          | .reject => .reject
          | .returned w σ' => .returned w σ'
  | .withCall decl x h e f args inst, V, σ =>
      match C.F.lookup f with
      | none => .reject
      | some sig =>
          let Vf := fnEnv sig (args.map (AExpr.eval env V σ))
          match blockRes Vf (semL C env ω inst Vf σ) with
          | .next Ve σ' | .leave Ve σ' =>
              let v := e.eval env ((h, (look Ve (sig.rets.headD "")).getD 0) :: V) σ'
              .next (if decl then (x, v) :: V else vset V x v) σ'
          | .reject => .reject
          | .returned w σ' => .returned w σ'
  | .leave, V, σ => .leave V σ
  | .callRevert s io, V, σ => match ω s (BitVec.ofNat 256 io.addr) (io.input σ) with
      | none => .reject
      | some out => if io.lenOk out then .next V (Store.setOut σ io out) else .reject
  | .callFlag s x io, V, σ => match ω s (BitVec.ofNat 256 io.addr) (io.input σ) with
      | none => .next (vset V x 0) (σ.set ghost 1)
      | some out => .next (vset V x (b2w (io.lenOk out))) (Store.setOut σ io out)
  | .ret _ r i, _, σ => .returned (σ (.mem r i)) σ
  | .switch e n key arm, V, σ => blockRes V (semL C env ω (arm (selSw n key (e.eval env V σ))) V σ)
  | .codeCopy _ _ w, V, σ => match C.L.rom with
      | some ro => .next V (Store.setCd σ ro.name 0 w 0 ro.bytes)
      | none => .next V σ
  | .pop _, V, σ => .next V σ
/-- **Meaning** of a list: sequential, the first non-normal result stops. -/
def semL (C : Ctx) (env : ExecEnv) (ω : Oracle) : List ACode → Vars → Store →
    Res
  | [], V, σ => .next V σ
  | c :: cs, V, σ => match c.sem C env ω V σ with
      | .next V' σ' => semL C env ω cs V' σ'
      | r => r
end

end Midfall.Ir
