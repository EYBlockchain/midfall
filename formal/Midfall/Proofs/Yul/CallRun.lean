import Midfall.Proofs.Yul.Expr

/-!
# Midfall.Proofs.Yul.CallRun: big-step rules for the two call shapes, at any call relation

## Purpose
The Yul-engine layer (SPEC §4) for the two statement pairs the generator emits around a precompile
call, at an ARBITRARY call relation `c` and gas oracle `g`:
```
if iszero(staticcall(gas(), A, in, nin, out, nout)) { revert(0, 0) }
if iszero(eq(returndatasize(), nout)) { revert(0, 0) }

x := staticcall(gas(), A, in, nin, out, nout)
x := and(x, eq(returndatasize(), nout))
```
The `staticcall` expression has as many results as the relations permit (`gas()` any permitted word,
the call any permitted response); the rules here state exactly which, and that one exists when the
relations are live.

## Main definitions
* `scE`, `scReq`, `scSt`: the printed call, the request it makes, the state after it.
* `EX`, `AX`: an expression (argument list) has exactly one result, at exactly the start state (used
  after the call, where `returndatasize()` reads a field `Same` does not fix).

## Main statements
* `sc_eval`: every result of the call expression is a permitted response's flag at the state
  `finishCall` gives; for live relations such a result exists, for any choice of response.
* `iszero_sc_eval`: the same for `iszero(staticcall(…))`.
* `TT.callFlag`, `TT.callRevert`: the two statement pairs.

## Proof strategy
Inversion of the vendored big-step rules (`cases`), argument by argument in Yul's right-to-left
order; existence by building the derivation.

## Assumptions
None on `c`, `g`: the rules quantify over every permitted response.

## References
SPEC §4, §5.3 (the two call constructs). Vendored `externalCall`, `finishCall`,
`builtinWithExternal`. Transcribed from prototype round 4a, `Proto/Code/CallRun.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Yul
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-- The printed `staticcall(gas(), A, inE, lenE, outE, nout)`: the input length `lenE` is any
    expression (the rules below ask that its value is `nin`), the output length a literal. -/
def scE (A : Nat) (inE lenE outE : Expr EVM.Op) (nout : Nat) : Expr EVM.Op :=
  .builtin .staticcall [.builtin .gas [], .lit (.number A), inE, lenE, outE,
    .lit (.number nout)]

/-- The request the call makes with gas word `w` and input bytes `inp`. -/
def scReq (A : Nat) (w : U256) (inp : List UInt8) : CallRequest :=
  { kind := .staticcall, gas := w, target := BitVec.ofNat 256 A, value := 0, input := inp }

/-- The state after the call answered `resp`, from the state `st1` after the arguments. -/
abbrev scSt (st1 : EvmState) (resp : CallResponse) (pin : U256) (nin : Nat) (pout : U256)
    (nout : Nat) : EvmState :=
  finishCall .staticcall st1 resp pin.toNat (BitVec.ofNat 256 nin).toNat pout.toNat
    (BitVec.ofNat 256 nout).toNat

/-- The input bytes the call reads at state `st1`. -/
abbrev scIn (st1 : EvmState) (pin : U256) (nin : Nat) : List UInt8 :=
  readBytes st1.memory pin.toNat (BitVec.ofNat 256 nin).toNat

/-- Two updates of the same variable: the second wins. -/
theorem vset_vset (V : List (String × U256)) (x : String) (a b : U256) :
    vset (vset V x a) x b = vset V x b := by
  induction V with
  | nil => rfl
  | cons p V ih =>
      obtain ⟨y, w⟩ := p
      by_cases h : y = x
      · subst h; simp [vset]
      · simp [vset, h, ih]

section
variable {c : ExternalCalls} {g : ExternalGas}

/-- `e` evaluates from exactly `st` to `[v]`, leaving exactly `st`, and only so. -/
def EX (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState) (e : Expr EVM.Op) (v : U256) :
    Prop :=
  (∀ r, EvalExpr (DG c g) funs V st e r → r = .vals [v] st) ∧ EvalExpr (DG c g) funs V st e (.vals
      [v] st)

/-- The argument list `es` evaluates as `EX` to `vs`. -/
def AX (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState) (es : List (Expr EVM.Op))
    (vs : List U256) : Prop :=
  (∀ r, EvalArgs (DG c g) funs V st es r → r = .vals vs st) ∧ EvalArgs (DG c g) funs V st es (.vals
      vs st)

/-- A literal. -/
theorem EX.lit (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState) (n : Nat) :
    EX funs V st (.lit (.number n)) (BitVec.ofNat 256 n) :=
  ⟨fun r h => by cases h; rfl, Step.lit⟩

/-- A bound variable. -/
theorem EX.var (funs : FunEnv (DG c g)) {V : VEnv (DG c g)} (st : EvmState) {x : String} {v : U256}
    (h : look V x = some v) : EX funs V st (.var x) v := by
  refine ⟨fun r hr => ?_, Step.var h⟩
  cases hr with
  | var h' => rw [show VEnv.get V x = look V x from rfl, h] at h'; cases h'; rfl

/-- The empty argument list. -/
theorem AX.nil (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState) : AX funs V st [] [] :=
  ⟨fun r h => by cases h; rfl, Step.argsNil⟩

/-- A non-empty argument list. -/
theorem AX.cons {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st : EvmState} {e : Expr EVM.Op}
    {es : List (Expr EVM.Op)} {v : U256} {vs : List U256} (he : EX funs V st e v)
    (hes : AX funs V st es vs) : AX funs V st (e :: es) (v :: vs) := by
  refine ⟨fun r hr => ?_, Step.argsCons hes.2 he.2⟩
  cases hr with
  | argsCons h1 h2 => cases hes.1 _ h1; cases he.1 _ h2; rfl
  | argsRestHalt h1 => cases hes.1 _ h1
  | argsHeadHalt h1 h2 => cases hes.1 _ h1; cases he.1 _ h2

/-- A local built-in that returns `[v]` and leaves the state. -/
theorem EX.builtin {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st : EvmState} {op : EVM.Op}
    {args : List (Expr EVM.Op)} {vs : List U256} {v : U256} (ha : AX funs V st args vs)
    (hl : isLocal op = true) (hs : stepOp op vs st = some (.ok [v] st)) :
    EX funs V st (.builtin op args) v := by
  refine ⟨fun r hr => ?_, Step.builtinOk ha.2 ((builtin_local hl _ _ _).2 hs)⟩
  cases hr with
  | builtinOk h1 h2 =>
      cases ha.1 _ h1
      rw [(builtin_local hl _ _ _).1 h2] at hs
      cases hs; rfl
  | builtinHalt h1 h2 =>
      cases ha.1 _ h1
      rw [(builtin_local hl _ _ _).1 h2] at hs
      cases hs
  | builtinArgsHalt h1 => cases ha.1 _ h1

/-- **The call expression.** (1) Every result is the flag of a response the relation permits for the
    request the call makes (gas word `w` any permitted word, input the bytes read at the state after
    the arguments), at the state `finishCall` gives. (2) If `gas()` has an answer and some permitted
    response satisfies `K` in every state reached after the arguments, a result with such a response
    exists. -/
theorem sc_eval {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st0 : EvmState} {A nin nout : Nat}
    {inE lenE outE : Expr EVM.Op} {pin pout : U256} (hin : EOk funs V st0 inE pin)
    (hlen : EOk funs V st0 lenE (BitVec.ofNat 256 nin)) (hout : EOk funs V st0 outE pout) :
    (∀ r, EvalExpr (DG c g) funs V st0 (scE A inE lenE outE nout) r →
      ∃ st1 w resp, Same st0 st1 ∧ c.Call (scReq A w (scIn st1 pin nin)) st1 resp ∧
        r = .vals [resp.flag] (scSt st1 resp pin nin pout nout)) ∧
    (∀ K : EvmState → CallResponse → Prop,
      (∀ st1, Same st0 st1 → (∃ w, g.Gas st1 w) ∧
        ∀ w, ∃ resp, c.Call (scReq A w (scIn st1 pin nin)) st1 resp ∧ K st1 resp) →
      ∃ st1 resp, Same st0 st1 ∧ K st1 resp ∧
        EvalExpr (DG c g) funs V st0 (scE A inE lenE outE nout)
          (.vals [resp.flag] (scSt st1 resp pin nin pout nout))) := by
  -- Strategy: the five literal/checked arguments are deterministic (`AOk`); `gas()` is the last
  -- argument evaluated and gives a permitted word; the built-in is `externalCall`.
  have htail : AOk funs V st0 [.lit (.number A), inE, lenE, outE, .lit (.number nout)]
      [BitVec.ofNat 256 A, pin, BitVec.ofNat 256 nin, pout, BitVec.ofNat 256 nout] :=
    AOk.cons (EOk.lit _ _ _ _) (AOk.cons hin (AOk.cons hlen (AOk.cons hout
      (AOk.cons (EOk.lit _ _ _ _) (AOk.nil _ _ _)))))
  refine ⟨fun r hr => ?_, fun K hK => ?_⟩
  · cases hr with
    | builtinOk h1 h2 =>
        cases h1 with
        | argsCons h1 h3 =>
            obtain ⟨_, hA, hsA⟩ := (htail st0 (Same.refl _)).1 _ h1
            cases hA
            cases h3 with
            | builtinOk h4 h5 =>
                cases h4
                obtain ⟨_, hw, hr5⟩ := h5
                cases hr5
                obtain ⟨resp, hcall, hres⟩ := h2
                cases hres
                exact ⟨_, _, resp, hsA, hcall, rfl⟩
    | builtinHalt h1 h2 =>
        cases h1 with
        | argsCons h1 h3 =>
            obtain ⟨_, hA, _⟩ := (htail st0 (Same.refl _)).1 _ h1
            cases hA
            cases h3 with
            | builtinOk h4 h5 =>
                cases h4
                obtain ⟨_, _, hr5⟩ := h5
                cases hr5
                obtain ⟨_, _, hres⟩ := h2
                cases hres
    | builtinArgsHalt h1 =>
        cases h1 with
        | argsRestHalt h1 => obtain ⟨_, h, _⟩ := (htail st0 (Same.refl _)).1 _ h1; cases h
        | argsHeadHalt h1 h3 =>
            obtain ⟨_, hA, _⟩ := (htail st0 (Same.refl _)).1 _ h1
            cases hA
            cases h3 with
            | builtinHalt h4 h5 => cases h4; obtain ⟨_, _, h⟩ := h5; cases h
            | builtinArgsHalt h4 => cases h4
  · obtain ⟨stA, h1, hsA⟩ := (htail st0 (Same.refl _)).2
    obtain ⟨⟨w, hw⟩, hresp⟩ := hK stA hsA
    obtain ⟨resp, hcall, hk⟩ := hresp w
    exact ⟨stA, resp, hsA, hk, Step.builtinOk (Step.argsCons h1 (Step.builtinOk Step.argsNil
      ⟨w, hw, rfl⟩)) ⟨resp, hcall, rfl⟩⟩

/-- **`iszero` of the call expression**, as `sc_eval`. -/
theorem iszero_sc_eval {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st0 : EvmState}
    {A nin nout : Nat} {inE lenE outE : Expr EVM.Op} {pin pout : U256}
    (hin : EOk funs V st0 inE pin) (hlen : EOk funs V st0 lenE (BitVec.ofNat 256 nin))
    (hout : EOk funs V st0 outE pout) :
    (∀ r, EvalExpr (DG c g) funs V st0 (.builtin .iszero [scE A inE lenE outE nout]) r →
      ∃ st1 w resp, Same st0 st1 ∧ c.Call (scReq A w (scIn st1 pin nin)) st1 resp ∧
        r = .vals [b2w (resp.flag = 0)] (scSt st1 resp pin nin pout nout)) ∧
    (∀ K : EvmState → CallResponse → Prop,
      (∀ st1, Same st0 st1 → (∃ w, g.Gas st1 w) ∧
        ∀ w, ∃ resp, c.Call (scReq A w (scIn st1 pin nin)) st1 resp ∧ K st1 resp) →
      ∃ st1 resp, Same st0 st1 ∧ K st1 resp ∧
        EvalExpr (DG c g) funs V st0 (.builtin .iszero [scE A inE lenE outE nout])
          (.vals [b2w (resp.flag = 0)] (scSt st1 resp pin nin pout nout))) := by
  have hsc := sc_eval (A := A) (nin := nin) (nout := nout) hin hlen hout
  have hz : ∀ (a : U256) (st : EvmState) r, (DG c g).Builtin .iszero [a] st r ↔
      r = .ok [b2w (a = 0)] st := fun a st r =>
    (builtin_local rfl _ _ _).trans ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  refine ⟨fun r hr => ?_, fun K hK => ?_⟩
  · cases hr with
    | builtinOk h1 h2 =>
        cases h1 with
        | argsCons h1 h3 =>
            cases h1
            obtain ⟨st1, w, resp, hs, hc, hr⟩ := hsc.1 _ h3
            cases hr
            cases (hz _ _ _).1 h2
            exact ⟨st1, w, resp, hs, hc, rfl⟩
    | builtinHalt h1 h2 =>
        cases h1 with
        | argsCons h1 h3 =>
            cases h1
            obtain ⟨_, _, _, _, _, hr⟩ := hsc.1 _ h3
            cases hr
            cases (hz _ _ _).1 h2
    | builtinArgsHalt h1 =>
        cases h1 with
        | argsRestHalt h1 => cases h1
        | argsHeadHalt h1 h3 =>
            cases h1
            obtain ⟨_, _, _, _, _, hr⟩ := hsc.1 _ h3
            cases hr
  · obtain ⟨st1, resp, hs, hk, he⟩ := hsc.2 K hK
    exact ⟨st1, resp, hs, hk, Step.builtinOk (Step.argsCons Step.argsNil he) ((hz _ _ _).2 rfl)⟩

/-- `if c { body }` with a condition of exact value `v`. -/
theorem TT.condX {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st : EvmState} {ce : Expr EVM.Op}
    {body : Block EVM.Op} {v : U256} {Q : VEnv (DG c g) → EvmState → Outcome → Prop}
    (he : EX funs V st ce v) (h1 : v ≠ 0 → TT funs V st (.stmt (.block body)) Q)
    (h0 : v = 0 → Q V st .normal) : TT funs V st (.stmt (.cond ce body)) Q := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | ifTrue hc hnz hb => cases he.1 _ hc; exact (h1 hnz).1 _ _ _ hb
    | ifFalse hc hz => cases he.1 _ hc; exact h0 hz
    | ifHalt hc => cases he.1 _ hc
  · by_cases hz : v = 0
    · exact ⟨_, _, _, Step.ifFalse he.2 hz, h0 hz⟩
    · obtain ⟨V', st', o, hb, hq⟩ := (h1 hz).2
      exact ⟨_, _, _, Step.ifTrue he.2 hz hb, hq⟩

/-- The block `{ revert(0, 0) }` halts with revert and empty data, memory unchanged. -/
theorem TT.revertBlock {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st : EvmState}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop}
    (hQ : ∀ V' st', Rejected st' → st'.memory = st.memory → Q V' st' .halt) :
    TT funs V st (.stmt (.block [.exprStmt (.builtin .revert [.lit (.number 0),
        .lit (.number 0)])])) Q := by
  refine TT.block (TT.single (TT.exprBuiltin (AOk.cons (EOk.lit _ _ st 0) (AOk.cons (EOk.lit _ _ st
      0)
    (AOk.nil _ _ st))) (fun st1 => .halt { touchMemory st1 0 0 with halted := some (.revert, []) })
    ?_ fun st1 hs => hQ _ _ rfl hs.1))
  intro st1 _ r'
  rw [builtin_local rfl]
  exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

/-- `eq(returndatasize(), n)` at exactly `st`. -/
theorem EX.lenEq (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState) (n : Nat) :
    EX funs V st (.builtin .eq [.builtin .returndatasize [], .lit (.number n)])
      (b2w (decide (BitVec.ofNat 256 st.returndata.length = BitVec.ofNat 256 n))) :=
  EX.builtin (AX.cons (EX.builtin (AX.nil _ _ _) rfl rfl) (AX.cons (EX.lit _ _ _ n) (AX.nil _ _ _)))
    rfl rfl

/-- **`x := staticcall(…)` then `x := and(x, eq(returndatasize(), nout))`.**
    * All runs: every run ends normally, with `x` set to the response's flag and-ed with the length
      test, at the state `finishCall` gives for a permitted response (`hpost`).
    * Existence: if `gas()` has an answer and some response is permitted (`hlive`), a run exists.
    * Hypothesis `hx`: `x` is bound (the second statement reads it). -/
theorem TT.callFlag {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st : EvmState} {x : String}
    {A nin nout : Nat} {inE lenE outE : Expr EVM.Op} {pin pout : U256}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop}
    (hin : EOk funs V st inE pin)
    (hlen : EOk funs V st lenE (BitVec.ofNat 256 nin)) (hout : EOk funs V st outE pout)
    (hx : x ∈ V.map Prod.fst)
    (hpost : ∀ st1 w resp, Same st st1 → c.Call (scReq A w (scIn st1 pin nin)) st1 resp →
      Q (vset V x (resp.flag &&& b2w (decide (BitVec.ofNat 256 resp.returndata.length =
        BitVec.ofNat 256 nout)))) (scSt st1 resp pin nin pout nout) .normal)
    (hlive : ∀ st1, Same st st1 → (∃ w, g.Gas st1 w) ∧
      ∀ w, ∃ resp, c.Call (scReq A w (scIn st1 pin nin)) st1 resp) :
    TT funs V st (.stmts [.assign [x] (scE A inE lenE outE nout),
      .assign [x] (.builtin .and [.var x, .builtin .eq [.builtin .returndatasize [],
        .lit (.number nout)]])]) Q := by
  -- Strategy: `TT.append` of the two assignments; the first by `sc_eval`, the second exact.
  have hsc := sc_eval (A := A) (nin := nin) (nout := nout) hin hlen hout
  have hset : ∀ (W : VEnv (DG c g)) (v : U256), VEnv.setMany W [x] [v] = vset W x v := by
    intro W v; simp [VEnv.setMany, venv_set_eq]
  let R : VEnv (DG c g) → EvmState → Outcome → Prop := fun V1 st2 o =>
    o = .normal ∧ ∃ st1 w resp, Same st st1 ∧ c.Call (scReq A w (scIn st1 pin nin)) st1 resp ∧
      V1 = vset V x resp.flag ∧ st2 = scSt st1 resp pin nin pout nout
  have T1 : TT funs V st (.stmts [.assign [x] (scE A inE lenE outE nout)]) R := by
    refine TT.single ⟨fun V' st' o hr => ?_, ?_⟩
    · cases hr with
      | assignVal h1 _ =>
          obtain ⟨st1, w, resp, hs, hc, hr⟩ := hsc.1 _ h1
          cases hr
          exact ⟨rfl, st1, w, resp, hs, hc, hset V _, rfl⟩
      | assignHalt h1 => obtain ⟨_, _, _, _, _, hr⟩ := hsc.1 _ h1; cases hr
    · obtain ⟨st1, resp, hs, ⟨w, hc⟩, he⟩ := hsc.2 (fun st1 resp => ∃ w, c.Call
        (scReq A w (scIn st1 pin nin)) st1 resp) (fun st1 hs => by
          obtain ⟨⟨w, hw⟩, hr⟩ := hlive st1 hs
          exact ⟨⟨w, hw⟩, fun w' => let ⟨resp, h⟩ := hr w'; ⟨resp, h, w', h⟩⟩)
      exact ⟨_, _, _, Step.assignVal he rfl, rfl, st1, w, resp, hs, hc, hset V _, rfl⟩
  have : [Stmt.assign [x] (scE A inE lenE outE nout), .assign [x] (.builtin .and [.var x,
      .builtin .eq [.builtin .returndatasize [], .lit (.number nout)]])] =
      [Stmt.assign [x] (scE A inE lenE outE nout)] ++ [.assign [x] (.builtin .and [.var x,
      .builtin .eq [.builtin .returndatasize [], .lit (.number nout)]])] := rfl
  rw [this]
  refine TT.append T1 (fun V1 st2 hR => ?_) (fun V1 st2 o ho hR => absurd hR.1 ho)
  obtain ⟨_, st1, w, resp, hs, hc, rfl, rfl⟩ := hR
  have he : EX funs (vset V x resp.flag) (scSt st1 resp pin nin pout nout)
      (.builtin .and [.var x, .builtin .eq [.builtin .returndatasize [], .lit (.number nout)]])
      (resp.flag &&& b2w (decide (BitVec.ofNat 256 resp.returndata.length = BitVec.ofNat 256
          nout))) :=
    EX.builtin (AX.cons (EX.var _ _ (look_vset_same V x _ hx)) (AX.cons (EX.lenEq _ _ _ nout)
      (AX.nil _ _ _))) rfl rfl
  refine TT.single ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | assignVal h1 _ =>
        cases he.1 _ h1
        rw [hset, vset_vset]
        exact hpost st1 w resp hs hc
    | assignHalt h1 => cases he.1 _ h1
  · refine ⟨_, _, _, Step.assignVal he.2 rfl, ?_⟩
    rw [hset, vset_vset]
    exact hpost st1 w resp hs hc

/-- **`if iszero(staticcall(…)) { revert(0, 0) }` then
    `if iszero(eq(returndatasize(), nout)) { revert(0, 0) }`.**
    * All runs: a failed call or a wrong length reverts (`hrej`), with the memory the call left,
      otherwise the run ends normally at the state `finishCall` gives, variables unchanged
      (`hok`).
    * Existence: as `TT.callFlag`. -/
theorem TT.callRevert {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st : EvmState}
    {A nin nout : Nat} {inE lenE outE : Expr EVM.Op} {pin pout : U256}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop}
    (hin : EOk funs V st inE pin)
    (hlen : EOk funs V st lenE (BitVec.ofNat 256 nin)) (hout : EOk funs V st outE pout)
    (hrej : ∀ st1 w resp, Same st st1 → c.Call (scReq A w (scIn st1 pin nin)) st1 resp →
      (resp.flag = 0 ∨ BitVec.ofNat 256 resp.returndata.length ≠ BitVec.ofNat 256 nout) →
      ∀ V' st', Rejected st' → st'.memory = (scSt st1 resp pin nin pout nout).memory →
        Q V' st' .halt)
    (hok : ∀ st1 w resp, Same st st1 → c.Call (scReq A w (scIn st1 pin nin)) st1 resp →
      resp.flag ≠ 0 → BitVec.ofNat 256 resp.returndata.length = BitVec.ofNat 256 nout →
      Q V (scSt st1 resp pin nin pout nout) .normal)
    (hlive : ∀ st1, Same st st1 → (∃ w, g.Gas st1 w) ∧
      ∀ w, ∃ resp, c.Call (scReq A w (scIn st1 pin nin)) st1 resp) :
    TT funs V st (.stmts [.cond (.builtin .iszero [scE A inE lenE outE nout])
        [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])],
      .cond (.builtin .iszero [.builtin .eq [.builtin .returndatasize [], .lit (.number nout)]])
        [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])]]) Q := by
  -- Strategy: `TT.append`; the first `if` by `iszero_sc_eval` (its body is `TT.revertBlock`),
  -- the second by `TT.condX` on the exact length test.
  have hsc := iszero_sc_eval (A := A) (nin := nin) (nout := nout) hin hlen hout
  have hb2w : ∀ b : Bool, (b2w b = 0) ↔ b = false := by intro b; cases b <;> decide
  let R : VEnv (DG c g) → EvmState → Outcome → Prop := fun V1 st2 o =>
    (o = .normal ∧ V1 = V ∧ ∃ st1 w resp,
        Same st st1 ∧ c.Call (scReq A w (scIn st1 pin nin)) st1 resp ∧
      resp.flag ≠ 0 ∧ st2 = scSt st1 resp pin nin pout nout) ∨ (o = .halt ∧ Q V1 st2 .halt)
  have T1 : TT funs V st (.stmts [.cond (.builtin .iszero [scE A inE lenE outE nout])
      [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])]]) R := by
    refine TT.single ⟨fun V' st' o hr => ?_, ?_⟩
    · cases hr with
      | ifTrue hc hnz hb =>
          obtain ⟨st1, w, resp, hs, hcl, hr⟩ := hsc.1 _ hc
          cases hr
          have hf : resp.flag = 0 := Classical.byContradiction fun hf' =>
            hnz ((hb2w _).2 (decide_eq_false hf'))
          exact Or.inr (TT.revertBlock (Q := fun V' st' o => o = .halt ∧ Q V' st' .halt)
            (fun V' st' hrj hm => ⟨rfl, hrej st1 w resp hs hcl (Or.inl hf) V' st' hrj hm⟩)
            |>.1 _ _ _ hb)
      | ifFalse hc hz =>
          obtain ⟨st1, w, resp, hs, hcl, hr⟩ := hsc.1 _ hc
          cases hr
          have hf : resp.flag ≠ 0 := fun hf => by
            have hz' : b2w (decide (resp.flag = 0)) = (0 : U256) := hz
            rw [decide_eq_true hf] at hz'; exact absurd hz' (by decide)
          exact Or.inl ⟨rfl, rfl, st1, w, resp, hs, hcl, hf, rfl⟩
      | ifHalt hc => obtain ⟨_, _, _, _, _, hr⟩ := hsc.1 _ hc; cases hr
    · obtain ⟨st1, resp, hs, ⟨w, hcl⟩, he⟩ := hsc.2 (fun st1 resp => ∃ w, c.Call
        (scReq A w (scIn st1 pin nin)) st1 resp) (fun st1 hs => by
          obtain ⟨⟨w, hw⟩, hr⟩ := hlive st1 hs
          exact ⟨⟨w, hw⟩, fun w' => let ⟨resp, h⟩ := hr w'; ⟨resp, h, w', h⟩⟩)
      by_cases hf : resp.flag = 0
      · have hnz : b2w (decide (resp.flag = 0)) ≠ (0 : U256) := by rw [decide_eq_true hf]; decide
        obtain ⟨V', st', o, hb, hq⟩ := (TT.revertBlock (funs := funs) (V := V)
          (st := scSt st1 resp pin nin pout nout)
          (Q := fun V' st' o => o = .halt ∧ Q V' st' .halt)
          (fun V' st' hrj hm => ⟨rfl, hrej st1 w resp hs hcl (Or.inl hf) V' st' hrj hm⟩)).2
        exact ⟨_, _, _, Step.ifTrue he hnz hb, Or.inr hq⟩
      · have hz : b2w (decide (resp.flag = 0)) = (0 : U256) := by rw [decide_eq_false hf]; rfl
        exact ⟨_, _, _, Step.ifFalse he hz, Or.inl ⟨rfl, rfl, st1, w, resp, hs, hcl, hf, rfl⟩⟩
  have : [Stmt.cond (.builtin .iszero [scE A inE lenE outE nout])
        [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])],
      .cond (.builtin .iszero [.builtin .eq [.builtin .returndatasize [], .lit (.number nout)]])
        [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])]] =
      [Stmt.cond (.builtin .iszero [scE A inE lenE outE nout])
        [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])]] ++
      [.cond (.builtin .iszero [.builtin .eq [.builtin .returndatasize [], .lit (.number nout)]])
        [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])]] := rfl
  rw [this]
  refine TT.append T1 (fun V1 st2 hR => ?_) (fun V1 st2 o ho hR => ?_)
  · rcases hR with ⟨_, rfl, st1, w, resp, hs, hcl, hf, rfl⟩ | ⟨h, _⟩
    · have hrd : (scSt st1 resp pin nin pout nout).returndata = resp.returndata := rfl
      refine TT.single (TT.condX (EX.builtin (AX.cons (EX.lenEq _ _ _ nout) (AX.nil _ _ _)) rfl rfl)
        (fun hnz => TT.revertBlock (fun V' st' hrj hm => hrej st1 w resp hs hcl (Or.inr ?_) V' st'
            hrj hm))
        (fun hz => hok st1 w resp hs hcl hf ?_))
      · intro hl
        apply hnz
        show b2w (decide (b2w (decide _) = 0)) = 0
        rw [hrd, decide_eq_true hl]; rfl
      · refine Classical.byContradiction fun hl => absurd hz ?_
        show ¬ b2w (decide (b2w (decide _) = 0)) = 0
        rw [hrd, decide_eq_false hl]; decide
    · cases h
  · rcases hR with ⟨h, _⟩ | ⟨rfl, hq⟩
    · exact absurd h ho
    · exact hq

end
end Midfall.Proofs.Yul
