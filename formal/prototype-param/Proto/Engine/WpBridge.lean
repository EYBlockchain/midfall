import YulSemantics
import YulSemantics.Dialect.EVM
import Proto.Engine.Bridge
import Proto.Engine.Wp

/-!
# Proto.Engine.WpBridge

## Purpose
The executable step of the open dialect and the functional built-in transformer (Yul layer).

## Main definitions
* `execBuiltin`, `execOf`: one built-in step as a function.
* `Bfun`: the functional transformer. `Cnone`: no call summaries. `BLive`: liveness.

## Main statements
* `execOf_lawful`: the executable step is the relation, for functional oracles.
* `Bfun_sound`, `Bfun_live`, `Cnone_sound`.

## Proof strategy
Case analysis on the operation.

## Assumptions
None.

## References
`Midfall/Yul/WpBridge.lean` (TRIMMED: listed declarations verbatim; `Bopen`, `Bopen_sound` dropped).
Documentation exemption: this is a copied engine file. Declarations keep the comments they had
in the source; declarations without a docstring there are documented only where the
`missingDocs` linter requires it (definitions, structures, fields, options). Theorem docstrings
do not follow the four-part form of SPEC §13.4.
-/
set_option autoImplicit false

namespace Proto.WpBridge
open YulSemantics YulSemantics.EVM Proto Proto.Bridge
open Proto.Wp

/-- The executable built-in step for the open dialect, given a response FUNCTION and a gas FUNCTION. -/
def execBuiltin (cf : EVM.CallRequest → EvmState → Option CallResponse) (gf : EvmState → U256)
    (op : Op) (args : List U256) (st : EvmState) : Option (BuiltinResult U256 EvmState) :=
  match op with
  | .call => match args with
      | [gas, target, value, io, is, oo, os] =>
          if st.env.static ∧ value ≠ 0 then
            some (.halt { st with halted := some (.staticViolation, []) })
          else
            (cf { kind := .call, gas, target, value,
                  input := readBytes st.memory io.toNat is.toNat } st).map fun resp =>
              .ok [resp.flag] (finishCall .call st resp io.toNat is.toNat oo.toNat os.toNat)
      | _ => none
  | .callcode => match args with
      | [gas, target, value, io, is, oo, os] =>
          (cf { kind := .callcode, gas, target, value,
                input := readBytes st.memory io.toNat is.toNat } st).map fun resp =>
            .ok [resp.flag] (finishCall .callcode st resp io.toNat is.toNat oo.toNat os.toNat)
      | _ => none
  | .delegatecall => match args with
      | [gas, target, io, is, oo, os] =>
          (cf { kind := .delegatecall, gas, target, value := st.env.callvalue,
                input := readBytes st.memory io.toNat is.toNat } st).map fun resp =>
            .ok [resp.flag] (finishCall .delegatecall st resp io.toNat is.toNat oo.toNat os.toNat)
      | _ => none
  | .staticcall => match args with
      | [gas, target, io, is, oo, os] =>
          (cf { kind := .staticcall, gas, target, value := 0,
                input := readBytes st.memory io.toNat is.toNat } st).map fun resp =>
            .ok [resp.flag] (finishCall .staticcall st resp io.toNat is.toNat oo.toNat os.toNat)
      | _ => none
  | .create => match args with
      | [_, _, _] =>
          if st.env.static then some (.halt { st with halted := some (.staticViolation, []) })
          else none
      | _ => none
  | .create2 => match args with
      | [_, _, _, _] =>
          if st.env.static then some (.halt { st with halted := some (.staticViolation, []) })
          else none
      | _ => none
  | .gas => match args with
      | [] => some (.ok [gf st] st)
      | _ => none
  | _ => stepOp op args st

/-- The executable dialect over `Bridge.Dialect c g`. -/
@[reducible] def execOf (c : ExternalCalls) (g : ExternalGas)
    (cf : EVM.CallRequest → EvmState → Option CallResponse) (gf : EvmState → U256) : ExecDialect :=
  { toDialect := Bridge.Dialect c g, builtinFn := execBuiltin cf gf }

theorem externalCall_iff {c : ExternalCalls} {cf : EVM.CallRequest → EvmState → Option CallResponse}
    (hc : ∀ req st resp, c.Call req st resp ↔ cf req st = some resp)
    (kind : EVM.CallKind) (gas target value io is oo os : U256) (st : EvmState)
    (r : BuiltinResult U256 EvmState) :
    externalCall c kind gas target value io is oo os st r ↔
      (cf { kind := kind, gas := gas, target := target, value := value,
            input := readBytes st.memory io.toNat is.toNat } st).map (fun resp =>
        BuiltinResult.ok [resp.flag]
          (finishCall kind st resp io.toNat is.toNat oo.toNat os.toNat)) = some r := by
  unfold externalCall
  constructor
  · rintro ⟨resp, hcall, rfl⟩
    rw [(hc _ _ _).mp hcall]; rfl
  · intro h
    cases hcf : cf ⟨kind, gas, target, value, readBytes st.memory io.toNat is.toNat⟩ st with
    | none => rw [hcf] at h; cases h
    | some resp =>
        rw [hcf] at h
        exact ⟨resp, (hc _ _ _).mpr hcf, (Option.some.inj h).symm⟩

/-- **LAWFULNESS.** The executable step is exactly the relational one, when both oracles are
    function graphs. -/
theorem execOf_lawful {c : ExternalCalls} {g : ExternalGas}
    {cf : EVM.CallRequest → EvmState → Option CallResponse} {gf : EvmState → U256}
    (hc : ∀ req st resp, c.Call req st resp ↔ cf req st = some resp)
    (hg : ∀ st w, g.Gas st w ↔ w = gf st) : (execOf c g cf gf).Lawful := by
  intro op args st r
  cases op
  all_goals try exact Iff.rfl
  case gas =>
    cases args with
    | cons a as => simp [builtinWithExternal, execBuiltin]
    | nil =>
        simp only [builtinWithExternal, execBuiltin]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [(hg st w).mp hw]
        · intro h
          exact ⟨gf st, (hg st _).mpr rfl, (Option.some.inj h).symm⟩
  case call =>
    rcases args with _|⟨a,_|⟨b,_|⟨v,_|⟨io,_|⟨is,_|⟨oo,_|⟨os,_|⟨x8,xs⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp only [builtinWithExternal, execBuiltin]
    all_goals try exact ⟨False.elim, fun h => by cases h⟩
    by_cases hstat : st.env.static = true ∧ v ≠ 0
    · rw [ite_eq_left hstat, ite_eq_left hstat]
      exact ⟨fun h => by rw [h], fun h => (Option.some.inj h).symm⟩
    · rw [ite_eq_right hstat, ite_eq_right hstat]
      exact externalCall_iff hc .call a b v io is oo os st r
  case callcode =>
    rcases args with _|⟨a,_|⟨b,_|⟨v,_|⟨io,_|⟨is,_|⟨oo,_|⟨os,_|⟨x8,xs⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp only [builtinWithExternal, execBuiltin]
    all_goals try exact ⟨False.elim, fun h => by cases h⟩
    exact externalCall_iff hc .callcode a b v io is oo os st r
  case delegatecall =>
    rcases args with _|⟨a,_|⟨b,_|⟨io,_|⟨is,_|⟨oo,_|⟨os,_|⟨x7,xs⟩⟩⟩⟩⟩⟩⟩
    all_goals simp only [builtinWithExternal, execBuiltin]
    all_goals try exact ⟨False.elim, fun h => by cases h⟩
    exact externalCall_iff hc .delegatecall a b st.env.callvalue io is oo os st r
  case staticcall =>
    rcases args with _|⟨a,_|⟨b,_|⟨io,_|⟨is,_|⟨oo,_|⟨os,_|⟨x7,xs⟩⟩⟩⟩⟩⟩⟩
    all_goals simp only [builtinWithExternal, execBuiltin]
    all_goals try exact ⟨False.elim, fun h => by cases h⟩
    exact externalCall_iff hc .staticcall a b 0 io is oo os st r
  case create =>
    rcases args with _|⟨v,_|⟨off,_|⟨sz,_|⟨x4,xs⟩⟩⟩⟩
    all_goals simp only [builtinWithExternal, execBuiltin]
    all_goals try exact ⟨False.elim, fun h => by cases h⟩
    by_cases hstat : st.env.static = true
    · rw [ite_eq_left hstat, ite_eq_left hstat]
      exact ⟨fun h => by rw [h], fun h => (Option.some.inj h).symm⟩
    · rw [ite_eq_right hstat, ite_eq_right hstat]
      exact ⟨fun h => (externalCreate_none_ne h).elim, fun h => by cases h⟩
  case create2 =>
    rcases args with _|⟨v,_|⟨off,_|⟨sz,_|⟨salt,_|⟨x5,xs⟩⟩⟩⟩⟩
    all_goals simp only [builtinWithExternal, execBuiltin]
    all_goals try exact ⟨False.elim, fun h => by cases h⟩
    by_cases hstat : st.env.static = true
    · rw [ite_eq_left hstat, ite_eq_left hstat]
      exact ⟨fun h => by rw [h], fun h => (Option.some.inj h).symm⟩
    · rw [ite_eq_right hstat, ite_eq_right hstat]
      exact ⟨fun h => (externalCreate_none_ne h).elim, fun h => by cases h⟩

/-- No call summaries: every user function is inlined. -/
def Cnone (D : Dialect) : CT D := fun _ _ _ _ => none

theorem Cnone_sound (D : Dialect) [DecidableEq D.Value] : CSound D (Cnone D) := by
  intro funs fn argvals st1 T h
  cases h


/-! ## The functional transformer, and the no-summaries table (scratch `WPX.lean`) -/

/-- The built-in transformer is LIVE: when it holds, a relational result exists and satisfies `Q`. -/
def BLive (D : Dialect) [DecidableEq D.Value] (B : BT D) : Prop :=
  ∀ op args st Q, B op args st Q → ∃ r, D.Builtin op args st r ∧ Q r

/-- The FUNCTIONAL transformer of a function-graph dialect (the honest dialect of conjunct 2):
    one evaluation of the executable step. Sound AND live, by `execOf_lawful`. -/
def Bfun (c : ExternalCalls) (g : ExternalGas)
    (cf : EVM.CallRequest → EvmState → Option CallResponse) (gf : EvmState → U256) :
    BT (Bridge.Dialect c g) := fun op args st Q =>
  match execBuiltin cf gf op args st with
  | some r => Q r
  | none => False

theorem Bfun_sound {c : ExternalCalls} {g : ExternalGas}
    {cf : EVM.CallRequest → EvmState → Option CallResponse} {gf : EvmState → U256}
    (hc : ∀ req st resp, c.Call req st resp ↔ cf req st = some resp)
    (hg : ∀ st w, g.Gas st w ↔ w = gf st) :
    BSound (Bridge.Dialect c g) (Bfun c g cf gf) := by
  intro op args st Q h r hr
  have hr' : execBuiltin cf gf op args st = some r := (execOf_lawful hc hg op args st r).mp hr
  simp only [Bfun, hr'] at h
  exact h

theorem Bfun_live {c : ExternalCalls} {g : ExternalGas}
    {cf : EVM.CallRequest → EvmState → Option CallResponse} {gf : EvmState → U256}
    (hc : ∀ req st resp, c.Call req st resp ↔ cf req st = some resp)
    (hg : ∀ st w, g.Gas st w ↔ w = gf st) :
    BLive (Bridge.Dialect c g) (Bfun c g cf gf) := by
  intro op args st Q h
  cases hx : execBuiltin cf gf op args st with
  | none => simp only [Bfun, hx] at h
  | some r =>
      simp only [Bfun, hx] at h
      exact ⟨r, (execOf_lawful hc hg op args st r).mpr hx, h⟩

end Proto.WpBridge
