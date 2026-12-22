import Proto.Mem.Basic

/-!
# Proto.Blocks.Value: evaluating expressions whose shape is not known

## Purpose
Lemmas proved once, for the Yul layer (SPEC §4), about evaluating side-effect-free expressions
whose shape is a variable. An `FExpr` tree is a variable in its block lemma, so `wp_run` cannot
step into `FExpr.toYul L e` (kernel reduction gets stuck and returns an unusable term). These
lemmas let a proof go by induction on the tree instead.

## Main definitions
* `Same st st'`: memory, call environment and halting flag agree (`activeWords` may differ).
* `WpVal funs V d st0 e v`: at every fuel `≥ d`, from every state `Same` as `st0`, `e`
  evaluates to the single value `v` and ends in a state `Same` as `st0`.
* `WpArgs`: the same for an argument list.
* `wAddmod`, `wMulmod`: the EVM's `addmod`/`mulmod` on words, with the modulus-0 case.

## Main statements
* `WpVal.lit`, `WpVal.var`, `WpVal.builtin`, `WpArgs.nil`, `WpArgs.cons`: one rule per form.
* `wpE_builtin_of_args`: a built-in in statement position after value arguments.
* `wpSS_single`, `wpSS_nil`, `wpS_exprStmt`: peeling lemmas that unfold one engine step.
* `exec_addmod`, `exec_mulmod`, `exec_mload`: what the executable step does (by `rfl`).

## Proof strategy
Each rule takes one unit of fuel off and passes control to the next weakest precondition; the
"every fuel `≥ d`" form makes fuel bookkeeping a `max` and an `omega`.

## Assumptions
None.

## References
SPEC §5.7 (straight-line arithmetic). SPEC §5.7 states `wpE … fun r => r = .vals [e.evalW σ] st`;
that is false as written because `mload` changes `activeWords`. `Same` is the weakening used.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge

/-- Two states agree on everything a block post-condition talks about: memory, call environment
    and halting flag. `activeWords` (the `msize` counter) is deliberately left out: `mload` moves it. -/
def Same (st st' : EvmState) : Prop :=
  st'.memory = st.memory ∧ st'.env = st.env ∧ st'.halted = st.halted

/-- `Same` is reflexive. -/
theorem Same.refl (st : EvmState) : Same st st := ⟨rfl, rfl, rfl⟩
/-- `Same` is transitive. *Used in:* the argument-list rules, which chain evaluations. -/
theorem Same.trans {a b c : EvmState} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

section
variable {O : Oracles} (funs : FunEnv (YD O)) (V : VEnv (YD O))

/-- The argument list `es` evaluates to the values `vs`, at every fuel `≥ d`, from every state
    `Same` as the anchor `st0`, ending `Same` as `st0`. Quantifying over the post-condition `Q`
    makes this a weakest-precondition statement usable inside any context. -/
def WpArgs (d : Nat) (st0 : EvmState) (es : List (Expr Op)) (vs : List U256) : Prop :=
  ∀ m, d ≤ m → ∀ st : EvmState, Same st0 st → ∀ Q : EResult (YD O) → Prop,
    (∀ st', Same st0 st' → Q (.vals vs st')) → wpA (YD O) (BO O) (C0 O) m funs V st es Q

/-- The expression `e` evaluates to the single value `v`, at every fuel `≥ d`, from every state
    `Same` as the anchor `st0`, ending `Same` as `st0`. Anchoring (rather than "same as where it
    started") makes the rules compose without transitivity bookkeeping, and fixes the calldata. -/
def WpVal (d : Nat) (st0 : EvmState) (e : Expr Op) (v : U256) : Prop :=
  ∀ m, d ≤ m → ∀ st : EvmState, Same st0 st → ∀ Q : EResult (YD O) → Prop,
    (∀ st', Same st0 st' → Q (.vals [v] st')) → wpE (YD O) (BO O) (C0 O) m funs V st e Q

variable {funs V}

/-- More fuel is fine. -/
theorem WpVal.mono {d d' : Nat} {mem : EvmState} {e v} (h : WpVal funs V d mem e v) (hd : d ≤ d') :
    WpVal funs V d' mem e v :=
  fun m hm => h m (Nat.le_trans hd hm)

/-- The empty list evaluates (fuel 1). -/
theorem WpArgs.nil (mem : EvmState) : WpArgs funs V 1 mem [] [] := by
  intro m hm st hst Q hQ
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact hQ st hst

/-- A list evaluates if its head and tail do. Note the engine evaluates arguments right to left,
    which the proof follows (tail first). -/
theorem WpArgs.cons {d1 d2 : Nat} {mem : EvmState} {e rest v vs}
    (he : WpVal funs V d2 mem e v) (ha : WpArgs funs V d1 mem rest vs) :
    WpArgs funs V (max d1 d2 + 1) mem (e :: rest) (v :: vs) := by
  intro m hm st hst Q hQ
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ha k (by omega) st hst _ (fun st1 hs1 => he k (by omega) st1 hs1 _ hQ)

/-- A number literal evaluates to itself, modulo `2^256`. -/
theorem WpVal.lit (mem : EvmState) (n : Nat) :
    WpVal funs V 1 mem (.lit (.number n)) (BitVec.ofNat 256 n) := by
  intro m hm st hst Q hQ
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact hQ st hst

/-- A bound variable evaluates to its value. *Hypothesis* `h`: `x` is bound to `v` in `V`. -/
theorem WpVal.var (mem : EvmState) {x : String} {v : U256} (h : VEnv.get V x = some v) :
    WpVal funs V 1 mem (.var x) v := by
  intro m hm st hst Q hQ
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [wpE, h]
  exact hQ st hst

/-- A built-in call evaluates to `v` if its arguments evaluate to `vs` and the executable step on
    `vs`, from every state `Same` as the anchor, returns `[v]` and a state `Same` as the anchor
    (hypothesis `hop`: true of `addmod`, `mulmod`, `mload`, `lt`, `calldataload`; false of
    `mstore`, which changes memory). -/
theorem WpVal.builtin {d : Nat} {mem : EvmState} {op args vs} {v : U256}
    (ha : WpArgs funs V d mem args vs)
    (hop : ∀ st : EvmState, Same mem st →
      ∃ st', Same mem st' ∧ execBuiltin O.call O.gas op vs st = some (.ok [v] st')) :
    WpVal funs V (d + 1) mem (.builtin op args) v := by
  intro m hm st hst Q hQ
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ha k (by omega) st hst _ ?_
  intro st1 hs1
  obtain ⟨st2, hs2, he⟩ := hop st1 hs1
  show (match execBuiltin O.call O.gas op vs st1 with
    | some r => _ | none => False)
  rw [he]
  exact hQ st2 hs2

/-- A built-in in statement position (any effect, e.g. `mstore`) after value arguments: its
    weakest precondition holds if, from every state `Same` as `st`, the step succeeds with a
    result satisfying `Q`. *Used in:* `arith_holds`, for the `mstore` at the root. -/
theorem wpE_builtin_of_args {d : Nat} {op args vs} {st : EvmState}
    (ha : WpArgs funs V d st args vs) {Q : EResult (YD O) → Prop}
    (hop : ∀ st1, Same st st1 → ∃ rets st2,
      execBuiltin O.call O.gas op vs st1 = some (.ok rets st2) ∧ Q (.vals rets st2)) :
    ∀ m, d ≤ m → wpE (YD O) (BO O) (C0 O) (m + 1) funs V st (.builtin op args) Q := by
  intro m hm
  refine ha m hm st (Same.refl st) _ (fun st1 hs1 => ?_)
  obtain ⟨rets, st2, he, hq⟩ := hop st1 hs1
  show (match execBuiltin O.call O.gas op vs st1 with
    | some r => _ | none => False)
  rw [he]
  exact hq

/-! ### Peeling lemmas

Symbolic fuel must be peeled one `+1` at a time: the kernel check of
`wpSS (k + 10) .. = wpS (k + 9) ..` times out (measured: about 98 s, deterministic timeout),
because unfolding the structural recursor at a large offset compares `below` tables. -/

/-- A one-statement list: run the statement, then the empty rest. Proved by `rfl`-unfolding. -/
theorem wpSS_single {n : Nat} {st : EvmState} {s : Stmt Op}
    {Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (h : wpS (YD O) (BO O) (C0 O) (n + 1) funs V st s fun V1 st1 o1 =>
      match o1 with
      | .normal => Stop (wpSS (YD O) (BO O) (C0 O) (n + 1) funs V1 st1 [] Q)
      | _ => Q V1 st1 o1) :
    wpSS (YD O) (BO O) (C0 O) (n + 2) funs V st [s] Q := h

/-- The empty list ends normally where it started. -/
theorem wpSS_nil {n : Nat} {st : EvmState} {Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (h : Q V st .normal) : wpSS (YD O) (BO O) (C0 O) (n + 1) funs V st [] Q := h

/-- An expression statement: evaluate, require no values, end normally (or halt). -/
theorem wpS_exprStmt {n : Nat} {st : EvmState} {e : Expr Op}
    {Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (h : wpE (YD O) (BO O) (C0 O) n funs V st e fun r =>
      match r with
      | .vals [] st1 => Q V st1 .normal
      | .vals _ _ => False
      | .halt st1 => Q V st1 .halt) :
    wpS (YD O) (BO O) (C0 O) (n + 1) funs V st (.exprStmt e) Q := by
  -- `exact h` fails: the restated `match` is a NEW matcher (`wpS_exprStmt.match_1`), which the
  -- elaborator does not identify with the engine's `wpS.match_1`. Convert pointwise.
  show wpE (YD O) (BO O) (C0 O) n funs V st e _
  refine cast (congrArg (wpE (YD O) (BO O) (C0 O) n funs V st e) ?_) h
  funext r
  rcases r with ⟨_ | ⟨v, vs⟩, st1⟩ | st1 <;> rfl

end

/-! ### Word operations as the EVM computes them (no assumption on the modulus) -/

/-- EVM `addmod`: `(a + b) mod n` without wrap-around, and 0 when `n = 0`. -/
def wAddmod (a b n : U256) : U256 :=
  if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat + b.toNat) % n.toNat)
/-- EVM `mulmod`: `(a * b) mod n` without wrap-around, and 0 when `n = 0`. -/
def wMulmod (a b n : U256) : U256 :=
  if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat * b.toNat) % n.toNat)

/-- The executable `addmod` step. -/
theorem exec_addmod (O : Oracles) (a b n : U256) (st : EvmState) :
    execBuiltin O.call O.gas .addmod [a, b, n] st = some (.ok [wAddmod a b n] st) := rfl
/-- The executable `mulmod` step. -/
theorem exec_mulmod (O : Oracles) (a b n : U256) (st : EvmState) :
    execBuiltin O.call O.gas .mulmod [a, b, n] st = some (.ok [wMulmod a b n] st) := rfl
/-- The executable `mload` step: reads the word and grows `activeWords` (`touchMemory`). -/
theorem exec_mload (O : Oracles) (p : U256) (st : EvmState) :
    execBuiltin O.call O.gas .mload [p] st =
      some (.ok [loadWord st.memory p.toNat] (touchMemory st p.toNat 32)) := rfl

/-- Touching memory only changes `activeWords`. -/
theorem same_touch (st : EvmState) (p n : Nat) : Same st (touchMemory st p n) := ⟨rfl, rfl, rfl⟩

/-- A small address survives the round trip through a word. -/
theorem toNat_ofNat_small {a : Nat} (h : a < 2 ^ 32) : (BitVec.ofNat 256 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- A number below `2^256` survives the round trip through a word. -/
theorem toNat_ofNat_lt {a : Nat} (h : a < 2 ^ 256) : (BitVec.ofNat 256 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- The value of a number literal. -/
theorem litValue_num (n : Nat) : litValue (.number n) = BitVec.ofNat 256 n := rfl

/-- Looking up a long-lived variable in `envOf σ` gives its store value. -/
theorem envOf_get {O : Oracles} (σ : Store) {x : String} (hx : x ∈ Γ) :
    VEnv.get (D := YD O) (envOf σ) x = some (σ (.var x)) := by
  simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

/-- Setting a memory slot does not change the variable environment. -/
theorem envOf_set_mem (σ : Store) (r : RegionName) (i : Nat) (v : U256) :
    envOf (σ.set (.mem r i) v) = envOf σ := by
  simp [envOf, Store.set, Γ]

end Proto
