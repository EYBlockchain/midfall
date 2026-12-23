# The weakest-precondition engine

What "WP" means in this project, what the engine consists of, and how a proof uses it.
Companion to [SPEC.md](SPEC.md) §4. The engine is reused from `formal/baseline`
(`Midfall/Yul/Wp.lean`, `WpX.lean`, `WpBridge.lean`, `WpTac.lean`, `LoopRule.lean`); the
signatures below were read from the copies in `formal/prototype/Proto/Engine/` (at commit a268dc8e).

## 1. The problem it solves

The Yul semantics we vendor is a relation:

```lean
Step D funs V st code res     -- "code, started with variables V in state st, can end in res"
```

A claim about emitted code is a claim about every derivation of that relation. Proving it
directly means inverting one semantic rule per statement by hand. For a block of thirty Yul lines
that is hundreds of proof lines that restate the code. The baseline did this and it is the main
reason its proofs are long.

A weakest-precondition function does the inversion mechanically. It walks the code and turns
"every run of this code ends in `Q`" into an ordinary logical formula about the starting state,
with no Yul left in it.

## 2. The idea, on one line of Yul

Code: `mstore(p, addmod(a, b, r))`. Goal `Q`: afterwards, the word at `p` is `(a + b) mod r`.

The weakest precondition is the weakest condition on the start state that guarantees `Q`.
Computing it goes inside out:

1. `addmod(a, b, r)` evaluates to the word `w = wAddmod a b r`, state unchanged.
2. `mstore(p, w)` gives the state `st' = storeWord st p w`.
3. So the precondition is `Q st'`, that is `loadWord st'.memory p = wAddmod a b r`.
4. That is closed by the lemma `loadWord_storeWord_same`.

Steps 1 to 3 are computation. Only step 4 is a proof, and it is about memory, not about Yul.

For `if iszero(lt(eval, r)) { revert(0, 0) }` followed by more code, the precondition is a
conjunction: if `eval < r`, the precondition of the rest; if not, `Q` of the reverted state.

## 3. The functions

One function per syntactic class, defined by mutual recursion on fuel (`Wp.lean`):

| Function | Code it handles | Postcondition `Q` is about |
| --- | --- | --- |
| `wpE` | one expression | the values and state, or a halt |
| `wpA` | an argument list, evaluated right to left as Yul does | the list of values |
| `wpS` | one statement | variables, state and outcome |
| `wpSS` | a statement list | the same |
| `wpL` | a loop, unrolled by fuel | the same |

Three properties of the definition matter:

- **Fuel.** `wp 0 = False`. A proof of `wp n … Q` therefore also says the code finishes within
  `n` steps. Fuel is a proof device, not EVM gas.
- **Stuck is `False`.** An unbound variable, a wrong number of arguments, a missing function: each
  makes the formula `False`. So a WP proof also says the code never gets stuck.
- **Demonic.** Where the semantics allows several results, the formula must hold for all of them.

Two parameters say how the things outside pure Yul behave:

| Parameter | Type | Role |
| --- | --- | --- |
| `B : BT D` | built-in transformer | What each opcode does: `B op args st Q` must imply `Q r` for every result `r` the dialect allows |
| `C : CT D` | call-summary table | For a Yul function already proved, its contract. A call then uses the contract and is not stepped into |

## 4. Precompiles and gas as functions: `Bfun`

`staticcall` and `gas()` are not determined by the Yul program. The semantics leaves them as
relations (`ExternalCalls`, `ExternalGas`). We instantiate both with functions:

```lean
def Bfun (c : ExternalCalls) (g : ExternalGas)
    (cf : CallRequest → EvmState → Option CallResponse) (gf : EvmState → U256) : BT (Bridge.Dialect c g)
```

`Bfun` evaluates the executable step function `execBuiltin cf gf`. Two theorems make it usable,
both under the hypothesis that the relations are the graphs of the functions:

- `Bfun_sound`: every result the semantics allows satisfies `Q`.
- `Bfun_live`: a result exists.

The function `cf` is arbitrary. The lowering theorem holds for every `cf`, which is why it needs
no assumption about the curve. The algebra theorem later assumes `cf` implements EIP-2537.

## 5. The two theorems that connect WP to the semantics

```lean
-- Wp.lean: if the formula holds, EVERY run ends in Q.
theorem wp_sound (hB : BSound D B) (hC : CSound D C) : … wpSS D B C n funs V st ss Q →
    ∀ V' st' o, ExecStmts D funs V st ss V' st' o → Q V' st' o

-- WpX.lean: if the formula holds, A run exists and ends in Q.
theorem wpSS_exists (hB : BLive D B) (hC : …) (h : wpSS D B C n funs V st ss Q) :
    ∃ V' st' o, ExecStmts D funs V st ss V' st' o ∧ Q V' st' o
```

Why both are needed: the headline claim is "the contract returns `true` if and only if the
Reference verifier accepts".

- `wp_sound` alone is satisfied by a program that has no run at all, since "every run" is then
  empty. It gives "returns `true` implies accept" and nothing in the other direction.
- `wpSS_exists` rules that out. It needs `BLive`, which holds for `Bfun` and fails for the open
  transformer that allows any precompile response (`Bopen_not_live`). This is the technical reason
  precompiles are functions here.

## 6. `Triple`: the judgement every block lemma uses

```lean
def Triple (O : Oracles) funs V st code Q : Prop :=
  (∀ V' st' o, ExecStmts (YD O) funs V st code V' st' o → Q V' st' o) ∧
  (∃ V' st' o, ExecStmts (YD O) funs V st code V' st' o ∧ Q V' st' o)

theorem Triple.of_wp (n : Nat) (h : wpSS (YD O) (BO O) (C0 O) n funs V st code Q) :
    Triple O funs V st code Q
```

One WP proof gives both halves. Rules built on it:

| Rule | Use |
| --- | --- |
| `Triple.conseq` | weaken the postcondition |
| `Triple.cons_wp` | step one statement by WP, continue with a `Triple` for the rest |
| `Triple.block_cons` | enter a `{ … }` block; variables declared inside are dropped on exit |
| `Triple.append` | run `c1` then `c2`; what `Prog.holds` (SPEC §5.5) is proved with |

## 7. Loops

A loop over a symbolic bound cannot be unrolled, so WP cannot compute its precondition. You supply
an invariant `Inv`, and the rule asks for one iteration:

```lean
-- LoopRule.lean: one iteration from any state satisfying Inv re-establishes Inv or ends in Q.
theorem allRuns_loop_wp (hB) (hC) (Inv) (Q)
    (hstep : ∀ V st, Inv V st → wpIter D B C n funs V st c post body Inv Q) :
    ∀ V st, Inv V st → ∀ V' st' o, ExecLoop D funs V st c post body V' st' o → Q V' st' o
```

`wpIter` is itself a WP goal, so the condition, body and post block are stepped by the tactic.
Example invariant for the evaluation loop: after `i` iterations the first `i` words are stored and
absorbed, and both cursors have advanced by `32 * i`.

The existing rule gives the all-runs half only. The existence half for loops (a run of `n`
iterations exists) is new work, and is the item the prototype is most likely to find hard.

## 8. The tactic `wp_run`

`wp_run` unfolds the WP functions on the goal until only facts about words and memory remain.

- It reduces with the kernel's evaluator, which is fast on concrete code.
- After each statement and each loop iteration the definition contains a marker (`Stop`) where
  reduction pauses. There the tactic names symbolic values and folds concrete ones to literals,
  so terms do not grow without bound.
- It evaluates a comparison only when both sides are concrete (a loop counter, an address). A
  comparison on symbolic memory or calldata is left as a case split for the proof.

What is left after `wp_run` is the block-specific part: the equations between slot values, and
the loop invariant.

## 9. How one block proof uses all of this

1. Unfold the emitter to a Yul tree.
2. Assume `Rep L D σ V st`: the state holds the store `σ` on the live slots.
3. Apply `Triple.of_wp` (or `Triple.cons_wp` up to a loop, then the loop rule).
4. `wp_run`. Each `mload` of a slot address becomes a store value through `Rep`.
5. Prove the leftover equations and frame facts.

## 10. Limits to keep in mind

- **Gas is not metered.** `gas()` returns whatever the gas function says and precompile calls do
  not run out of gas. On chain, "does not return `true`" also includes running out of gas.
- **Fuel must be large enough.** Too little fuel makes the goal `False`; it never makes a wrong
  statement provable.
- **Call summaries.** The baseline ran with an empty summary table, so every helper was inlined
  at every call. Populating the table, with the existence side condition `wp_exists` asks for, is
  part of our work.
- **Kernel reduction on symbolic words** can be slow or get stuck, which is why the tactic guards
  evaluation by concreteness.
