import Proto.Code.Instances

/-!
# Proto.Code.Opaque: a hand-proved block as an opaque table entry

## Purpose
Shows the table of hand-proved blocks with round 1's `readEvals_holds` as its entry: the entry's
code is round 1's block 3, its meaning is round 1's `readLoop` read through the code type's
variables and store, and its contract `OpaqueOk` is derived from `readEvals_holds`. A program
using the entry is then covered by the one soundness theorem.

## Main definitions
* `storeOf V σ`: round 1's store from the code type's variables and store.
* `readEntry L reg n cptr`: the table entry (code, precondition, post state, meaning).
* `readOT`: a table with the entry at index 0.

## Main statements
* `readOT_ok`: the table's contract, from `readEvals_holds`, at functional oracles.
* `opaqueDemo_sound`: a program using the entry (a check block, then the opaque loop) is sound.

## Proof strategy
Round 1's hypotheses are met by the store `storeOf V σ` with `D` the two variables (the memory
part of `Rep` is vacuous), since the precondition fixes the scope to `Γ`. Round 1's post
(`BlockPost`) gives the code type's `Post`: names and the known cursor from `post_ok`, the memory
invariant by `DInv.write` from the write read-back, the frame of the meaning, and `Unchanged`
outside the footprint (which lies inside the region interval the entry kills).

## Assumptions
Functional oracles: round 1's `Holds` is stated for `YD O`, that is a call relation that is the
graph of a function `O.call` and gas `ofFun O.gas`. The ordinary world `World.ordinary P gf` is
such a dialect (`Precompiles.oracles`), so the entry's contract holds there, and so does the
soundness of programs that use it. The entry resets the failure ghost (round 1's store has no
ghost), so `failure_monotone_of_check` is not claimed for programs using it.

## References
SPEC §5.7 (opaque blocks); round 1's `Proto.Blocks.ReadEvals`.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- Round 1's store: variables from `V`, memory slots from `σ`. -/
def storeOf (V : Vars) (σ : Store) : Store := fun
  | .var x => (look V x).getD 0
  | .mem r i => σ (.mem r i)

/-- The slots block 3 writes, as region words. -/
def readNew (reg : RegionName) (n : Nat) : List (RegionName × Nat) := (List.range n).map (reg, ·)

/-- **The table entry for block 3** (`n` evaluations of region `reg`, cursor at `cptr`).
    Precondition: the scope is exactly `Γ = [r, proof_cptr]`, `proof_cptr = cptr` is known, and
    round 1's `needs` hold. Post state: the cursor advanced, `reg[0..n-1]` meaningful. Meaning:
    round 1's `readLoop`, with the variables read back by `envOf`. -/
def readEntry (L : Layout) (reg : RegionName) (n cptr : Nat) : OEntry where
  code := readEvalsCode L reg n
  noFun := rfl
  pre S := decide (S.ns = Γ) && decide (look S.K "proof_cptr" = some (BitVec.ofNat 256 cptr)) &&
    (readEvalsSpec reg n cptr).sig.needs L
  post S := ⟨Γ, [("proof_cptr", BitVec.ofNat 256 (cptr + 32 * n))],
    S.D.write L (L.addr reg 0, 32 * n) (readNew reg n), false, []⟩
  sem env V σ := match (readEvalsSpec reg n cptr).sem env (storeOf V σ) with
    | .next σ' => .next (envOf σ') σ'
    | .reject => .reject

/-- The table: block 3 at index 0. -/
def readOT (L : Layout) (reg : RegionName) (n cptr : Nat) : OTable :=
  fun id => if id = 0 then some (readEntry L reg n cptr) else none

/-- A two-entry environment is `envOf` of its store. -/
theorem envOf_storeOf {V : Vars} (σ : Store) (h : V.map Prod.fst = Γ) : envOf (storeOf V σ) = V := by
  match V, h with
  | [(a, u), (b, w)], h =>
      simp only [Γ, List.map_cons, List.map_nil, List.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      simp [envOf, storeOf, Γ, look_cons]

/-- **The table's contract, from round 1's `readEvals_holds`.** In the ordinary world, the entry
    meets `OpaqueOk`: from a state the invariant describes and meeting the precondition, every run
    of block 3 ends as the entry's meaning says at its post state, and such a run exists.

    Hypotheses: none beyond the world being ordinary (functional oracles, forced by `Holds`).
    Does not say anything at a relational call or gas oracle. -/
theorem readOT_ok (L : Layout) (reg : RegionName) (n cptr : Nat) (P : Precompiles)
    (gf : EvmState → U256) : OpaqueOk (World.ordinary P gf) L (readOT L reg n cptr) := by
  -- Strategy: see the module header.
  let O := P.oracles gf
  intro id e he funs env fs S σ V st hpre hI
  have he' : e = readEntry L reg n cptr := by
    by_cases hid : id = 0
    · simp only [readOT, hid, ite_true, Option.some.injEq] at he; exact he.symm
    · simp [readOT, hid] at he
  subst he'
  obtain ⟨hns, hnd, hK, hD, hlive, henv, _⟩ := hI
  simp only [readEntry, Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨hS, hpc⟩, hneeds⟩ := hpre
  rw [hS] at hns
  let σv := storeOf V σ
  have hV : V = envOf σv := (envOf_storeOf σ hns).symm
  have hRep : Rep L [.var "r", .var "proof_cptr"] σv V st :=
    ⟨fun r i h => by simp at h, hV, hlive⟩
  have hpre' : ∀ p ∈ (readEvalsSpec reg n cptr).sig.pre, σv p.1 = p.2 := by
    intro p hp
    simp only [readEvalsSpec, List.mem_singleton] at hp
    subst hp
    simp [σv, storeOf, hK _ _ hpc]
  have T := (triple_iff_TT O funs V st _ _).mp
    (readEvals_holds L reg n cptr hneeds O funs [.var "r", .var "proof_cptr"] σv V st
      (fun x hx => hx) hpre' hRep)
  refine T.conseq ?_
  intro V' st' o hq
  simp only [BlockPost] at hq
  rw [henv] at hq
  show Post L env fs S.ns.length (match (readEvalsSpec reg n cptr).sem env (storeOf V σ) with
    | .next σ' => .next (envOf σ') σ'
    | .reject => .reject) ⟨some (readEntry L reg n cptr |>.post S), none⟩ V' st' o
  cases hs : (readEvalsSpec reg n cptr).sem env (storeOf V σ) with
  | reject => rw [hs] at hq; exact hq
  | next σ' =>
      rw [hs] at hq
      obtain ⟨ho, hl, he', hV', hw, hun⟩ := hq
      refine ⟨ho, hV', _, rfl, by rw [hS]; exact Nat.le_refl _, by simp [envOf, readEntry, Function.comp_def],
        by simp [readEntry, Γ], ?_, ?_, hl, he', FlagInv.none _ _ _ rfl rfl⟩
      · -- the known cursor, from `post_ok`
        have hpost := (readEvalsSpec reg n cptr).post_ok env σv σ' hpre' hs _
          (List.mem_singleton_self _)
        intro x v hx
        simp only [readEntry, look_cons] at hx
        by_cases h : "proof_cptr" = x
        · subst h
          simp only [ite_true, Option.some.injEq] at hx
          subst hx
          simp only [envOf, Γ, List.map_cons, List.map_nil, look_cons]
          simpa using hpost
        · simp [h, look] at hx
      · -- memory, by `DInv.write`
        refine DInv.write hD ?_ ?_ ?_
        · intro a ha
          refine hun a ?_
          rintro ⟨iv, hiv, h1, h2⟩
          simp only [Sig.footprint, readEvalsSpec, List.append_nil, List.filterMap_append,
            List.mem_append, List.filterMap_map, List.mem_filterMap, List.mem_range,
            Function.comp_def, Slot.bytes, Option.some.injEq, List.filterMap_cons,
            List.filterMap_nil, List.not_mem_nil, or_false] at hiv
          obtain ⟨j, hj, rfl⟩ := hiv
          simp only [Layout.addr] at h1 h2 ha
          omega
        · intro p hp
          simp only [readNew, List.mem_map, List.mem_range] at hp
          obtain ⟨j, hj, rfl⟩ := hp
          exact hw reg j (by simp [readEvalsSpec, hj])
        · intro r i hri
          refine (readEvalsSpec reg n cptr).frame env σv σ' hs (.mem r i) ?_
          simp only [readEvalsSpec, List.mem_append, List.mem_map, List.mem_range,
            List.mem_singleton, reduceCtorEq, or_false, not_exists, not_and]
          intro j hj he
          cases he
          exact hri (by simp [readNew, hj])

/-! ### A program using the entry -/

/-- The context: example layout, no helpers, block 3 (4 evaluations at `0x64`) as entry 0. -/
def demoC : Ctx := ⟨exLayout, [], readOT exLayout "evals" 4 0x64⟩

/-- Block 2 (check one word into `out[1]`), then the hand-proved block 3. -/
def demoIR : List ACode := checkA exLayout 4 ("out", 1) ++ [.opaque 0]

/-- The erasure is round 1's block 2 followed by round 1's block 3. -/
theorem demoIR_erase : emitL demoC.OT demoIR = checkCode exLayout 4 ("out", 1) ++ readEvalsCode exLayout "evals" 4 :=
  rfl

/-- The check accepts the program (the entry's precondition is met after block 2). -/
theorem demoIR_ok : accepts (checkL demoC none (start0 0x64) 0 demoIR) = true := by decide +kernel

/-- **Soundness of a program with a hand-proved block**, by `holds_ordinary` and `readOT_ok`, in
    the ordinary world. -/
theorem opaqueDemo_sound (P : Precompiles) (gf : EvmState → U256) (env : ExecEnv)
    (funs : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun gf))) (V : Vars) (σ : Store)
    (st : EvmState) (hI : Inv exLayout env (start0 0x64) σ V st) :
    ∃ R, TT funs V st (.stmts (checkCode exLayout 4 ("out", 1) ++ readEvalsCode exLayout "evals" 4))
      (Post exLayout env none 2 (semL demoC env (Oracle.ordinary P) demoIR V σ) R) := by
  obtain ⟨R, h⟩ := accepts_ok demoIR_ok
  refine ⟨R, ?_⟩
  rw [← demoIR_erase]
  exact holds_ordinary P gf demoC (readOT_ok exLayout "evals" 4 0x64 P gf) demoIR _ R h 0 rfl env
    funs (fun _ _ h => by cases h) V σ st hI

end Proto.AC
