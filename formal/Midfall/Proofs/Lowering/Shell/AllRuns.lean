import Midfall.Proofs.Lowering.Shell.Blocks

/-!
# Midfall.Proofs.Lowering.Shell.AllRuns: if one run returns `true`, every run does

## Purpose
`Contract.Accepts` says that **some** run of the contract returns `true`. A run is not unique: the
model lets `gas()` report any word, and the semantics is a relation. This file closes the gap: for a
linked contract of the generator, if some run returns `true`, then every run of the same call halts
returning `true`. So "the contract returns `true`" can be read without "some". Layer: the lowering
proofs (SPEC §3, §12).

## Main definitions
* `AllK funs V st ss K`: every run of the statements `ss` returns `true`, or ends normally in a
  state where `K` holds. It is to "every run" what `AccK` (`Shell/Rules.lean`) is to "some run".

## Main statements
* `blocks_every`: if the meaning of the main code returns the word 1, every run of the two generated
  blocks returns `true`.
* `every_run_returns_true`: if the contract can return `true` on a call, every run of that call
  returns `true`.

## Proof strategy
`accepts_iff_blocks` says what an accepted call satisfies: no value, the selector, solc's nine
checks. With these facts every test of the shell goes one way, so the shell is walked once more, now
for all runs at once: each `if` is skipped, the `switch` takes the `verifyProof` arm. The two blocks
are the lowering theorem's: `main_triple` speaks of every run of the main block already.

The rules here go in one direction only (from the rest of the program to the whole). The walk of an
accepted call needs no other.

## Assumptions
None beyond those of `shell_lowering`: the facts about the generator's output, and the linked key.

## Not covered
* A run that never ends. The semantics is big-step: it speaks of runs that end. One exists, by
  `Contract.Accepts`.
* The world where precompile calls may fail. There the claim is false: with little gas a call that
  can return `true` may also reject. `Statements.SoundDespiteFailures` is what holds there.
* How a call that is not accepted ends.

## References
SPEC §2.2, §12. `Midfall.Statements.EveryRunAgrees`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul
open Midfall.Spec (Artifacts Call GenInput)

/-! ### The rules -/

section
variable {c : ExternalCalls} {g : ExternalGas} {funs : FunEnv (DG c g)} {V : VEnv (DG c g)}
  {st : EvmState} {K : VEnv (DG c g) → EvmState → Prop} {ss : List (Stmt EVM.Op)}

/-- **Every run of the statements returns `true`, or ends normally where `K` holds.** No run ends in
    another way: none reverts, and none leaves by `break`, `continue` or `leave`. -/
def AllK (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState) (ss : List (Stmt EVM.Op))
    (K : VEnv (DG c g) → EvmState → Prop) : Prop :=
  ∀ V' st' o, Step (DG c g) funs V st (.stmts ss) (.sres V' st' o) →
    (o = .halt ∧ ReturnsTrue st') ∨ (o = .normal ∧ K V' st')

/-- No statement left. -/
theorem allK_nil (h : K V st) : AllK funs V st [] K := by
  intro V' st' o hr
  cases hr
  exact Or.inr ⟨rfl, h⟩

/-- **The first statement, then the rest**: every run of the first statement returns `true`, or ends
    normally in a state from which every run of the rest is good. -/
theorem allK_cons {s : Stmt EVM.Op}
    (h : ∀ V' st' o, Step (DG c g) funs V st (.stmt s) (.sres V' st' o) →
      (o = .halt ∧ ReturnsTrue st') ∨ (o = .normal ∧ AllK funs V' st' ss K)) :
    AllK funs V st (s :: ss) K := by
  intro V' st' o hr
  cases hr with
  | seqCons h1 h2 =>
      rcases h _ _ _ h1 with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h _ _ _ h2
  | seqStop h1 hne =>
      rcases h _ _ _ h1 with h | ⟨h, _⟩
      · exact Or.inl h
      · exact absurd h hne

/-- A statement that always ends normally in one state. -/
theorem allK_step {s : Stmt EVM.Op} {V1 : VEnv (DG c g)} {st1 : EvmState}
    (h : ∀ r, Step (DG c g) funs V st (.stmt s) r → r = .sres V1 st1 .normal)
    (hk : AllK funs V1 st1 ss K) : AllK funs V st (s :: ss) K :=
  allK_cons fun _ _ _ hr => by cases h _ hr; exact Or.inr ⟨rfl, hk⟩

/-- A list split in two. -/
theorem allK_append {a b : List (Stmt EVM.Op)} :
    ∀ {V : VEnv (DG c g)} {st : EvmState},
      AllK funs V st a (fun V' st' => AllK funs V' st' b K) → AllK funs V st (a ++ b) K := by
  -- Induction on the first list. The first statement's runs are read off the whole list's.
  induction a with
  | nil =>
      intro V st h
      rcases h _ _ _ Step.seqNil with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h
  | cons s a ih =>
      intro V st h
      refine allK_cons fun V' st' o hr => ?_
      by_cases ho : o = .normal
      · subst ho
        exact Or.inr ⟨rfl, ih fun V'' st'' o'' hr' => h _ _ _ (Step.seqCons hr hr')⟩
      · rcases h _ _ _ (Step.seqStop hr ho) with h | ⟨h, _⟩
        · exact Or.inl h
        · exact absurd h ho

/-- `let x := e`, where `e` evaluates to exactly `v` and leaves the state as it is. -/
theorem allK_let {x : String} {e : Expr EVM.Op} {v : U256} (he : Ex funs V st e v)
    (hk : AllK funs ((x, v) :: V) st ss K) : AllK funs V st (.letDecl [x] (some e) :: ss) K := by
  refine allK_step (fun r h => ?_) hk
  cases h with
  | letVal h1 _ => cases (he _).1 h1; rfl
  | letHalt h1 => cases (he _).1 h1

/-- `mstore(p, v)`. -/
theorem allK_mstore {a b : Expr EVM.Op} {p v : U256} (ha : Ex funs V st a p)
    (hb : Ex funs V st b v)
    (hk : AllK funs V { touchMemory st p.toNat 32 with memory := storeWord st.memory p.toNat v }
      ss K) :
    AllK funs V st (.exprStmt (.builtin .mstore [a, b]) :: ss) K := by
  have hab := Exs.cons ha (Exs.cons hb Exs.nil)
  refine allK_step (fun r h => ?_) hk
  cases h with
  | exprStmt h =>
      cases h with
      | builtinOk h1 h2 =>
          cases (hab _).1 h1
          cases (builtin_local rfl _ _ _).1 h2; rfl
  | exprStmtHalt h =>
      cases h with
      | builtinHalt h1 h2 =>
          cases (hab _).1 h1
          cases (builtin_local rfl _ _ _).1 h2
      | builtinArgsHalt h1 => cases (hab _).1 h1

/-- **A block**: its statements run with the block's own functions in scope; what follows sees the
    outer variables. -/
theorem allK_block {b : List (Stmt EVM.Op)}
    (h : AllK (hoist (DG c g) b :: funs) V st b fun V' st' => AllK funs (restore V V') st' ss K) :
    AllK funs V st (.block b :: ss) K :=
  allK_cons fun _ _ _ hr => by cases hr with | block hr => exact h _ _ _ hr

/-- `if e { b }` with `e` equal to 0: the body does not run. -/
theorem allK_skip {e : Expr EVM.Op} {b : List (Stmt EVM.Op)} {v : U256} (he : Ex funs V st e v)
    (hv : v = 0) (hk : AllK funs V st ss K) : AllK funs V st (.cond e b :: ss) K := by
  refine allK_step (fun r h => ?_) hk
  cases h with
  | ifTrue h1 h2 _ => cases (he _).1 h1; exact absurd hv h2
  | ifFalse h1 _ => cases (he _).1 h1; rfl
  | ifHalt h1 => cases (he _).1 h1

/-- `if e { b }` with `e` not 0: the body runs. -/
theorem allK_enter {e : Expr EVM.Op} {b : List (Stmt EVM.Op)} {v : U256} (he : Ex funs V st e v)
    (hv : v ≠ 0)
    (h : AllK (hoist (DG c g) b :: funs) V st b fun V' st' => AllK funs (restore V V') st' ss K) :
    AllK funs V st (.cond e b :: ss) K :=
  allK_cons fun _ _ _ hr => by
    cases hr with
    | ifTrue h1 _ h3 => cases (he _).1 h1; cases h3 with | block hr => exact h _ _ _ hr
    | ifFalse h1 h2 => cases (he _).1 h1; exact absurd h2 hv
    | ifHalt h1 => cases (he _).1 h1

/-- `switch e …`: the selected block. -/
theorem allK_switch {e : Expr EVM.Op} {cs : List (Literal × Block EVM.Op)}
    {d : Option (Block EVM.Op)} {v : U256} (he : Ex funs V st e v)
    (h : AllK funs V st (.block (selectSwitch (DG c g) v cs d) :: ss) K) :
    AllK funs V st (.switch e cs d :: ss) K := by
  refine allK_cons fun V' st' o hr => ?_
  cases hr with
  | switchExec h1 h2 =>
      cases (he _).1 h1
      by_cases ho : o = .normal
      · subst ho
        exact Or.inr ⟨rfl, fun V'' st'' o'' hr' => h _ _ _ (Step.seqCons h2 hr')⟩
      · rcases h _ _ _ (Step.seqStop h2 ho) with h | ⟨h, _⟩
        · exact Or.inl h
        · exact absurd h ho
  | switchHalt h1 => cases (he _).1 h1

/-- **The decoder of one argument is passed** when the argument's four checks hold. -/
theorem allK_arg {cd : List UInt8} (hcd : st.env.calldata = cd) {h s : Nat} (hh : h < 100)
    (ho : ArgOk cd (4 + h) s) (hk : AllK funs V st ss K) :
    AllK funs V st (.block (emitL (argCode h s)) :: ss) K := by
  -- Strategy: the seven statements in order; the four conditions are those of `ArgOk`.
  have hrest : ∀ V1 V2 V3 : String × U256, restore V (V1 :: V2 :: V3 :: V) = V := fun _ _ _ => by
    simp only [restore, List.length_cons]
    rw [show V.length + 1 + 1 + 1 - V.length = 3 by omega]; rfl
  have hhead : (BitVec.ofNat 256 4 + BitVec.ofNat 256 h).toNat = 4 + h := by
    rw [← BitVec.ofNat_add]; exact toNat_ofNat_small (by omega)
  have h1 : ("shell_length" = "shell_pos") = False := by decide
  obtain ⟨o1, o2, o3, o4⟩ := ho
  let σ : Store := fun _ => 0
  refine allK_block ?_
  simp only [argCode, emitL, ACode.emit, List.cons_append, List.nil_append]
  refine allK_let (AExpr.ex σ _ rfl) (allK_skip (AExpr.ex σ _ (by simp [AExpr.plain, look_cons])) ?_
    (allK_let (AExpr.ex σ _ (by simp [AExpr.plain, look_cons]))
      (allK_skip (AExpr.ex σ _ (by simp [AExpr.plain, look_cons])) ?_
        (allK_let (AExpr.ex σ _ (by simp [AExpr.plain, look_cons]))
          (allK_skip (AExpr.ex σ _ (by simp [AExpr.plain, look_cons])) ?_
            (allK_skip (AExpr.ex σ _ (by simp [AExpr.plain, look_cons])) ?_
              (allK_nil (by rw [hrest]; exact hk))))))))
  all_goals
    simp only [AExpr.eval, Op1.eval, Op2.eval, look_cons, hcd, hhead, ite_true, h1, ite_false,
      Option.getD_some, b2w_eq_zero, decide_eq_false_iff_not, Bool.not_eq_false, ult_eq_false]
  · exact o1
  · exact o2
  · exact o3
  · exact o4

/-- **The decoder is passed** when its nine checks hold. -/
theorem allK_decoder {cd : Midfall.Bytes} (hcd : st.env.calldata = cd.data.toList)
    (ho : DecoderOk cd) (hk : AllK funs V st ss K) :
    AllK funs V st (Midfall.Spec.Shell.abiDecodeVerifyProof ++ ss) K := by
  rw [decoder_eq, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
  refine allK_skip (AExpr.ex (fun _ => 0) _ rfl) ?_
    (allK_arg hcd (by omega) ho.2.1 (allK_arg hcd (by omega) ho.2.2 hk))
  simp only [AExpr.eval, Op2.eval, b2w_eq_zero, hcd]
  exact ho.1

end

/-! ### The two blocks -/

section
variable {I : GenInput} {A : Artifacts} {fmp : U256} {W : ExecEnv} {H : Midfall.Halo2.Hash}
  {call : Call}

/-- **If the meaning returns the word 1, every run of the two blocks returns `true`**, and none gets
    past the main block. Reading guide:
    * Statement: in the ordinary world, let the first block's condition be 0 and let the meaning of
      the main code return the word 1. Then every run of the first block, the binding of `vk` and
      the main block, from the state the shell leaves, halts returning `true`; what follows (`ss`)
      never runs.
    * Hypotheses: as `blocks_complete`, whose counterpart for all runs this is.
    * Used by `every_run_returns_true`. -/
theorem blocks_every (P : Precompiles) (hm : MainChecked I A) (h : HeadChecked A)
    {e : AExpr} (he : A.headCode = [.ifNZ e [.revert0]]) (hl : Midfall.Spec.Linked A W)
    (hv : e.eval (Midfall.Spec.Shell.callState W H call).env Midfall.Spec.Shell.headVars
      (Midfall.Spec.Shell.entryStore A.ctx.L fmp) = 0) {σ' : Store}
    (hr : semL A.ctx (Midfall.Spec.Shell.callState W H call).env (Oracle.ordinary P) A.code
      (Midfall.Spec.Shell.entryVars W) (Midfall.Spec.Shell.entryStore A.ctx.L fmp) =
        .returned 1 σ') {ss : List (Stmt EVM.Op)}
    {K : VEnv (DG (ordinaryCalls P) ExternalGas.any) → EvmState → Prop} :
    AllK (c := ordinaryCalls P) (g := ExternalGas.any) [[], [], []] Midfall.Spec.Shell.headVars
      (shellState fmp W H call) (.block A.headGuard ::
        .letDecl ["vk"] (some (.builtin .loadimmutable
          [.lit (.string Midfall.Spec.vkImmutableKey)])) :: .block A.main :: ss) K := by
  -- Strategy: the guard is skipped, in a state with the same memory (`Same`); from there
  -- `main_triple` gives the ending of every run of the main block.
  obtain ⟨R, hR⟩ := h.checked
  obtain ⟨R', hR'⟩ := hm.checked
  obtain ⟨n, hn⟩ := hm.sites
  rw [he] at hR
  rw [show A.headGuard = [.cond e.toYul [revertYul]] by rw [h.block, he]; rfl]
  have hE := (inv_headEntry (fmp := fmp) (W := W) (H := H) (call := call) hm).eok
    (c := ordinaryCalls P) (g := ExternalGas.any) ([] :: [[], [], []]) (guard_ok hR)
  have hrV : ∀ V : Vars, restore (D := DG (ordinaryCalls P) ExternalGas.any) V V = V := fun V => by
    simp [restore]
  refine allK_block (allK_cons fun V1 st1 o hs => ?_)
  cases hs with
  | ifTrue h1 h2 _ =>
      obtain ⟨_, h1, _⟩ := (hE _ (Same.refl _)).1 _ h1
      cases h1; exact absurd hv h2
  | ifHalt h1 => obtain ⟨_, h1, _⟩ := (hE _ (Same.refl _)).1 _ h1; cases h1
  | ifFalse h1 _ =>
      obtain ⟨_, h1, hs⟩ := (hE _ (Same.refl _)).1 _ h1
      cases h1
      refine Or.inr ⟨rfl, allK_nil ?_⟩
      rw [hrV]
      refine allK_let ex_vk (allK_cons fun V2 st2 o hrun => Or.inl ?_)
      obtain ⟨Vb, ω', hω', hp⟩ := (main_triple (World.ordinaryAny P) hm hl hR' hn
        (ω := Oracle.ordinary P) rfl hs [[], [], []]).1 _ _ _ hrun
      have hω' : ω' = Oracle.ordinary P := hω'
      subst hω'
      rw [hr] at hp
      exact ⟨hp.1, hp.2.1⟩

/-- **If one run returns `true`, every run does.** Reading guide:
    * Statement: for an output `A` with the facts `f`, linked to its key in the chain state `W`: if
      some run of the contract on `call` returns the ABI word `true`, then every run of the contract
      on that call halts, returning the ABI word `true`. Runs differ in what `gas()` reports.
    * Hypotheses: as `shell_lowering`.
    * It does not say: anything about runs that do not end, or about a world where precompile calls
      may fail (the file's docstring says why).
    * Used by `everyRunAgrees_of_facts`. -/
theorem every_run_returns_true (f : GenFacts I A) (P : Precompiles)
    (hl : Midfall.Spec.Linked A W) (hacc : Midfall.Spec.Contract.Accepts A fmp W P H call)
    (V' : List (String × U256)) (st' : EvmState) (o : Outcome)
    (hrun : Run (evmWithExternal (ordinaryCalls P) ExternalCreates.none ExternalGas.any)
      (Midfall.Spec.Shell.code A fmp) (Midfall.Spec.Shell.callState W H call) V' st' o) :
    o = .halt ∧ st'.halted = some (.ret, Midfall.Spec.abiTrue) := by
  -- Strategy: (1) what the accepting run says about the call and the meaning; (2) with it, walk the
  -- shell for all runs: prologue, dispatcher, value check, decoder; (3) the two blocks.
  -- (1)
  obtain ⟨e, he⟩ := f.head.shape
  obtain ⟨hv, ⟨h4, hsel⟩, hd, hb⟩ :=
    (accepts_iff_blocks (ordinaryCalls P) ExternalGas.any A fmp W H call hl.notOne).1 hacc
  obtain ⟨h0, ω, σ', hω, -, hr⟩ :=
    blocks_sound (World.ordinaryAny P) ⟨_, rfl⟩ f.main f.head he hl hb
  have hω : ω = Oracle.ordinary P := hω
  subst hω
  -- (2)
  suffices h : AllK (c := ordinaryCalls P) (g := ExternalGas.any) [] []
      (Midfall.Spec.Shell.callState W H call) [.block (Midfall.Spec.Shell.code A fmp)]
      fun _ _ => False by
    by_cases ho : o = .normal
    · subst ho
      rcases h _ _ _ (Step.seqCons hrun Step.seqNil) with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h.elim
    · rcases h _ _ _ (Step.seqStop hrun ho) with h | ⟨h, _⟩
      · exact h
      · exact absurd h ho
  have hfmp : Ex (c := ordinaryCalls P) (g := ExternalGas.any) [[]] []
      (Midfall.Spec.Shell.callState W H call) (.lit (.number fmp.toNat)) fmp := by
    have h := Ex.lit (c := ordinaryCalls P) (g := ExternalGas.any) (funs := [[]]) (V := [])
      (st := Midfall.Spec.Shell.callState W H call) (.number fmp.toNat)
    rwa [show litValue (.number fmp.toNat) = fmp from by simp [litValue]] at h
  refine allK_block ?_
  show AllK [[]] [] _ (.exprStmt (.builtin .mstore [.lit (.number 64), .lit (.number fmp.toNat)]) ::
    .cond (AExpr.toYul (.op1 .iszero (.op2 .lt .cdsize (.lit 4))))
      [.letDecl ["shell_selector"] (some (AExpr.toYul (.op2 .shr (.lit 224) (.cd (.lit 0))))),
       .switch (.var "shell_selector")
         [(.number Midfall.Spec.selectorVerifyProof,
            Midfall.Spec.Shell.verifyProofArm A.headGuard A.main),
          (.number Midfall.Spec.selectorAuthorizedVk, Midfall.Spec.Shell.getterArm)]
         (some [])] :: [revertYul]) _
  refine allK_mstore (Ex.lit _) hfmp ?_
  change AllK [[]] [] (shellState fmp W H call) _ _
  have hlen : (BitVec.ofNat 256 call.calldata.data.toList.length).toNat =
      call.calldata.data.toList.length := toNat_ofNat_lt call.size_lt
  refine allK_enter (AExpr.ex (fun _ => 0) _ rfl) ?_ (allK_let (AExpr.ex (fun _ => 0) _ rfl)
    (allK_switch (Ex.var (by rw [look_cons]; rfl)) (allK_block ?_)))
  · -- the calldata has at least four bytes
    have hshort : AExpr.eval (shellState fmp W H call).env [] (fun _ => 0)
        (.op1 .iszero (.op2 .lt .cdsize (.lit 4))) = 0 ↔
          ¬ 4 ≤ call.calldata.data.toList.length := by
      simp only [AExpr.eval, Op1.eval, Op2.eval, b2w_eq_zero, decide_eq_false_iff_not, ult_eq_false]
      rw [← hlen]; exact Iff.rfl
    exact fun h => hshort.1 h h4
  -- the selector is that of `verifyProof`
  have hs : AExpr.eval (shellState fmp W H call).env [] (fun _ => 0)
      (.op2 .shr (.lit 224) (.cd (.lit 0))) = BitVec.ofNat 256 Midfall.Spec.selectorVerifyProof :=
    hsel
  rw [hs]
  show AllK [[], [], []] Midfall.Spec.Shell.headVars _ (Midfall.Spec.Shell.callvalueCheck ++
    (Midfall.Spec.Shell.abiDecodeVerifyProof ++ (.block A.headGuard ::
      .letDecl ["vk"] (some (.builtin .loadimmutable
        [.lit (.string Midfall.Spec.vkImmutableKey)])) ::
      .block A.main :: Midfall.Spec.Shell.returnFalse))) _
  exact allK_skip (Ex.builtin Exs.nil rfl rfl) hv
    (allK_decoder (cd := call.calldata) rfl hd
      -- (3)
      (blocks_every P f.main f.head he hl h0 hr))

end

end Midfall.Proofs.Lowering
