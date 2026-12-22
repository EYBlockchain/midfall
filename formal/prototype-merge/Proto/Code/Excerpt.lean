import Proto.Code.Sound

/-!
# Proto.Code.Excerpt: a real excerpt of the deployed verifier through the code type

## Purpose
Pushes lines 917–1009 of the deployed `Halo2VerifierFee12345B8.sol` main body (from
`let buf_len := transcript_init()` up to just before `buf_len := squeeze_to(buf_len, THETA_MPTR)`)
through the annotated code type: the IR value, its erasure against a hand transcription of the
Yul, the check (evaluated and kernel-checked), and the soundness theorem applied with no lemma
about the excerpt.

## Main definitions
* `excL`: the memory layout the excerpt touches: the transcript buffer `tr` (`0x80`, 308 words, up
  to `VK_DIGEST_MPTR`), the verifying-key digest `vk` (`0x2700`, 1 word), the advice commitments
  `adv` (`ADVICE_COMMS_MPTR_BASE = 0x91e0`, 15 points = 60 words).
* `cwI i`, `g1I i`: the bodies of `common_word` / `common_uncompressed_g1` annotated for a call
  site whose transcript cursor is at word `i`.
* `excF`: the helper table (declarations with their printed bodies, transcribed by hand).
* `excIR`: the excerpt as an IR value; `excYul`: the same lines transcribed by hand as a Yul AST.
* `excS0`: the static state at line 917 (`success`, `r` in scope; `r` known).

## Main statements
* `excIR_erase`: the erasure is the hand transcription.
* `excIR_ok`: the check accepts the excerpt (kernel-checked by `decide +kernel`).
* `excerpt_sound`: soundness for the excerpt, by `holds_of_check` alone.
* `excF_ok`: a function environment whose innermost scope declares the three helpers as
  printed satisfies `FunsOk`.

## Proof strategy
`rfl` / `decide +kernel` for the closed facts; `holds_of_check` for the rest.

## Assumptions
None beyond those of `holds_of_check`: `FunsOk` (discharged by `excF_ok` for a scope holding the
helpers) and the invariant at the start.

## References
Deployed contract lines 349–411 (helpers) and 917–1009 (excerpt); SPEC §5.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-! ### The layout -/

/-- The regions the excerpt touches. -/
def excRegion (r : RegionName) : Region :=
  if r = "tr" then ⟨0x80, 308⟩
  else if r = "vk" then ⟨0x2700, 1⟩
  else if r = "adv" then ⟨0x91e0, 60⟩
  else ⟨0, 0⟩

/-- The excerpt's layout. -/
def excL : Layout where
  region := excRegion
  bounded := by
    intro r
    simp only [excRegion]
    by_cases h1 : r = "tr" <;> by_cases h2 : r = "vk" <;> by_cases h3 : r = "adv" <;>
      simp [h1, h2, h3]

/-! ### Constants of the contract, as literals -/

/-- `BLS_P_HI`. -/
def bPHi : Nat := 0x1a0111ea397fe69a4b1ba7b6434bacd7
/-- `BLS_P_MINUS_ONE_LO`. -/
def bPLo : Nat := 0x64774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa
/-- `FR_MODULUS`. -/
def frMod : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
/-- The 128-bit mask `0xff…ff` (32 hex digits). -/
def mask128 : Nat := 0xffffffffffffffffffffffffffffffff

/-! ### Hand transcription of the printed Yul (helpers and excerpt) -/

section Yul
/-- A number literal. -/
abbrev yn (k : Nat) : Expr EVM.Op := .lit (.number k)
/-- A variable. -/
abbrev yv (x : String) : Expr EVM.Op := .var x
/-- A built-in call. -/
abbrev yb (o : EVM.Op) (as : List (Expr EVM.Op)) : Expr EVM.Op := .builtin o as
/-- `revert(0, 0)`. -/
abbrev yrev : Stmt EVM.Op := .exprStmt (yb .revert [yn 0, yn 0])

/-- Lines 349–352: `function transcript_init() -> buf_len { buf_len := TRANSCRIPT_MPTR }`. -/
def tiYul : List (Stmt EVM.Op) := [.assign ["buf_len"] (yn 0x80)]

/-- Lines 356–359: `function common_word(buf_len, word) -> ret { … }`. -/
def cwYul : List (Stmt EVM.Op) :=
  [.exprStmt (yb .mstore [yv "buf_len", yv "word"]),
   .assign ["ret"] (yb .add [yv "buf_len", yn 32])]

/-- The range check of one coordinate (lines 401–406). -/
def rangeYul (hi lo : String) : Stmt EVM.Op :=
  .cond (yb .iszero [yb .or [yb .lt [yv hi, yn bPHi],
    yb .and [yb .eq [yv hi, yn bPHi], yb .iszero [yb .gt [yv lo, yn bPLo]]]]]) [yrev]

/-- Lines 391–411: `function common_uncompressed_g1(buf_len, cptr) -> ret { … }`. -/
def g1Yul : List (Stmt EVM.Op) :=
  [.letDecl ["x_hi_word"] (some (yb .calldataload [yv "cptr"])),
   .letDecl ["x_lo"] (some (yb .calldataload [yb .add [yv "cptr", yn 0x20]])),
   .letDecl ["y_hi_word"] (some (yb .calldataload [yb .add [yv "cptr", yn 0x40]])),
   .letDecl ["y_lo"] (some (yb .calldataload [yb .add [yv "cptr", yn 0x60]])),
   .cond (yb .shr [yn 128, yv "x_hi_word"]) [yrev],
   .cond (yb .shr [yn 128, yv "y_hi_word"]) [yrev],
   .letDecl ["x_hi"] (some (yb .and [yv "x_hi_word", yn mask128])),
   .letDecl ["y_hi"] (some (yb .and [yv "y_hi_word", yn mask128])),
   rangeYul "x_hi" "x_lo",
   rangeYul "y_hi" "y_lo",
   .exprStmt (yb .calldatacopy [yv "buf_len", yv "cptr", yn 0x80]),
   .assign ["ret"] (yb .add [yv "buf_len", yn 0x80])]

/-- Lines 917–1009 of the main body, comments dropped. -/
def excYul : List (Stmt EVM.Op) :=
  [.letDecl ["buf_len"] (some (.call "transcript_init" [])),
   .assign ["buf_len"] (.call "common_word" [yv "buf_len", yb .mload [yn 0x2700]]),
   .block [
     .exprStmt (yb .mstore [yv "buf_len", yn 0]),
     .exprStmt (yb .mstore [yb .add [yv "buf_len", yn 0x20], yn 0]),
     .exprStmt (yb .mstore [yb .add [yv "buf_len", yn 0x40], yn 0]),
     .exprStmt (yb .mstore [yb .add [yv "buf_len", yn 0x60], yn 0]),
     .assign ["buf_len"] (yb .add [yv "buf_len", yn 0x80])],
   .block [
     .assign ["buf_len"] (.call "common_word" [yv "buf_len", yn 19]),
     .letDecl ["instance_cptr"] (some (yn 0x1ee4)),
     .forLoop [.letDecl ["instance_cptr_end"] (some (yb .add [yv "instance_cptr", yn 0x0260]))]
       (yb .lt [yv "instance_cptr", yv "instance_cptr_end"])
       [.assign ["instance_cptr"] (yb .add [yv "instance_cptr", yn 0x20])]
       [.letDecl ["inst_be"] (some (yb .calldataload [yv "instance_cptr"])),
        .assign ["success"] (yb .and [yv "success", yb .lt [yv "inst_be", yv "r"]]),
        .assign ["buf_len"] (.call "common_word" [yv "buf_len", yv "inst_be"])],
     .cond (yb .iszero [yv "success"]) [yrev]],
   .letDecl ["proof_cptr"] (some (yn 0x64)),
   .letDecl ["advice_walk"] (some (yn 0x91e0)),
   .forLoop [.letDecl ["end"] (some (yb .add [yv "proof_cptr", yn 0x0780]))]
     (yb .lt [yv "proof_cptr", yv "end"])
     []
     [.assign ["buf_len"] (.call "common_uncompressed_g1" [yv "buf_len", yv "proof_cptr"]),
      .exprStmt (yb .calldatacopy [yv "advice_walk", yv "proof_cptr", yn 0x80]),
      .assign ["advice_walk"] (yb .add [yv "advice_walk", yn 0x80]),
      .assign ["proof_cptr"] (yb .add [yv "proof_cptr", yn 0x80])]]
end Yul

/-! ### The helper table and the annotated instances -/

/-- The helper table: the declarations as printed. -/
def excF : Fns :=
  [("transcript_init", ⟨[], ["buf_len"], tiYul⟩),
   ("common_word", ⟨["buf_len", "word"], ["ret"], cwYul⟩),
   ("common_uncompressed_g1", ⟨["buf_len", "cptr"], ["ret"], g1Yul⟩)]

/-- The excerpt's context: no hand-proved blocks. -/
def excC : Ctx := ⟨excL, excF, fun _ => none⟩

/-- `x op y` shorthands for the IR. -/
abbrev av (x : String) : AExpr := .var x
/-- A literal. -/
abbrev al (k : Nat) : AExpr := .lit k
/-- `add`. -/
abbrev aadd (a b : AExpr) : AExpr := .op2 .add a b

/-- `transcript_init`'s body (no annotation needed). -/
def tiI : List ACode := [.assign "buf_len" (al 0x80)]

/-- `common_word`'s body at a call site whose cursor is word `i` of the transcript. -/
def cwI (i : Nat) : List ACode :=
  [.store (av "buf_len") "tr" i (av "word"), .assign "ret" (aadd (av "buf_len") (al 32))]

/-- The range check of one coordinate. -/
def rangeI (hi lo : String) : ACode :=
  .guard (.op1 .iszero (.op2 .or (.op2 .lt (av hi) (al bPHi))
    (.op2 .and (.op2 .eq (av hi) (al bPHi)) (.op1 .iszero (.op2 .gt (av lo) (al bPLo))))))

/-- `common_uncompressed_g1`'s body at a call site whose cursor is word `i` of the transcript:
    the `calldatacopy` writes `tr[i] … tr[i+3]`. -/
def g1I (i : Nat) : List ACode :=
  [.letE "x_hi_word" (.cd (av "cptr")),
   .letE "x_lo" (.cd (aadd (av "cptr") (al 0x20))),
   .letE "y_hi_word" (.cd (aadd (av "cptr") (al 0x40))),
   .letE "y_lo" (.cd (aadd (av "cptr") (al 0x60))),
   .guard (.op2 .shr (al 128) (av "x_hi_word")),
   .guard (.op2 .shr (al 128) (av "y_hi_word")),
   .letE "x_hi" (.op2 .and (av "x_hi_word") (al mask128)),
   .letE "y_hi" (.op2 .and (av "y_hi_word") (al mask128)),
   rangeI "x_hi" "x_lo",
   rangeI "y_hi" "y_lo",
   .copyCd (av "buf_len") "tr" i (av "cptr") 4,
   .assign "ret" (aadd (av "buf_len") (al 0x80))]

/-- Iteration `j` of the instance loop: instance `j` goes to transcript word `6 + j`. -/
def instBody (j : Nat) : List ACode :=
  [.letE "inst_be" (.cd (av "instance_cptr")),
   .assign "success" (.op2 .and (av "success") (.op2 .lt (av "inst_be") (av "r"))),
   .call false ["buf_len"] "common_word" [av "buf_len", av "inst_be"] (cwI (6 + j))]

/-- Iteration `j` of the advice loop: point `j` goes to transcript words `25 + 4j …` and to
    advice words `4j …`. -/
def advBody (j : Nat) : List ACode :=
  [.call false ["buf_len"] "common_uncompressed_g1" [av "buf_len", av "proof_cptr"] (g1I (25 + 4 * j)),
   .copyCd (av "advice_walk") "adv" (4 * j) (av "proof_cptr") 4,
   .assign "advice_walk" (aadd (av "advice_walk") (al 0x80)),
   .assign "proof_cptr" (aadd (av "proof_cptr") (al 0x80))]

/-- **The excerpt as an IR value.** -/
def excIR : List ACode :=
  [.call true ["buf_len"] "transcript_init" [] tiI,
   .call false ["buf_len"] "common_word" [av "buf_len", .load (al 0x2700) "vk" 0] (cwI 0),
   .block [
     .store (av "buf_len") "tr" 1 (al 0),
     .store (aadd (av "buf_len") (al 0x20)) "tr" 2 (al 0),
     .store (aadd (av "buf_len") (al 0x40)) "tr" 3 (al 0),
     .store (aadd (av "buf_len") (al 0x60)) "tr" 4 (al 0),
     .assign "buf_len" (aadd (av "buf_len") (al 0x80))],
   .block [
     .call false ["buf_len"] "common_word" [av "buf_len", al 19] (cwI 5),
     .letE "instance_cptr" (al 0x1ee4),
     .forN 19 [.letE "instance_cptr_end" (aadd (av "instance_cptr") (al 0x0260))]
       (.op2 .lt (av "instance_cptr") (av "instance_cptr_end"))
       (fun _ => [.assign "instance_cptr" (aadd (av "instance_cptr") (al 0x20))]) instBody,
     .guard (.op1 .iszero (av "success"))],
   .letE "proof_cptr" (al 0x64),
   .letE "advice_walk" (al 0x91e0),
   .forN 15 [.letE "end" (aadd (av "proof_cptr") (al 0x0780))]
     (.op2 .lt (av "proof_cptr") (av "end")) (fun _ => []) advBody]

/-- The static state at line 917: `success` and `r` in scope (the main body's long-lived
    variables, innermost first), `r = FR_MODULUS` known, `success` unknown (it was updated from
    calldata at line 871), every slot meaningful; not clean, no flags (the excerpt makes no
    precompile call). -/
def excS0 : SState := ⟨["success", "r"], [("r", BitVec.ofNat 256 frMod)], DSet.all, false, []⟩

/-! ### The closed facts -/

/-- **Erasure is the hand transcription.** -/
theorem excIR_erase : emitL excC.OT excIR = excYul := rfl

/-- The helper table's bodies are the erasures of the annotated instances (at any site). -/
theorem excF_bodies (i : Nat) :
    emitL excC.OT tiI = tiYul ∧ emitL excC.OT (cwI i) = cwYul ∧ emitL excC.OT (g1I i) = g1Yul :=
  ⟨rfl, rfl, rfl⟩

/-- **The check accepts the excerpt** (kernel evaluation). -/
theorem excIR_ok : accepts (checkL excC none excS0 0 excIR) = true := by
  decide +kernel

/-! ### Soundness, applied -/

/-- **Soundness for the excerpt.** From any state described by `excS0` (variables `success`, `r`
    with `r = FR_MODULUS`; memory described by `σ`), with a function environment declaring the
    three helpers as printed, every terminating run of lines 917–1009 ends as `semL excC env excIR`
    says (normally, or by `revert(0, 0)` exactly when the meaning rejects), and such a run exists;
    at every world and admissible oracle (the excerpt makes no precompile call: its sites are
    `[0, 0)`).

    No lemma about the excerpt is used: the proof is `holds_of_check` applied to `excIR_ok`, and
    the code is rewritten by `excIR_erase`. -/
theorem excerpt_sound (W : World) (ω : Oracle) (hω : W.Adm ω) (env : ExecEnv)
    (funs : FunEnv (DG W.calls W.gas)) (hF : FunsOk excF funs) (V : Vars) (σ : Store)
    (st : EvmState) (hI : Inv excL env excS0 σ V st) :
    ∃ R, TT funs V st (.stmts excYul)
      (PostW W excL env none 2 (fun ω' => semL excC env ω' excIR V σ) R 0 0 ω) := by
  obtain ⟨R, h⟩ := accepts_ok excIR_ok
  refine ⟨R, ?_⟩
  rw [← excIR_erase]
  exact holds_of_check W excC (fun _ _ h => by cases h) excIR excS0 R h 0 (by decide +kernel) env
    funs hF V σ st ω hω hI

/-- Lookup in a helper table and in the scope of its declarations agree. -/
theorem find_decl {c : ExternalCalls} {g : ExternalGas} :
    ∀ (F : Fns) (f : String) (sig : FnSig), F.lookup f = some sig →
      (F.map fun p => (p.1, p.2.decl (c := c) (g := g))).find? (fun p => p.1 = f) =
        some (f, sig.decl) := by
  intro F
  induction F with
  | nil => intro f sig h; cases h
  | cons p F ih =>
      intro f sig h
      obtain ⟨k, s⟩ := p
      simp only [List.lookup] at h
      by_cases hk : k = f
      · subst hk
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h
        simp
      · have hfk : (f == k) = false := by simp [Ne.symm hk]
        rw [hfk] at h
        simp only [List.map_cons, List.find?_cons, hk, decide_false]
        exact ih f sig h

/-- **The helpers' scope satisfies `FunsOk`**: a function environment whose innermost scope is the
    three helpers' declarations, as printed (what hoisting the contract's `function` definitions
    of lines 349–411 gives, if that scope declares nothing else under these names). -/
theorem excF_ok {c : ExternalCalls} {g : ExternalGas} (rest : FunEnv (DG c g)) :
    FunsOk excF ((excF.map fun p => (p.1, p.2.decl (c := c) (g := g))) :: rest) := by
  intro f sig h
  refine ⟨_, ?_, fun _ => rfl⟩
  simp only [lookupFun, find_decl excF f sig h]

end Proto.AC
