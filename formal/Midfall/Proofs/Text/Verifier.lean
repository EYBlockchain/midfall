import Midfall.Proofs.Text.Code
import Midfall.Gen.Shell
import Midfall.Proofs.Text.Link

/-!
# Midfall.Proofs.Text.Verifier: the text of the verifier reads back as its trees

## Purpose
The first half of the statement `PrintedText`, for the printing functions: if the lines
`shellLines P main` pass the generator's test `printable`, then the reader of `Midfall.Spec.Text`
finds in their text the constants, the tokens of the argument guard and the tokens of the main
block. Layer 6 (`Proofs`) of SPEC §5.3.

## Main definitions
None.

## Main statements
* `code_shellLines`: the lines of the contract that say something, in the groups the reader looks
  for.
* `readVerifier_shell`: the theorem.

## Proof strategy
`code_shellLines` rewrites the contract part by part: comments leave nothing, the fixed lines stay
as they are (`decide` on short strings), the three assembly bodies and the constants stay
symbolic. `readVerifier_shell` then runs the reader: each step is one lemma of
`Midfall.Proofs.Text.Code`. The probe is recognised because its tree is the reader's `probe`, after
the layout guard in the layout `raised`, by evaluation (`isProbe_probeCst`).

## Assumptions
None. The hypotheses of `readVerifier_shell` are the version of the contract (a key contract of its
own, the quotient in place, no logs), which is the one `readVerifier` reads, and `printable`, which
the generator can run.

## References
SPEC §9, "Text to tree"; PLAN §3 decisions 59 and 75; `docs/SKELETON.md` §10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text
open YulSemantics YulSemantics.EVM Midfall.Ir Midfall.Spec.Text Midfall.Gen
open Tok (ident punct)
variable {T : Table}

/-- One fixed line before others. -/
theorem fixedL_one (s : String) (ls : List SolLine) : fixedL [s] ++ ls = .fixed s :: ls := rfl

/-- **The section of the constants**: comments, the key's address, constants, the key's hash,
    constants. -/
theorem constLines_split (p : LayoutPlan) {h : Pins} (hv : h.vkCodehash.isSome)
    (hq : h.quotient = none) :
    ∃ A B C, constLines p h = A ++
      (fixedL ["    address public immutable AUTHORIZED_VK;"] ++ (B ++
      (fixedL ["    bytes32 internal constant EXPECTED_VK_CODEHASH = \
        bytes32(EXPECTED_VK_CODEHASH_WORD);"] ++ C))) ∧
      Decls A ∧ constTable A = [] ∧ Decls B ∧ Decls C := by
  obtain ⟨vk, hv⟩ := Option.isSome_iff_exists.1 hv
  refine ⟨docL 4 ?l₁, remarks ?l₂ ++ [decimal ?n₁ ?v₁, decimal ?n₂ ?v₂, word64 ?n₃ ?v₃], ?C, ?eq,
    ⟨decl_docL, constTable_docL _ _, ?_, ?_⟩⟩
  case eq =>
    simp only [constLines, pinLines, hv, hq, fixedL_one, List.append_assoc,
      List.cons_append, List.nil_append]
    rfl
  all_goals simp only [Decls_append, Decls_cons, Decls_nil, decl_blank, and_true, remarks,
    addr, addr4, word64, decimal, decl_const, show ∀ ls, Decls (cmtL 4 ls) from fun _ => decl_cmtL,
    cursorLines, keyMapLines, slotLines, windowLines, commsLines, modulusLines]

/-- The `require` of the constructor, written out. -/
theorem requirePinned_vk : requirePinned "authorizedVk" "VK" "invalid vk" = fixedL
    ["        require(", "            authorizedVk.code.length == EXPECTED_VK_LENGTH",
     "                && authorizedVk.codehash == EXPECTED_VK_CODEHASH,",
     "            \"invalid vk\"", "        );"] := rfl


/-- **The lines of the direct quotient's constants** are comments and declarations, if there are
    any. -/
theorem Decls_quotientConst (cs : List SolConst) : Decls (quotientConstLines cs) := by
  unfold quotientConstLines whenL
  split
  · rw [Decls_append]
    refine ⟨decl_cmtL, fun l hl => ?_⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
    exact decl_const _
  · exact Decls_nil

/-- They declare these constants. -/
theorem constTable_quotientConst (cs : List SolConst) :
    constTable (quotientConstLines cs) = cs.map fun c => (c.name, c.val) := by
  unfold quotientConstLines whenL
  split
  · rw [constTable_append]
    change constTable (cs.map .const) = _
    rw [constTable, List.filterMap_map]
    exact congrFun List.filterMap_eq_map cs
  · next h =>
      have : cs = [] := by simpa using h
      rw [this]; rfl

/-- **The constants of the contract** are those of its section, then those of the direct
    quotient. -/
theorem constTable_shellLines (P : ShellPlan) (main : List Cst) :
    constTable (shellLines P main) = constTable (constLines P.layout P.pins) ++
      P.quotientConsts.map fun c => (c.name, c.val) := by
  have hc : ∀ a b, constTable (constructorLines a b) = [] := fun a b => by
    cases a <;> cases b <;> rfl
  have h1 : constTable (bannerLines P.name) = [] := rfl
  have h2 : constTable (probeLines P.layout) = [] := rfl
  have h3 : constTable (verifyHead P) = [] := by
    unfold verifyHead whenL
    split <;> split <;> split <;> rfl
  have h4 : ∀ n, constTable (verifyDocLines n) = [] := fun _ => rfl
  have h5 : ∀ k s ls, constTable (includeAt k s ls) = constTable ls := fun _ _ _ => rfl
  simp only [shellLines, shellHead, constTable_append, h1, h2, h3, h4, h5, hc, List.nil_append,
    constTable_quotientConst]
  simp [constTable, asmBlock, shellTail, fixedL, blankLine]

/-- The comment before the main block is no statement. -/
theorem toAstL_mainIntro (low : Nat) (main : List Cst) :
    toAstL (mainIntro low ++ main) = toAstL main := by
  rw [toAstL_append]; rfl

/-- The statements of the probe, after the layout guard if the layout has one. -/
def probeCst (p : LayoutPlan) : List Cst := toCstL (guardPC p.mode ++ probePC p.probe 0)

/-- The probe's test finds the three numbers, with and without the layout guard. Hypotheses: the two
    scratch areas start at `0x80` or later, as the reader asks. -/
theorem isProbe_probe {s m : Nat} (hs : 0x80 ≤ s) (hm : 0x80 ≤ m) (n : Nat) :
    isProbe (tokensOf (probe s m n)) = true ∧
      isProbe (tokensOf (probeGuard s ++ probe s m n)) = true := by
  constructor
  · rw [isProbe, show assigned (tokensOf (probe s m n)) = [s, 0, m, 0] from rfl]
    refine Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨hs, hm⟩,
      List.any_eq_true.2 ⟨.num n, ?_, by simp⟩⟩
    simp [probe, tokensOf, stmtToks, exprToks, argToks, commas]
  · rw [isProbe, show assigned (tokensOf (probeGuard s ++ probe s m n)) = [s, 0, m, 0] from rfl]
    refine Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨hs, hm⟩,
      List.any_eq_true.2 ⟨.num n, ?_, by simp⟩⟩
    simp [probe, probeGuard, tokensOf, stmtToks, exprToks, argToks, commas]

/-- **Both scratch areas of the probe start at `0x80` or later**, for every memory map: the first is
    the base of the low regions, `0x80` or `0x1000`; the second is behind the key's data, which is
    behind the transcript buffer, which starts at that base. No hypothesis. -/
theorem probe_above (p : LayoutPlan) :
    0x80 ≤ p.probe.scratch ∧ 0x80 ≤ p.probe.msmScratch := by
  have hlow : 0x80 ≤ p.low := by
    unfold LayoutPlan.low
    cases p.mode <;> decide
  refine ⟨hlow, ?_⟩
  change 0x80 ≤ p.selectorAccMptr
  simp only [LayoutPlan.selectorAccMptr, LayoutPlan.commsBase, LayoutPlan.evalsMptr,
    LayoutPlan.window, LayoutPlan.thetaMptr, LayoutPlan.challengeMptr, LayoutPlan.vkMptr,
    LayoutPlan.transcriptEnd, List.foldl_cons, List.foldl_nil]
  omega

/-- The tree of the probe is the reader's `probe` for the plan's numbers, after the layout guard in
    the layout `raised`: it passes the reader's test. -/
theorem isProbe_probeCst (p : LayoutPlan) : isProbe (tokensOf (toAstL (probeCst p))) = true := by
  have h := isProbe_probe (probe_above p).1 (probe_above p).2 (32 * (5 * p.probe.msmTerms))
  unfold probeCst
  cases hm : p.mode with
  | pin => exact h.1
  | raised =>
      have hs : p.probe.scratch = Spec.lowBase .raised := by
        rw [← hm]; rfl
      have e : toAstL (toCstL (guardPC .raised ++ probePC p.probe 0)) =
          probeGuard (Spec.lowBase .raised) ++
            probe p.probe.scratch p.probe.msmScratch (32 * (5 * p.probe.msmTerms)) := by rfl
      rw [e, ← hs]
      exact h.2

/-- An assembly block: its first line, its body, its last line. -/
theorem asmBlock_eq (body : List Cst) : asmBlock true body =
    fixedL ["        assembly (\"memory-safe\") {"] ++ [.asm 12 body] ++ fixedL ["        }"] := rfl

/-- The lines of a part of a contract: the comments, which passed the test (`h`), leave nothing, and
    the other fixed lines stay. -/
macro "code_part" T:ident h:ident : tactic =>
  `(tactic| (simp only [code_append, code_docL (T := $T), code_cmtL (T := $T), $h:ident,
      List.nil_append, List.append_nil, List.append_assoc]
             simp (disch := decide +kernel) only [code_fixedL, List.map_cons, List.map_nil,
      List.nil_append, List.append_nil, List.cons_append]))

/-- The line `contract NAME {`. -/
theorem code_header {name : String} (h : solIdent name = true) :
    code [.header name] = [("contract " ++ name ++ " {").toList] := by
  rw [code, solLines, List.flatMap_singleton, SolLine.lines, List.map_singleton,
    dropComment_id (reads_header h).no_slash.1]
  exact List.filter_eq_self.2 (by simp)

/-- The lines before the constants: the compiler version and the header. -/
theorem code_banner {name : String} (h : Ok T (bannerLines name)) : code (bannerLines name) =
    ["pragma solidity ^0.8.24;".toList, ("contract " ++ name ++ " {").toList] := by
  have h1 : code (fixedL ["// SPDX-License-Identifier: CC0-1.0", "pragma solidity ^0.8.24;", ""]) =
    ["pragma solidity ^0.8.24;".toList] := by rfl
  have h2 : code (fixedL ["//"]) = [] := by rfl
  have hn := h (.header name) (by simp [bannerLines])
  simp only [bannerLines, Ok_append] at h ⊢
  rw [code_append, code_append, code_append, code_append, h1, h2, code_header hn,
    code_docL h.1.1.1.2, code_docL h.1.2]
  rfl

/-- The function with the probe. -/
theorem code_probe {p : LayoutPlan} (h : Ok T (probeLines p)) : code (probeLines p) =
    ["    function require_eip2537_precompiles() private view {",
     "        assembly (\"memory-safe\") {"].map String.toList ++
    (code [.asm 12 (probeCst p)] ++ ["        }", "    }"].map String.toList) := by
  have hc : toCstL (guardPC p.mode ++ probePC p.probe 0) = probeCst p := rfl
  simp only [probeLines, asmBlock_eq, Ok_append, hc] at h ⊢
  code_part T h

/-- The lines of the constructor and the head of `verifyProof`, as the reader expects them. -/
theorem code_ctor (h : Ok T (constructorLines true false)) : code (constructorLines true false) =
    ["    constructor(address authorizedVk) {",
     "        require_eip2537_precompiles();",
     "        require(",
     "            authorizedVk.code.length == EXPECTED_VK_LENGTH",
     "                && authorizedVk.codehash == EXPECTED_VK_CODEHASH,",
     "            \"invalid vk\"",
     "        );",
     "        AUTHORIZED_VK = authorizedVk;",
     "    }"].map String.toList := by
  have hc : [callProbe] = fixedL ["        require_eip2537_precompiles();"] := rfl
  simp only [constructorLines, requirePinned_vk, hc, Ok_append] at h ⊢
  code_part T h

/-- The head of `verifyProof`, in the version whose key is a contract of its own and which writes no
    logs. -/
theorem code_verifyHead {P : ShellPlan} (hv : P.pins.vkCodehash.isSome)
    (hq : P.pins.quotient = none) (ht : P.trace = false) (hg : P.gasCheckpoints = false)
    (h : Ok T (verifyHead P)) : code (verifyHead P) =
    ["    function verifyProof(",
     "        bytes calldata proof,",
     "        uint256[] calldata instances",
     "    ) external view returns (bool) {",
     "        assembly (\"memory-safe\") {"].map String.toList ++
    (code [.asm 12 (toCstL (abiGuardPC P.layout.numInstanceCptr))] ++
      ["        }", "        address vk = AUTHORIZED_VK;"].map String.toList) := by
  simp only [verifyHead, whenL, hv, hq, ht, hg, Option.isSome_none, Bool.or_false,
    Bool.false_eq_true, ite_false, ite_true, asmBlock_eq, Ok_append] at h ⊢
  code_part T h

/-- The line of the key's hash is no declaration that `readConsts` takes. -/
theorem readConsts_hash (ls : List (List Char)) :
    readConsts (["    bytes32 internal constant EXPECTED_VK_CODEHASH = \
      bytes32(EXPECTED_VK_CODEHASH_WORD);"].map String.toList ++ ls) =
    ([], ["    bytes32 internal constant EXPECTED_VK_CODEHASH = \
      bytes32(EXPECTED_VK_CODEHASH_WORD);"].map String.toList ++ ls) := by rfl

/-- The line after the constants is none either. -/
theorem readConsts_probe (ls : List (List Char)) :
    readConsts (["    function require_eip2537_precompiles() private view {",
        "        assembly (\"memory-safe\") {"].map String.toList ++ ls) =
      ([], ["    function require_eip2537_precompiles() private view {",
        "        assembly (\"memory-safe\") {"].map String.toList ++ ls) := by rfl

/-- The header of a contract is read. -/
theorem expectHeader_eq {name : String} (h : solIdent name = true) (ls : List (List Char)) :
    expectHeader ("pragma solidity ^0.8.24;".toList :: ("contract " ++ name ++ " {").toList :: ls) =
      some ls := by
  have := reads_header h
  rw [Reads] at this
  simp only [expectHeader, expect, ite_true, Option.bind_eq_bind, Option.bind_some, this]

/-- **The lines of the verifier that say something**, in the groups the reader looks for. -/
theorem code_shellLines {P : ShellPlan} {main : List Cst} {A B C : List SolLine}
    (hs : constLines P.layout P.pins = A ++
      (fixedL ["    address public immutable AUTHORIZED_VK;"] ++ (B ++
      (fixedL ["    bytes32 internal constant EXPECTED_VK_CODEHASH = \
        bytes32(EXPECTED_VK_CODEHASH_WORD);"] ++ C))))
    (hA : Decls A) (hA' : constTable A = [])
    (hv : P.pins.vkCodehash.isSome) (hq : P.pins.quotient = none) (ht : P.trace = false)
    (hg : P.gasCheckpoints = false) (h : Ok T (shellLines P main)) :
    solIdent P.name = true ∧ Ok T B ∧ Ok T (C ++ quotientConstLines P.quotientConsts) ∧
      code (shellLines P main) =
      "pragma solidity ^0.8.24;".toList :: ("contract " ++ P.name ++ " {").toList ::
      (["    address public immutable AUTHORIZED_VK;"].map String.toList ++ (code B ++
      (["    bytes32 internal constant EXPECTED_VK_CODEHASH = \
          bytes32(EXPECTED_VK_CODEHASH_WORD);"].map String.toList ++
        (code (C ++ quotientConstLines P.quotientConsts) ++
      (["    function require_eip2537_precompiles() private view {",
        "        assembly (\"memory-safe\") {"].map String.toList ++
      (code [.asm 12 (probeCst P.layout)] ++ "        }".toList ::
      (["    }",
        "    constructor(address authorizedVk) {",
        "        require_eip2537_precompiles();",
        "        require(",
        "            authorizedVk.code.length == EXPECTED_VK_LENGTH",
        "                && authorizedVk.codehash == EXPECTED_VK_CODEHASH,",
        "            \"invalid vk\"",
        "        );",
        "        AUTHORIZED_VK = authorizedVk;",
        "    }",
        "    function verifyProof(",
        "        bytes calldata proof,",
        "        uint256[] calldata instances",
        "    ) external view returns (bool) {",
        "        assembly (\"memory-safe\") {"].map String.toList ++
      (code [.asm 12 (toCstL (abiGuardPC P.layout.numInstanceCptr))] ++ "        }".toList ::
      (["        address vk = AUTHORIZED_VK;",
        "        assembly (\"memory-safe\") {"].map String.toList ++
      (code [.asm 12 (mainIntro P.layout.low ++ main)] ++ "        }".toList ::
        ["    }", "}"].map String.toList)))))))))) := by
  have hi : ∀ k s ls, includeAt k s ls = fixedL [sp k ++ s] ++ ls := fun _ _ _ => rfl
  have e1 : code (fixedL [sp 4 ++ ""]) = [] := by rfl
  have e2 : code (fixedL [sp 4 ++ probeFirst]) = [] := by rfl
  have e3 : code [blankLine] = [] := by rfl
  have e4 : code shellTail = ["    }", "}"].map String.toList := by rfl
  simp only [shellLines, shellHead, hs, hv, hq, hi, Option.isSome_none, asmBlock_eq, verifyDocLines,
    Ok_append] at h ⊢
  obtain ⟨hb, -, oA, -, oB, -, oC⟩ := h.1.1.1.1.1.1.1.1.1.1
  have oQ := h.1.1.1.1.1.1.1.1.1.2
  refine ⟨hb (.header P.name) (by simp [bannerLines]), oB, ⟨oC, oQ⟩, ?_⟩
  have ha : code A = [] := code_comments hA hA' oA
  simp only [code_append, code_banner (T := T), code_probe (T := T), code_ctor (T := T),
    code_verifyHead (T := T) hv hq ht hg, code_docL (T := T), h, ha, e1, e2, e3, e4,
    List.nil_append, List.append_assoc]
  simp (disch := decide +kernel) only [code_fixedL, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]

/-- **The text of the verifier says what its trees say.** -/
theorem readVerifier_shell {P : ShellPlan} {main : List Cst}
    (h : printable (shellLines P main) = true) (hv : P.pins.vkCodehash.isSome)
    (hq : P.pins.quotient = none) (ht : P.trace = false) (hg : P.gasCheckpoints = false) :
    readVerifier (solText (shellLines P main)) = some
      { consts := constTable (shellLines P main),
        head := tokensOf (toAstL (toCstL (abiGuardPC P.layout.numInstanceCptr))),
        main := tokensOf (toAstL main) } := by
  obtain ⟨hT, hok, hnd, hres⟩ := ok_of_printable h
  have hcode : codeLines (solText (shellLines P main)) = code (shellLines P main) :=
    codeLines_solText (one_line hT hok)
      (by simp [shellLines, solLines, shellTail, fixedL, SolLine.lines])
  obtain ⟨A, B, C, hs, hA, hA', hB, hC⟩ := constLines_split P.layout hv hq
  have hC : Decls (C ++ quotientConstLines P.quotientConsts) :=
    Decls_append.2 ⟨hC, Decls_quotientConst _⟩
  have hc : constTable (shellLines P main) =
      constTable B ++ constTable (C ++ quotientConstLines P.quotientConsts) := by
    have h1 : ∀ s ls, constTable (fixedL [s] ++ ls) = constTable ls := fun _ _ => rfl
    rw [constTable_shellLines, hs, constTable_append, hA', constTable_append C,
      constTable_quotientConst, h1, constTable_append, h1, List.nil_append, List.append_assoc]
  obtain ⟨hname, hB', hC', hL⟩ := code_shellLines hs hA hA' hv hq ht hg hok
  have hm : ∀ body, body = probeCst P.layout ∨
      body = toCstL (abiGuardPC P.layout.numInstanceCptr) ∨ body = mainIntro P.layout.low ++ main →
      .asm 12 body ∈ shellLines P main := by
    intro body hb
    simp only [shellLines, shellHead, verifyHead, probeLines, includeAt, asmBlock_eq,
      List.mem_append, List.mem_cons]
    rcases hb with rfl | rfl | rfl <;> simp [probeCst]
  have hasm : ∀ body, .asm 12 body ∈ shellLines P main →
      cstsOk (readTable (shellLines P main)) true body = true := fun body hb => hok _ hb
  have b1 := readBody_asm hT (hasm (probeCst P.layout) (hm _ (by simp))) 12
  have b2 := readBody_asm hT
    (hasm (toCstL (abiGuardPC P.layout.numInstanceCptr)) (hm _ (by simp))) 12
  have b3 := readBody_asm hT (hasm (mainIntro P.layout.low ++ main) (hm _ (by simp))) 12
  rw [toAstL_mainIntro] at b3
  rw [readTable, hc] at b1 b2 b3
  rw [hc] at hnd hres ⊢
  have hg : ∀ {p : Prop} [Decidable p], p → (guard p : Option Unit) = some () := fun h => by
    simp [guard, h]
  simp only [readVerifier, hcode, hL, expectHeader_eq hname, Option.bind_eq_bind, Option.bind_some,
    expect_append, readConsts_decls hB hB', readConsts_decls hC hC', readConsts_hash,
    readConsts_probe, List.append_nil, hg (And.intro hnd hres), b1, b2, b3,
    hg (isProbe_probeCst _), expect_self]
  rfl

end Midfall.Proofs.Text
