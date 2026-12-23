import Midfall.Proofs.Text.Stage
import Midfall.Proofs.Yul.LoopHead

/-!
# Midfall.Proofs.Text.LoopHeads: no generated loop is left from its init or post block

## Purpose
The vendored Yul semantics has no rule for a `for` whose init or post block ends with `leave`
(`Midfall.Ir.LoopHead`): it gives such a program no run, and "no run" reads in the statements as
"the contract accepts nothing". solc compiles the same program to code that runs. So for a contract
with such a loop the statements could say something false of the deployed code. This file proves
that no contract of the generator has one. Layer: text (SPEC §9), because the condition is part of
the test that the generator runs on the trees it prints.

## Main definitions
None.

## Main statements
* `headsOk_of_cstsOk`: a tree that passes the generator's test erases to Yul without such a loop.
* `headsOk_of_assemble`: so do the two assembly blocks of whatever the last stage returns.
* `gen_loopHeads`: **the same for every contract of `Midfall.gen`**, without another hypothesis.

## Proof strategy
Induction on the tree: the test has the condition on each loop, and visits every statement. The last
stage runs the test on the lines of the verifier, of which the main block is one body. The first
block is one `if` with a `revert`, and has no loop.

## Assumptions
None.

## Not covered
That the generator does not refuse a supported key because of this condition: that is part of
`Coverage` (`Midfall.Proofs.Coverage.Text.codeOk_forN`). The constructor's probe and the key
contract are under the same test, and are not in the statement: no statement runs them.

## References
`vendor/yul-semantics/YulSemantics/BigStep.lean` (`forLoop`, `forInitHalt`, `loopStep`,
`loopPostHalt`); `Midfall.Proofs.Yul.loopHead_outcome`, what the condition is worth; SPEC §2.6.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text
open YulSemantics (Stmt)
open Midfall Midfall.Gen Midfall.Ir Midfall.Spec
open Midfall.Proofs.Lowering (need_ok needAccepted_ok)

/-- A list passes if its two parts do. -/
theorem headsOkL_append (a b : List (Stmt YulSemantics.EVM.Op)) :
    headsOkL (a ++ b) = (headsOkL a && headsOkL b) := by
  induction a with
  | nil => rfl
  | cons s a ih => simp only [List.cons_append, headsOkL, ih, Bool.and_assoc]

/-- The cases of a `switch` pass if each of its blocks does. Used by `headsOk_of_cstOk`. -/
theorem headsOkCases_map (key : Nat → Nat) (arm : Nat → List (Stmt YulSemantics.EVM.Op))
    (l : List Nat) (h : ∀ j ∈ l, headsOkL (arm j) = true) :
    headsOkCases (l.map fun j => (.number (key j), arm j)) = true := by
  induction l with
  | nil => rfl
  | cons j l ih =>
      simp only [List.map_cons, headsOkCases, Bool.and_eq_true]
      exact ⟨h j (List.mem_cons_self ..), ih fun k hk => h k (List.mem_cons_of_mem _ hk)⟩

mutual
/-- **A statement that passes the generator's test of its trees has no loop that is left from its
    init or post block**, at any depth. Hypothesis: the test, for any constants `T`. -/
theorem headsOk_of_cstOk {T : Table} : ∀ (c : Cst) {cm : Bool}, cstOk T cm c = true →
    headsOkL c.toAst = true
  | .letDecl .., _, _ | .assign .., _, _ | .expr _, _, _ | .leave, _, _ | .trivia _, _, _ => rfl
  | .block b, _, h | .funDef _ _ _ b, _, h | .cond _ b _, _, h => by
      simp only [cstOk, Bool.and_eq_true] at h
      simp only [Cst.toAst, headsOkL, headsOk, Bool.and_true]
      first | exact headsOk_of_cstsOk b h | exact headsOk_of_cstsOk b h.2
  | .forLoop i _ p b _, _, h => by
      simp only [cstOk, Bool.and_eq_true] at h
      simp only [Cst.toAst, headsOkL, headsOk, Bool.and_true, Bool.and_eq_true]
      exact ⟨⟨⟨⟨h.1.2, h.2⟩, headsOk_of_cstsOk i h.1.1.1.1.1⟩, headsOk_of_cstsOk p h.1.1.1.2⟩,
        headsOk_of_cstsOk b h.1.1.2⟩
  | .switch _ n key arm _, _, h => by
      simp only [cstOk, Bool.and_eq_true, List.all_eq_true] at h
      simp only [Cst.toAst, headsOkL, headsOk, headsOkDefault, Bool.and_true, Bool.and_eq_true]
      exact ⟨headsOkCases_map key _ _ fun j hj => headsOk_of_cstsOk (arm j) (h.1.1.2 j hj).2,
        headsOk_of_cstsOk (arm n) h.2⟩
  | .post _ _ c, _, h => by
      simp only [cstOk, Bool.and_eq_true] at h; exact headsOk_of_cstOk c h.2
  | .flush c, _, h => headsOk_of_cstOk c (by simpa only [cstOk] using h)
/-- The same for a list of statements. -/
theorem headsOk_of_cstsOk {T : Table} : ∀ (l : List Cst) {cm : Bool}, cstsOk T cm l = true →
    headsOkL (toAstL l) = true
  | [], _, _ => rfl
  | c :: cs, _, h => by
      simp only [cstsOk, Bool.and_eq_true] at h
      rw [toAstL, headsOkL_append, headsOk_of_cstOk c h.1, headsOk_of_cstsOk cs h.2]; rfl
end

/-- The test of the texts gives the condition for the main block. -/
theorem headsOk_of_textOk {S : ShellPlan} {main : List Cst} {K : KeyPlan}
    (h : textOk S main K = true) : headsOkL (toAstL main) = true := by
  simp only [textOk, printable, Bool.and_eq_true, List.all_eq_true] at h
  have hv := h.1.1.1.1.1.1.1.2
  -- The body of the verifier's second assembly block is the comment before the code, then the code.
  have hm : SolLine.asm 12 (mainIntro S.layout.low ++ main) ∈ shellLines S main := by
    simp [shellLines, asmBlock_eq]
  have := headsOk_of_cstsOk _ (hv _ hm)
  rwa [toAstL_mainIntro] at this

/-- **The two assembly blocks that the last stage returns have no loop that is left from its init or
    post block**, whatever the records. Hypothesis: the stage succeeded. -/
theorem headsOk_of_assemble {I : GenInput} {M : MainPlan} {S : ShellPlan} {K : KeyPlan}
    {A : Artifacts} (h : assemble I M S K = .ok A) :
    headsOkL A.main = true ∧ headsOkL A.headGuard = true := by
  unfold assemble at h
  cases hr : recordsAgree I.render.layout M S K (shellLines S (partsCst M.parts)) with
  | error e => simp only [hr] at h; cases h
  | ok u =>
    simp only [hr] at h
    obtain ⟨-, -, h3, h4, -⟩ := texts_of_assembleParts h
    exact ⟨by rw [h4]; exact headsOk_of_textOk (textOk_of_recordsAgree hr), by rw [h3]; rfl⟩

/-- **No loop of a generated contract is left from its init or post block.** Reading guide:
    * Statement: for every hash and every input on which the generator succeeds, in every `for` of
      the two assembly blocks of `verifyProof`, at any depth and inside the functions they define,
      the init block and the post block contain no `leave`, `break` or `continue`.
    * Why it matters: the vendored Yul semantics has no rule for a loop whose init or post block
      ends in one of these ways, while solc compiles a `leave` there. Without this theorem, a
      contract with such a loop would have no run in the semantics; "a call returns `true` only
      if …" would hold of it for want of runs, and say nothing of the deployed code. With it, both
      blocks end normally or halt in every run (`Midfall.Proofs.Yul.loopHead_outcome`), and there
      is a rule for each. So this gap of the semantics is never met.
    * Hypothesis: `gen H I = .ok A` only.
    * It does not say: that the semantics agrees with solc elsewhere (trusted, SPEC §2.6); anything
      about the constructor or the key contract.
    * Not a headline statement: it is about the tool the statements are written with, and not about
      what the contract does. -/
theorem gen_loopHeads (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (h : gen H I = .ok A) :
    headsOkL A.main = true ∧ headsOkL A.headGuard = true :=
  have ⟨_, _, ha⟩ := gen_ok.1 h
  headsOk_of_assemble ha

end Midfall.Proofs.Text
