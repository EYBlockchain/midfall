import Midfall.Gen.Printable
import Midfall.Proofs.Coverage.Text.Blocks
import Midfall.Proofs.Coverage.Text.Shell
import Midfall.Proofs.Text.Verifier

/-!
# Midfall.Proofs.Coverage.Text.Lines: the lines of the verifier contract pass the text test

## Purpose
The contract's text is a list of lines: fixed ones, constants, and assembly blocks. This file shows
that all lines around the main block are good. Layer: coverage (SPEC §3).

## Main definitions
* `lineOk`: the test of one line.

## Main statements
* `printable_eq`: the test of a contract is the test of its names and of each line.
* `all_constLines`, `all_quotientConst`: the lines that declare the constants, the contract's own
  and those of the direct quotient.
* `all_shellLines`: all lines of the contract are good, if the main block is.

## Proof strategy
One rule for each way to make lines (`docL`, `cmtL`, `fixedL`, …): it leaves the literal strings,
which `noteLit` settles. Two comments have a number from the key, the address where scratch memory
starts; a number is plain. No other value of the input gets into a comment here.

## Assumptions
The contract has the name `Halo2Verifier`, the only one that the planner gives. A name from outside
would need the test `solIdent`, which `ShellPlan.ok` asks for.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`;
`Midfall/Gen/{Shell,Constants}.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Spec.Text

/-! ### The test of a line -/

/-- The test of one line, with the table `T` for the assembly in it. -/
def lineOk (T : Table) : SolLine → Bool
  | .fixed s => isInert s.toList
  | .header name => solIdent name
  | .const c => constOk c
  | .asm _ body => cstsOk T true body

/-- The test of a contract is the test of its names and of each line. -/
theorem printable_eq (ls : List SolLine) : printable ls =
    (decide (namesInScope (constTable ls)).Nodup && ls.all (lineOk (readTable ls))) := by
  unfold printable
  congr 2

variable (T : Table)

/-- A fixed line is good if it is inert. -/
@[text_ok] theorem lineOk_fixed (s : String) : lineOk T (.fixed s) = noteOk s := rfl
@[text_ok] theorem lineOk_header (s : String) : lineOk T (.header s) = solIdent s := rfl
@[text_ok] theorem lineOk_const (c : SolConst) : lineOk T (.const c) = constOk c := rfl
@[text_ok] theorem lineOk_asm (k : Nat) (b : List Cst) : lineOk T (.asm k b) = cstsOk T true b :=
  rfl
/-- An empty line. -/
@[text_ok] theorem lineOk_blank : lineOk T blankLine = true := by
  simp only [blankLine, lineOk_fixed, noteLit]

/-- Fixed lines. -/
@[text_ok] theorem all_fixedL (ls : List String) :
    (fixedL ls).all (lineOk T) = ls.all noteOk := by
  rw [fixedL, List.all_map]; rfl

/-- Lines of documentation. -/
@[text_ok] theorem all_docL (k : Nat) (ls : List String) :
    (docL k ls).all (lineOk T) = ls.all noteOk := by
  rw [docL, List.all_map]
  congr 1
  funext s
  change noteOk (sp k ++ _) = _
  rw [noteOk_pre (plain_sp k)]
  split
  · rename_i h
    rw [String.isEmpty_iff.1 h]
    decide +kernel
  · exact noteOk_pre (by simp only [plainLit])

/-- Lines of comments. -/
@[text_ok] theorem all_cmtL (k : Nat) (ls : List String) :
    (cmtL k ls).all (lineOk T) = ls.all noteOk := by
  rw [cmtL, List.all_map]
  congr 1
  funext s
  change noteOk (sp k ++ _) = _
  rw [noteOk_pre (plain_sp k), cmt]
  split
  · rename_i h
    rw [String.isEmpty_iff.1 h]
    simp only [noteLit]
  · exact noteOk_pre (by simp only [plainLit])

/-- Comments between the constants. -/
@[text_ok] theorem all_remarks (ls : List String) :
    (remarks ls).all (lineOk T) = ls.all noteOk := all_cmtL T 4 ls

/-- An assembly block. -/
@[text_ok] theorem all_asmBlock (safe : Bool) (b : List Cst) :
    (asmBlock safe b).all (lineOk T) = cstsOk T true b := by
  cases safe <;>
  simp only [asmBlock, ite_true, Bool.false_eq_true, ite_false, text_ok, noteLit]

/-- A template that is included. -/
@[text_ok] theorem all_includeAt (k : Nat) (s : String) (ls : List SolLine) :
    (includeAt k s ls).all (lineOk T) = (noteOk s && ls.all (lineOk T)) := by
  rw [includeAt, List.all_cons, lineOk_fixed, noteOk_pre (plain_sp k)]

/-! ### The constants -/

/-- A constant without a comment after it, written with at least one digit. -/
theorem constOk_mk {name : String} (h : capOk name = true) (w v a : Nat) {f : HoleFmt}
    {trail : String} (hf : ∀ k, f = .padded k → k ≠ 0)
    (ht : trail = "" ∨ trail = "   // 4 words") :
    constOk { width := w, name, val := v, fmt := f, after := a, trail } = true := by
  obtain ⟨h1, h2, -⟩ := capOk_iff h
  have ht : (!trail.toList.contains '\n' && (dropComment trail.toList).all (· == ' ')) = true := by
    rcases ht with rfl | rfl <;> decide +kernel
  simp only [constOk, h1, h2, Bool.and_assoc, ht, Bool.not_false, Bool.true_and, Bool.and_true]
  cases f with
  | padded k => simp [fmtOk, hf k rfl]
  | _ => rfl

/-- The line of an address. -/
@[text_ok] theorem lineOk_addr {name : String} (h : capOk name = true) (w v : Nat) :
    lineOk T (addr w name v) = true := constOk_mk h _ _ _ (by simp) (.inl rfl)
/-- The line of an address with a comment after it. -/
@[text_ok] theorem lineOk_addr4 {name : String} (h : capOk name = true) (w v : Nat) :
    lineOk T (addr4 w name v) = true := constOk_mk h _ _ _ (by simp) (.inr rfl)
/-- The line of a hash. -/
@[text_ok] theorem lineOk_word64 {name : String} (h : capOk name = true) (v : Nat) :
    lineOk T (word64 name v) = true := constOk_mk h _ _ _ (by simp) (.inl rfl)
/-- The line of a decimal number. -/
@[text_ok] theorem lineOk_decimal {name : String} (h : capOk name = true) (v : Nat) :
    lineOk T (decimal name v) = true := constOk_mk h _ _ _ (by simp) (.inl rfl)
/-- A constant with a fixed number of digits, at least one. -/
@[text_ok] theorem constOk_padded {name : String} (h : capOk name = true) (w v k a : Nat) :
    constOk { width := w, name, val := v, fmt := .padded (k + 1), after := a } = true :=
  constOk_mk h _ _ _ (by simp) (.inl rfl)

/-- **The lines that declare the constants.** -/
theorem all_constLines (m : LayoutPlan) (code cert : Nat) :
    (constLines m { vkCodehash := some code, certHash := cert }).all (lineOk T) = true := by
  simp only [constLines, pinLines, cursorLines, keyMapLines, slotLines, windowLines, commsLines,
    modulusLines, dashes, List.all_append, text_ok, capLit]

/-- **The lines that declare the constants of the direct quotient**, if each declaration reads
    back. -/
theorem all_quotientConst {cs : List SolConst} (h : ∀ c ∈ cs, constOk c = true) :
    (quotientConstLines cs).all (lineOk T) = true := by
  have h1 : (cs.map SolLine.const).all (lineOk T) = true := by
    rw [List.all_map]; exact List.all_eq_true.2 h
  simp only [quotientConstLines, whenL]
  split
  · simp only [List.all_append, h1, text_ok, noteLit]
  · rfl

/-! ### The contract around the main block -/

/-- The deployment test of the key contract's code. -/
theorem all_requirePinned :
    (requirePinned "authorizedVk" "VK" "invalid vk").all (lineOk T) = true := by
  simp only [requirePinned, String.reduceAppend, text_ok]

/-- **All lines of the contract are good**, if the main block is and the declarations of the direct
    quotient's constants are. `X`: any constants after the contract's own. -/
theorem all_shellLines {P : ShellPlan} {m : LayoutPlan} {code cert : Nat} {X : MoreConsts}
    (hm : P.layout = m) (hp : P.pins = { vkCodehash := some code, certHash := cert })
    (hn : P.name = "Halo2Verifier") (ht : P.trace = false) (hg : P.gasCheckpoints = false)
    (hc : ∀ c ∈ P.quotientConsts, constOk c = true) {main : List Cst}
    (h : cstsOk (tab m code cert X) true main = true) :
    (shellLines P main).all (lineOk (tab m code cert X)) = true := by
  have h1 : solIdent "Halo2Verifier" = true := by decide +kernel
  have h2 : cstsOk (tab m code cert X) true
      (toCstL (guardPC m.mode ++ probePC m.probe 0)) = true :=
    (okL_append _ _).trans (by rw [okL_guard rfl, okL_probe]; rfl)
  have h3 : cstsOk (tab m code cert X) true (toCstL (abiGuardPC m.numInstanceCptr)) = true :=
    okL_abiGuard rfl
  have h4 : cstsOk (tab m code cert X) true (mainIntro m.low) = true := by
    simp only [mainIntro, List.map_cons, List.map_nil, cstsOk, cstOk, text_ok]
  simp only [shellLines, shellHead, shellTail, bannerLines, probeLines, probeFirst,
    constructorLines, verifyDocLines, verifyHead, callProbe, whenL, hm, hp, hn, ht, hg,
    Option.isSome_some, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_true, ite_false,
    all_constLines, all_quotientConst _ hc, all_requirePinned, h1, h2, h3, h4, h, cstsOk_append,
    List.all_append, text_ok]
end Midfall.Proofs.Coverage.Text
