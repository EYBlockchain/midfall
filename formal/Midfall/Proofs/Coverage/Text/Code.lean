import Midfall.Proofs.Coverage.Text.Table

/-!
# Midfall.Proofs.Coverage.Text.Code: the text test on the builders' language

## Purpose
The builders write `PCode`, and the generator tests the trees that `toCst` makes of it. This file
moves the test to `PCode`: one rule for each constructor and one for each way in which a builder
puts a list together, so that `simp` goes through a builder and leaves one equation for each named
constant. Layer: coverage (SPEC §3).

## Main definitions
* `stayL`: nothing jumps out of a list of statements, asked of a loop's init and post blocks.
* `pOk`, `codeOk`, `okL`, `fnOk`: the test of the tree of an expression, a statement, a list of
  statements, a function.

## Main statements
* `okL_append`, `okL_map`, `okL_flatMap`: a list is good if its pieces are.

## Proof strategy
Each rule is the matching line of `cstOk` or `exprOk`. The simp set `text_ok` has all of them.

## Assumptions
None.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.ToCst`, `Midfall.Gen.Printable`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Spec.Text
variable {T : Table} {cm : Bool}

/-! ### Trees -/

/-- A list is good if its two parts are. -/
theorem cstsOk_append (a b : List Cst) :
    cstsOk T cm (a ++ b) = (cstsOk T cm a && cstsOk T cm b) := by
  induction a with
  | nil => simp [cstsOk]
  | cons c a ih => simp [cstsOk, ih, Bool.and_assoc]

/-- Lines of comments. -/
theorem cstsOk_trivia (t : List Trivia) : cstsOk T cm (t.map .trivia) = t.all (triviaOk cm) := by
  induction t with
  | nil => simp [cstsOk]
  | cons c a ih => simp [cstsOk, ih, cstOk]

/-- A comment after the last statement. -/
theorem cstsOk_postLast {s : String} (hs : noteOk s = true) (g : Nat) :
    ∀ l : List Cst, cstsOk T true (postLast g s l) = cstsOk T true l
  | [] => rfl
  | [c] => by simp [postLast, cstsOk, cstOk, hs]
  | c :: c' :: cs => by simp only [postLast, cstsOk, cstsOk_postLast hs g (c' :: cs)]

/-- A line break after `:=`. -/
theorem cstsOk_brkFirst (l : List Cst) : cstsOk T cm (brkFirst l) = cstsOk T cm l := by
  unfold brkFirst; split <;> simp [cstsOk, cstOk, exprOk]

/-- Statements without indentation. -/
theorem cstsOk_flush (l : List Cst) : cstsOk T cm (l.map .flush) = cstsOk T cm l := by
  induction l with
  | nil => rfl
  | cons c a ih => simp [cstsOk, ih, cstOk]

/-! ### Numbers -/

/-- A number written as a number. -/
@[text_ok] theorem fmtOk_dec (c : Nat) : fmtOk T c .dec = true := rfl
@[text_ok, inherit_doc fmtOk_dec] theorem fmtOk_hexEven (c : Nat) :
    fmtOk T c .hexEven = true := rfl
@[text_ok, inherit_doc fmtOk_dec] theorem fmtOk_hexMin (c : Nat) : fmtOk T c .hexMin = true := rfl
/-- Spaces before a number. -/
@[text_ok] theorem fmtOk_pad (c k : Nat) (f : NumFmt) : fmtOk T c (.pad k f) = fmtOk T c f := rfl

/-! ### Expressions -/

/-- The test, of an expression of the builders. -/
def pOk (T : Table) (cm : Bool) (e : PExpr) : Bool := exprOk T cm e.toCExpr

/-- A number is good if its format is. -/
@[text_ok] theorem pOk_lit (c : Nat) (f : NumFmt) : pOk T cm (.lit c f) = fmtOk T c f := rfl
@[text_ok] theorem pOk_var (x : String) : pOk T cm (.var x) = nameOk T x := rfl
@[text_ok] theorem pOk_load (a : PExpr) (r : RegionName) (i : Nat) :
    pOk T cm (.load a r i) = pOk T cm a := by simp [pOk, PExpr.toCExpr, exprOk, argsOk]
/-- A read of the calldata is good if the position is. -/
@[text_ok] theorem pOk_cd (a : PExpr) : pOk T cm (.cd a) = pOk T cm a := by
  simp [pOk, PExpr.toCExpr, exprOk, argsOk]
/-- An operation is good if its operand is. -/
@[text_ok] theorem pOk_op1 (o : Op1) (a : PExpr) : pOk T cm (.op1 o a) = pOk T cm a := by
  simp [pOk, PExpr.toCExpr, exprOk, argsOk]
/-- An operation is good if its two operands are. -/
@[text_ok] theorem pOk_op2 (o : Op2) (a b : PExpr) :
    pOk T cm (.op2 o a b) = (pOk T cm a && pOk T cm b) := by
  simp [pOk, PExpr.toCExpr, exprOk, argsOk]
/-- An operation is good if its three operands are. -/
@[text_ok] theorem pOk_op3 (o : Op3) (a b n : PExpr) :
    pOk T cm (.op3 o a b n) = (pOk T cm a && (pOk T cm b && pOk T cm n)) := by
  simp [pOk, PExpr.toCExpr, exprOk, argsOk]
/-- A hash is good if the address and the length are. -/
@[text_ok] theorem pOk_keccak (a n : PExpr) (r : RegionName) (i w : Nat) :
    pOk T cm (.keccak a n r i w) = (pOk T cm a && pOk T cm n) := by
  simp [pOk, PExpr.toCExpr, exprOk, argsOk]
/-- A read of the program is good if the address is; the masks around it are numbers. -/
@[text_ok] theorem pOk_rom (o : RomOp) (a : PExpr) (w : Nat) :
    pOk T cm (.rom o a w) = pOk T cm a := by
  cases o <;> simp [pOk, PExpr.toCExpr, RomOp.wrapC, exprOk, argsOk, fmtOk]
/-- A question about another contract is good if the address is. -/
@[text_ok] theorem pOk_ext (o : ExtOp) (a : PExpr) : pOk T cm (.ext o a) = pOk T cm a := by
  simp [pOk, PExpr.toCExpr, exprOk, argsOk]
/-- The length of the calldata is good. -/
@[text_ok] theorem pOk_cdsize : pOk T cm .cdsize = true := rfl
@[text_ok] theorem pOk_brk (e : PExpr) : pOk T cm (.brk e) = pOk T cm e := by
  simp [pOk, PExpr.toCExpr, exprOk]
/-- Spaces before an expression change nothing. -/
@[text_ok] theorem pOk_pad (k : Nat) (e : PExpr) : pOk T cm (.pad k e) = pOk T cm e := by
  simp [pOk, PExpr.toCExpr, exprOk]
/-- Comments before an expression are good if they are inert, and if comments are allowed here. -/
@[text_ok] theorem pOk_note (t : List String) (e : PExpr) :
    pOk T cm (.note t e) = ((cm || t.isEmpty) && t.all noteOk && pOk T cm e) := by
  simp [pOk, PExpr.toCExpr, exprOk]

/-- The arguments of a call. -/
theorem argsOk_map (as : List PExpr) :
    argsOk T cm (as.map PExpr.toCExpr) = as.all (pOk T cm) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [argsOk, ih, pOk]

/-! ### Statements -/

/-- The test, of the trees of a statement. -/
def codeOk (T : Table) (cm : Bool) (c : PCode) : Bool := cstsOk T cm c.toCst
/-- The test, of the trees of a list of statements. -/
def okL (T : Table) (cm : Bool) (l : List PCode) : Bool := cstsOk T cm (toCstL l)

/-- The empty list is good. -/
@[text_ok] theorem okL_nil : okL T cm [] = true := rfl
@[text_ok] theorem okL_cons (c : PCode) (l : List PCode) :
    okL T cm (c :: l) = (codeOk T cm c && okL T cm l) := by
  rw [okL, toCstL, cstsOk_append]; rfl
/-- Two lists one after the other are good if both are. -/
@[text_ok] theorem okL_append (a b : List PCode) :
    okL T cm (a ++ b) = (okL T cm a && okL T cm b) := by
  induction a with
  | nil => simp [okL_nil]
  | cons c a ih => simp [okL_cons, ih, Bool.and_assoc]

/-- A list with one statement for each element. -/
@[text_ok] theorem okL_map {α : Type} (f : α → PCode) (l : List α) :
    okL T cm (l.map f) = true ↔ ∀ a ∈ l, codeOk T cm (f a) = true := by
  induction l with
  | nil => simp [okL_nil]
  | cons a l ih => simp [okL_cons, ih]
/-- A list with a list for each element. -/
@[text_ok] theorem okL_flatMap {α : Type} (f : α → List PCode) (l : List α) :
    okL T cm (l.flatMap f) = true ↔ ∀ a ∈ l, okL T cm (f a) = true := by
  induction l with
  | nil => simp [okL_nil]
  | cons a l ih => simp [okL_append, ih]
/-- A choice between two pieces. -/
@[text_ok] theorem okL_ite {p : Prop} [Decidable p] (a b : List PCode) :
    okL T cm (if p then a else b) = if p then okL T cm a else okL T cm b := by split <;> rfl
@[text_ok, inherit_doc okL_ite] theorem pOk_ite {p : Prop} [Decidable p] (a b : PExpr) :
    pOk T cm (if p then a else b) = if p then pOk T cm a else pOk T cm b := by split <;> rfl

/-- A choice between two lists of comments. -/
@[text_ok] theorem all_ite {α : Type} {p : Prop} [Decidable p] (a b : List α) (f : α → Bool) :
    (if p then a else b).all f = if p then a.all f else b.all f := by split <;> rfl

section
attribute [local simp] codeOk PCode.toCst cstsOk cstOk exprOk argsOk fmtOk_dec fmtOk_hexEven

/-- A `let` is good if the name and the value are. -/
@[text_ok] theorem codeOk_letE (x : String) (e : PExpr) :
    codeOk T cm (.letE x e) = (nameOk T x && pOk T cm e) := by simp [pOk]
/-- A `let` without a value is good if the name is. -/
@[text_ok] theorem codeOk_let0 (x : String) : codeOk T cm (.let0 x) = nameOk T x := by simp
/-- An assignment is good if the name and the value are. -/
@[text_ok] theorem codeOk_assign (x : String) (e : PExpr) :
    codeOk T cm (.assign x e) = (nameOk T x && pOk T cm e) := by simp [pOk]
/-- A store is good if the address and the value are. -/
@[text_ok] theorem codeOk_store (a : PExpr) (r : RegionName) (i : Nat) (e : PExpr) :
    codeOk T cm (.store a r i e) = (pOk T cm a && pOk T cm e) := by simp [pOk]
/-- A copy from the calldata is good if both positions are; its length is a number. -/
@[text_ok] theorem codeOk_copyCd (d : PExpr) (r : RegionName) (i : Nat) (s : PExpr) (w : Nat)
    (f : NumFmt) : codeOk T cm (.copyCd d r i s w f) =
      (pOk T cm d && (pOk T cm s && fmtOk T (32 * w) f)) := by simp [pOk]
/-- A copy in memory is good if both addresses are; its length is a number. -/
@[text_ok] theorem codeOk_copyM (d : PExpr) (r : RegionName) (i : Nat) (s : PExpr)
    (r' : RegionName) (i' w : Nat) (f : NumFmt) : codeOk T cm (.copyM d r i s r' i' w f) =
      (pOk T cm d && (pOk T cm s && fmtOk T (32 * w) f)) := by simp [pOk]
/-- A revert is good. -/
@[text_ok] theorem codeOk_revert0 : codeOk T cm .revert0 = true := rfl
@[text_ok] theorem codeOk_block (b : List PCode) : codeOk T cm (.block b) = okL T cm b := by
  simp [okL]
/-- An `if` is good if the condition and the body are. A body on one line has no comments. -/
@[text_ok] theorem codeOk_ifNZ (c : PExpr) (b : List PCode) (fl : Bool) :
    codeOk T cm (.ifNZ c b fl) = (pOk T cm c && okL T (cm && !fl) b) := by simp [okL, pOk]
/-- This layout is not `flat`, so it is no reason to refuse comments in the body. -/
@[text_ok] theorem line_ne_flat : (ForLayout.line != .flat) = true := rfl
@[text_ok, inherit_doc line_ne_flat] theorem lineSp_ne_flat :
    (ForLayout.lineSp != .flat) = true := rfl
@[text_ok, inherit_doc line_ne_flat] theorem broken_ne_flat :
    (ForLayout.broken != .flat) = true := rfl
@[text_ok, inherit_doc line_ne_flat] theorem tall_ne_flat :
    (ForLayout.tall != .flat) = true := rfl
/-- No `leave`, `break` or `continue` ends the list of statements (`Midfall.Ir.noJumpL`, of the Yul
    that it prints). Asked of a loop's init and post block. -/
def stayL (l : List PCode) : Bool := noJumpL (toAstL (toCstL l))
/-- The empty list has no jump. -/
@[text_ok] theorem stayL_nil : stayL [] = true := rfl
/-- A `let` is no jump. The init blocks of the builders are made of these. -/
@[text_ok] theorem stayL_letE (x : String) (e : PExpr) (l : List PCode) :
    stayL (.letE x e :: l) = stayL l := by
  simp [stayL, toCstL, PCode.toCst, toAstL, Cst.toAst, noJumpL, noJump]
/-- An assignment is no jump. The post blocks of the builders are made of these. -/
@[text_ok] theorem stayL_assign (x : String) (e : PExpr) (l : List PCode) :
    stayL (.assign x e :: l) = stayL l := by
  simp [stayL, toCstL, PCode.toCst, toAstL, Cst.toAst, noJumpL, noJump]
/-- A loop is good if its four parts are and nothing jumps out of its init or post block. The
    builders write the step and the body the same way in
    every iteration, so iteration 0 stands for all. The body has no comments if the loop is on one
    line (`flat`). -/
@[text_ok] theorem codeOk_forN (n : Nat) (init : List PCode) (c : PExpr)
    (post body : Nat → List PCode) (lay : ForLayout) :
    codeOk T cm (.forN n init c post body lay) = (okL T (cm && lay == .tall) init && pOk T true c &&
      okL T false (post 0) && okL T (cm && lay != .flat) (body 0) && stayL init &&
      stayL (post 0)) := by simp [okL, pOk, stayL]
/-- A call is good if the names and the arguments are, and if a `let` has a name. -/
@[text_ok] theorem codeOk_call (d : Bool) (rs : List String) (f : String) (as : List PExpr)
    (inst : List ACode) : codeOk T cm (.call d rs f as inst) =
      ((!d || !rs.isEmpty) && rs.all (nameOk T) && nameOk T f && as.all (pOk T cm)) := by
  cases d <;> cases rs <;> simp [argsOk_map, Bool.and_assoc]
/-- An expression with a call in the place of a variable is good if the call is, and if it would be
    good with the variable. -/
theorem exprOk_at {h : String} {c : CExpr} (hc : exprOk T cm c = true) :
    ∀ e : PExpr, pOk T cm e = true → exprOk T cm (e.toCExprAt h c) = true := by
  intro e
  induction e with
  | lit | cdsize => exact id
  | var x => intro he; simp only [PExpr.toCExprAt]; split; exacts [hc, he]
  | brk e ih | pad _ e ih => simpa only [text_ok, PExpr.toCExprAt, exprOk] using ih
  | note t e ih =>
      intro he
      simp only [text_ok, Bool.and_eq_true] at he
      simp only [PExpr.toCExprAt, exprOk, Bool.and_eq_true]
      exact ⟨he.1, ih he.2⟩
  | rom o a _ ih =>
      intro he
      simp only [text_ok] at he
      cases o <;> simp [PExpr.toCExprAt, RomOp.wrapC, exprOk, argsOk, fmtOk, ih he]
  | load a _ _ ih | cd a ih | op1 _ a ih | ext _ a ih =>
      intro he
      simp only [text_ok] at he
      simp [PExpr.toCExprAt, exprOk, argsOk, ih he]
  | op2 _ a b iha ihb | keccak a b _ _ _ iha ihb =>
      intro he
      simp only [text_ok, Bool.and_eq_true] at he
      simp [PExpr.toCExprAt, exprOk, argsOk, iha he.1, ihb he.2]
  | op3 _ a b n iha ihb ihn =>
      intro he
      simp only [text_ok, Bool.and_eq_true] at he
      simp [PExpr.toCExprAt, exprOk, argsOk, iha he.1, ihb he.2.1, ihn he.2.2]

/-- An assignment with a call in its value is good if the names, the arguments and the value (with
    the variable that stands for the call) are. -/
theorem codeOk_withCall {d : Bool} {x h : String} {e : PExpr} {f : String} {as : List PExpr}
    {inst : List ACode} (hx : nameOk T x = true) (hf : nameOk T f = true)
    (ha : as.all (pOk T cm) = true) (he : pOk T cm e = true) :
    codeOk T cm (.withCall d x h e f as inst) = true := by
  have := exprOk_at (h := h) (c := .call f (as.map PExpr.toCExpr))
    (by simp [exprOk, hf, argsOk_map, ha]) e he
  cases d <;> simp [codeOk, PCode.toCst, cstsOk, cstOk, hx, this]
/-- A `leave` is good. -/
@[text_ok] theorem codeOk_leave : codeOk T cm .leave = true := rfl

/-- The test of the operands of a precompile call. -/
@[text_ok] def ioOk (T : Table) (cm : Bool) (io : PCallIO) : Bool :=
  fmtOk T io.addr io.addrF && pOk T cm io.inE &&
    (match io.inL with | some e => pOk T cm e | none => fmtOk T (32 * io.inW) io.inF) &&
    pOk T cm io.outE && fmtOk T (32 * io.outW) io.outF
/-- A call that ends the program if it fails. -/
@[text_ok] theorem codeOk_callRevert (s : Nat) (io : PCallIO) :
    codeOk T cm (.callRevert s io) = ioOk T cm io := by
  cases h : io.inL <;>
  simp [ioOk, PCallIO.scC, PCallIO.lenC, PCallIO.inC, revertC, h, pOk, Bool.and_assoc]
/-- A call that says in a variable whether it failed. -/
@[text_ok] theorem codeOk_callFlag (s : Nat) (x : String) (io : PCallIO) :
    codeOk T cm (.callFlag s x io) = (nameOk T x && ioOk T cm io) := by
  cases h : io.inL <;>
  simp [ioOk, PCallIO.scC, PCallIO.lenC, PCallIO.inC, h, pOk, Bool.and_assoc] <;>
  cases nameOk T x <;> simp
/-- A return is good if the address is. -/
@[text_ok] theorem codeOk_ret (a : PExpr) (r : RegionName) (i : Nat) :
    codeOk T cm (.ret a r i) = pOk T cm a := by simp [pOk]
/-- A copy of the key contract is good if both addresses are; its length is a number. -/
@[text_ok] theorem codeOk_codeCopy (a d : PExpr) (w : Nat) (f : NumFmt) :
    codeOk T cm (.codeCopy a d w f) = (pOk T cm a && (pOk T cm d && fmtOk T (32 * w) f)) := by
  simp [pOk]
/-- A value that is dropped has to be good. -/
@[text_ok] theorem codeOk_pop (e : PExpr) : codeOk T cm (.pop e) = pOk T cm e := by simp [pOk]
@[text_ok] theorem codeOk_switch (e : PExpr) (n : Nat) (key : Nat → Nat) (arm : Nat → List PCode)
    (fmt : Nat → CaseFmt) : codeOk T cm (.switch e n key arm fmt) = (pOk T cm e &&
      ((List.range n).all fun j => (fmt j).pre.all (triviaOk cm) && fmtOk T (key j) (fmt j).key &&
        okL T (cm && !(fmt j).flat) (arm j)) &&
      (fmt n).pre.all (triviaOk cm) && okL T (cm && !(fmt n).flat) (arm n)) := by simp [okL, pOk]

/-! ### Comments on statements -/

/-- Comments before a statement. -/
@[text_ok] theorem codeOk_pre (t : List Trivia) (c : PCode) :
    codeOk T cm (.pre t c) = (t.all (triviaOk cm) && codeOk T cm c) := by
  simp [cstsOk_append, cstsOk_trivia]
/-- Comments after a statement. -/
@[text_ok] theorem codeOk_after (c : PCode) (t : List Trivia) :
    codeOk T cm (.after c t) = (codeOk T cm c && t.all (triviaOk cm)) := by
  simp [cstsOk_append, cstsOk_trivia]
/-- A comment on the line of a statement. -/
@[text_ok] theorem codeOk_post {s : String} (hs : noteOk s = true) (g : Nat) (c : PCode) :
    codeOk T true (.post g s c) = codeOk T true c := by simp [cstsOk_postLast hs]
/-- A line break after the `:=` of a statement changes nothing. -/
@[text_ok] theorem codeOk_brkRhs (c : PCode) : codeOk T cm (.brkRhs c) = codeOk T cm c := by
  simp [cstsOk_brkFirst]
/-- A statement without indentation is the same statement. -/
@[text_ok] theorem codeOk_flush (c : PCode) : codeOk T cm (.flush c) = codeOk T cm c := by
  simp [cstsOk_flush]
end

/-- A comment is good if it is inert, and if comments are allowed here. -/
@[text_ok] theorem triviaOk_comment (s : String) :
    triviaOk cm (.comment s) = (cm && noteOk s) := rfl
/-- The same for a comment with another indentation. -/
@[text_ok] theorem triviaOk_shifted (k : Nat) (s : String) :
    triviaOk cm (.shifted k s) = (cm && noteOk s) := rfl
/-- An empty line is good. -/
@[text_ok] theorem triviaOk_blank : triviaOk cm .blank = true := rfl
@[text_ok] theorem triviaOk_spaces (k : Nat) : triviaOk cm (.spaces k) = true := rfl

/-- The test, of the tree of a function. -/
def fnOk (T : Table) (f : PFn) : Bool := cstsOk T true f.toCst
/-- A function is good if its comments, its names and its body are. -/
@[text_ok] theorem fnOk_eq (f : PFn) : fnOk T f = (f.pre.all (triviaOk true) &&
    (nameOk T f.name && f.params.all (nameOk T) && f.rets.all (nameOk T) &&
      okL T true f.body)) := by
  simp [fnOk, PFn.toCst, cstsOk_append, cstsOk_trivia, cstsOk, cstOk, okL]

attribute [text_ok] List.all_cons List.all_nil List.isEmpty_cons List.isEmpty_nil Bool.and_true
  Bool.true_and Bool.and_self Bool.not_false Bool.not_true Bool.true_or Bool.false_or Bool.or_true
  Bool.or_false beq_self_eq_true beq_iff_eq Bool.and_eq_true bne_iff_ne and_true true_and
  implies_true List.map_cons List.map_nil List.cons_append List.nil_append List.append_nil and_self
attribute [text_ok_proc] noteLit plainLit varLit wordLit preLit nameLit

end Midfall.Proofs.Coverage.Text
