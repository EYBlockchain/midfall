import Midfall.Gen.Shell
import Midfall.Proofs.Coverage.Text.Rules

/-!
# Midfall.Proofs.Coverage.Text.Table: the constants of the verifier contract

## Purpose
The assembly of the verifier refers to about sixty constants by name. The printer writes a name
where its tree has a number, and the generator tests that the number is the constant's value
(`fmtOk`, `Midfall.Gen.Printable`). This file lists the constants once, name and value, and shows
that the section of the contract that declares them (`constLines`) declares this list. The direct
quotient has constants of its own, some hundred, at the end of the same section. Layer: coverage
(SPEC §3).

## Main definitions
* `declared`: the names and values that every contract has.
* `MoreConsts`: more names with their values, none of which is in the first list.
* `tab m code cert X`: what the words of the assembly stand for, with the constants `X` at the end.
  `X` is `MoreConsts.none` when it is left out: the contract with the interpreter.
* `ConstsOk`: the constants of a quotient can be declared; `ConstsOk.more` makes `MoreConsts` of
  them.
* `nodupLit`: the simproc that compares literal names.

## Main statements
* `constTable_constLines`: the section declares `declared`.
* `nodup_scope`: no name is declared twice, nor is it a variable of `verifyProof`.
* `fmtOk_const`, `fmtOk_at`: a number can be written as the name of a constant that every contract
  has exactly if it is the value in the list; `fmtOk_more`: the same for the names of `X`.
* `nameOk_tab`: a variable whose name starts with a small letter is no constant.

## Proof strategy
The names of the first list do not depend on the plan, so every fact on them is a computation on
fixed strings. What is needed of the other names is in the record `MoreConsts`. All constants start
with a capital letter, so a variable that starts with a small one is none of them.

## Assumptions
None.

## Not covered
The case of a contract with the key's payload in it, or with a second contract for the quotient
(`Pins.vkCodehash = none`, `Pins.quotient = some _`): `Plan.build` makes neither.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Constants`, `Midfall.Gen.MemoryMap`; for the
direct quotient PLAN §3, decision 107, and ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Spec.Text

/-- **The constants of the contract**, name and value, in the order of the declarations: for the
    memory map `m`, the hash `code` of the key contract and the hash `cert` of the certificate. -/
def declared (m : LayoutPlan) (code cert : Nat) : List (String × Nat) :=
  [("EXPECTED_VK_PAYLOAD_LENGTH", 32 * m.payloadWords),
   ("EXPECTED_VK_LENGTH", 32 * m.payloadWords + 1), ("EXPECTED_VK_CODEHASH_WORD", code),
   ("EXPECTED_QUOTIENT_CERTIFICATE_HASH_WORD", cert), ("PROOF_LEN_CPTR", proofCptr - 32),
   ("PROOF_CPTR", proofCptr), ("NUM_INSTANCE_CPTR", m.numInstanceCptr),
   ("INSTANCE_CPTR", m.instanceCptr), ("TRANSCRIPT_MPTR", m.low), ("RETURN_MPTR", m.low),
   ("VK_MPTR", m.vkMptr), ("VK_DIGEST_MPTR", m.vkSlot .digest),
   ("NUM_INSTANCES_MPTR", m.vkSlot .numInstances), ("K_MPTR", m.vkSlot .k),
   ("N_INV_MPTR", m.vkSlot .nInv), ("OMEGA_MPTR", m.vkSlot .omega),
   ("OMEGA_INV_MPTR", m.vkSlot .omegaInv), ("OMEGA_INV_TO_L_MPTR", m.vkSlot .omegaInvToL),
   ("HAS_ACCUMULATOR_MPTR", m.vkSlot .hasAccumulator), ("ACC_OFFSET_MPTR", m.vkSlot .accOffset),
   ("NUM_ACC_LIMBS_MPTR", m.vkSlot .numAccLimbs),
   ("NUM_ACC_LIMB_BITS_MPTR", m.vkSlot .numAccLimbBits),
   ("QUOTIENT_CERTIFICATE_HASH_MPTR", m.vkSlot .certHash), ("G1_BASE_MPTR", m.vkSlot .g1),
   ("G2_BASE_MPTR", m.vkSlot .g2), ("NEG_S_G2_BASE_MPTR", m.vkSlot .negSG2),
   ("CHALLENGE_MPTR", m.challengeMptr), ("THETA_MPTR", m.slot .theta), ("BETA_MPTR", m.slot .beta),
   ("GAMMA_MPTR", m.slot .gamma), ("TRASH_CHALLENGE_MPTR", m.slot .trash), ("Y_MPTR", m.slot .y),
   ("X_MPTR", m.slot .x), ("X1_MPTR", m.slot .x1), ("X2_MPTR", m.slot .x2), ("X3_MPTR", m.slot .x3),
   ("X4_MPTR", m.slot .x4), ("F_COM_MPTR", m.slot .fCom), ("PI_MPTR", m.slot .pi),
   ("ACC_LHS_MPTR", m.slot .accLhs), ("ACC_RHS_MPTR", m.slot .accRhs), ("X_N_MPTR", m.slot .xN),
   ("X_N_MINUS_1_INV_MPTR", m.slot .xNMinus1Inv), ("L_LAST_MPTR", m.slot .lLast),
   ("L_BLIND_MPTR", m.slot .lBlind), ("L_0_MPTR", m.slot .l0),
   ("INSTANCE_EVAL_MPTR", m.slot .instanceEval), ("QUOTIENT_EVAL_MPTR", m.slot .quotientEval),
   ("QUOTIENT_MPTR", m.slot .quotient), ("F_EVAL_MPTR", m.slot .fEval), ("V_MPTR", m.slot .v),
   ("FINAL_COM_MPTR", m.slot .finalCom), ("PAIRING_LHS_MPTR", m.slot .pairingLhs),
   ("PAIRING_RHS_MPTR", m.slot .pairingRhs), ("ROT_POINTS_MPTR", m.window .rotPoints),
   ("X1_POWERS_MPTR", m.window .x1Powers), ("Q_COM_MPTR", m.window .qCom),
   ("Q_EVAL_SET_MPTR", m.window .qEvalSet), ("Q_EVAL_CPTR_MPTR", m.window .qEvalCptr),
   ("G1_IDENTITY_MPTR", m.window .g1Identity), ("REVERSED_EVALS_MPTR", m.evalsMptr),
   ("SELECTOR_ACC_MPTR", m.selectorAccMptr), ("QUOTIENT_RETURN_MPTR", m.low),
   ("BATCH_INV_SCRATCH_MPTR", m.selectorAccMptr), ("TRACE_U256_MPTR", m.traceMptr),
   ("ADVICE_COMMS_MPTR_BASE", m.commsBase), ("LOOKUP_M_COMMS_MPTR_BASE", m.lookupMBase),
   ("PERM_Z_COMMS_MPTR_BASE", m.permZBase), ("LOOKUP_HELPER_COMMS_MPTR_BASE", m.lookupHelperBase),
   ("LOOKUP_Z_COMMS_MPTR_BASE", m.lookupZBase), ("TRASHCAN_COMMS_MPTR_BASE", m.trashcanBase),
   ("QUOTIENT_LIMB_COMMS_MPTR_BASE", m.quotientLimbBase), ("FR_MODULUS", frMod),
   ("BLS_P_HI", bPHi), ("BLS_P_MINUS_ONE_LO", bPLo)]

/-- **The section of the constants declares this list.** -/
theorem constTable_constLines (m : LayoutPlan) (code cert : Nat) :
    constTable (constLines m { vkCodehash := some code, certHash := cert }) =
      declared m code cert := by
  simp only [declared, constTable, constLines, pinLines, cursorLines, keyMapLines, slotLines,
    windowLines, commsLines, modulusLines, addr, addr4, word64, decimal, remarks, cmtL, docL,
    blankLine, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append]

/-! ### The names -/

/-- No two of the literal names are equal: the kernel compares lists of characters. -/
theorem nodup_lit {l : List (List Char)} (h : decide l.Nodup = true) :
    (l.map String.ofList).Nodup := by
  refine (of_decide_eq_true h).map fun a b hab => ?_
  rw [← String.toList_ofList (l := a), hab, String.toList_ofList]

open Lean Meta in
/-- `List.Nodup ["…", …]` is true, if it is. -/
simproc_decl nodupLit (List.Nodup _) := fun e => do
  let some (_, es) := e.appArg!.listLit? | return .continue
  let some ss := es.mapM getStringValue? | return .continue
  let h := mkApp2 (mkConst ``nodup_lit) (toExpr (ss.map String.toList))
    (← mkEqRefl (mkConst ``true))
  return .done { expr := mkConst ``True, proof? := ← mkEqTrue h }

/-- **No name is declared twice**, and none is the name of a variable of `verifyProof`. -/
theorem nodup_scope (m : LayoutPlan) (code cert : Nat) :
    ("proof" :: "instances" :: "vk" :: (declared m code cert).map (·.1)).Nodup := by
  simp only [declared, List.map_cons, List.map_nil, nodupLit]

/-- A word that can name a constant: an identifier whose first letter is a capital. -/
def capWord (l : List Char) : Bool :=
  l.head?.any Char.isUpper && l.all fun c => c.isAlphanum || c == '_'
/-- `capWord`, of a string. -/
def capOk (x : String) : Bool := capWord x.toList
/-- A literal name of a constant. -/
theorem capOk_lit {l : List Char} (h : capWord l = true) : capOk (String.ofList l) = true := by
  rwa [capOk, String.toList_ofList]
/-- `capOk "…"` is true, if it is. -/
simproc_decl capLit (capOk _) := litProof capOk ``capOk_lit

/-- A capital letter is no small letter. -/
theorem lower_upper {l : List Char} (h : l.head?.any Char.isLower = true) :
    l.head?.any Char.isUpper = false := by
  cases l with
  | nil => rfl
  | cons c l =>
      simp only [List.head?_cons, Option.any_some, Char.isLower, Char.isUpper, Bool.and_eq_true,
        decide_eq_true_eq, UInt32.le_iff_toNat_le, ge_iff_le, ← Bool.not_eq_true] at h ⊢
      have : 97 ≤ c.val.toNat := h.1
      exact fun h' => absurd (Nat.le_trans this h'.2) (by decide)

/-- The name of a constant is an identifier, and no word of Yul or of the reader. -/
theorem capOk_iff {x : String} (h : capOk x = true) :
    solIdent x = true ∧ isReserved x = false ∧ x.toList.head?.any Char.isUpper = true := by
  simp only [capOk, capWord, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, h1⟩
  · cases hx : x.toList with
    | nil => simp [hx] at h1
    | cons c cs =>
        rw [hx] at h1 h2
        simp only [List.head?_cons, Option.any_some] at h1
        simp only [solIdent, hx, Bool.and_eq_true]
        refine ⟨by simp [Char.isAlpha, h1], List.all_eq_true.2 fun d hd => ?_⟩
        have := List.all_eq_true.1 h2 d (List.mem_cons_of_mem _ hd)
        simp only [Char.isAlphanum, Bool.or_eq_true] at this ⊢
        tauto
  · cases hr : isReserved x with
    | false => rfl
    | true => rw [lower_upper (reserved_lower hr)] at h1; exact absurd h1 (by decide)

/-- **Every name of the list can name a constant.** -/
theorem declared_cap (m : LayoutPlan) (code cert : Nat) :
    ∀ q ∈ declared m code cert, capOk q.1 = true := by
  simp only [declared, List.forall_mem_cons, capLit, List.not_mem_nil, false_implies, implies_true,
    and_true]

/-! ### More constants -/

/-- **More constants for the end of the list**, name and value, with what a lookup needs of the
    names. The direct quotient has them (`ConstsOk.more`); the interpreter has none. -/
structure MoreConsts where
  /-- The names and values, in the order of the declarations. -/
  list : List (String × Nat)
  /-- Each name can name a constant: it starts with a capital. -/
  cap : ∀ q ∈ list, capOk q.1 = true
  /-- None is the one variable in capitals. -/
  cursor : ∀ q ∈ list, q.1 ≠ "Q_EVAL_CPTR"
  /-- None is one of the contract's own. -/
  fresh : ∀ q ∈ list, ∀ m code cert, q.1 ∉ (declared m code cert).map (·.1)
  /-- None occurs twice. -/
  nodup : (list.map (·.1)).Nodup

/-- No more constants. -/
def MoreConsts.none : MoreConsts where
  list := []
  cap _ h := absurd h List.not_mem_nil
  cursor _ h := absurd h List.not_mem_nil
  fresh _ h := absurd h List.not_mem_nil
  nodup := List.nodup_nil

/-- What the words of the contract's assembly stand for: the contract's own constants, then `X`. -/
def tab (m : LayoutPlan) (code cert : Nat) (X : MoreConsts := .none) : Table :=
  asmTable (declared m code cert ++ X.list)

/-- **Every constant can name one.** -/
theorem allConsts_cap (m : LayoutPlan) (code cert : Nat) (X : MoreConsts) :
    ∀ q ∈ declared m code cert ++ X.list, capOk q.1 = true := fun q hq =>
  (List.mem_append.1 hq).elim (declared_cap m code cert q) (X.cap q)

/-- **No constant is declared twice**, and none is the name of a variable of `verifyProof`, with the
    constants `X` at the end. -/
theorem nodup_scope_more (m : LayoutPlan) (code cert : Nat) (X : MoreConsts) :
    ("proof" :: "instances" :: "vk" ::
      (declared m code cert ++ X.list).map (·.1)).Nodup := by
  have hl : ∀ s : String, capOk s = false → s ∉ X.list.map (·.1) := fun s hs h => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    rw [X.cap q hq] at hs; cases hs
  have h := nodup_scope m code cert
  rw [List.map_append]
  change (("proof" :: "instances" :: "vk" :: (declared m code cert).map (·.1)) ++
    X.list.map (·.1)).Nodup
  refine List.nodup_append'.2 ⟨h, X.nodup, fun a ha hx => ?_⟩
  simp only [List.mem_cons] at ha
  rcases ha with rfl | rfl | rfl | ha
  · exact hl _ (by decide) hx
  · exact hl _ (by decide) hx
  · exact hl _ (by decide) hx
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact X.fresh q hq m code cert ha

/-- A constant as an entry of the table: its name and its value. -/
def entryOf (c : SolConst) : String × Nat := (c.name, c.val)

/-- **The constants `cs` of a quotient can be declared** after the contract's own: each line reads
    back; each name is an identifier that starts with a capital; none is declared twice or by the
    contract itself, or is the one variable in capitals. -/
structure ConstsOk (cs : List SolConst) : Prop where
  /-- Each declaration reads back. -/
  line : ∀ c ∈ cs, constOk c = true
  /-- Each name can name a constant. -/
  cap : ∀ c ∈ cs, capOk c.name = true
  /-- None is the variable `Q_EVAL_CPTR` of the opening. -/
  cursor : ∀ c ∈ cs, c.name ≠ "Q_EVAL_CPTR"
  /-- None is one of the contract's own. -/
  fresh : ∀ c ∈ cs, ∀ m code cert, c.name ∉ (declared m code cert).map (·.1)
  /-- None is declared twice. -/
  nodup : (cs.map (·.name)).Nodup

/-- The constants of a quotient as `MoreConsts`: `tab m code cert h.more` is the table of the
    contract that declares them. -/
def ConstsOk.more {cs : List SolConst} (h : ConstsOk cs) : MoreConsts where
  list := cs.map entryOf
  cap q hq := by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq; exact h.cap c hc
  cursor q hq := by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq; exact h.cursor c hc
  fresh q hq := by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq; exact h.fresh c hc
  nodup := by rw [List.map_map]; exact h.nodup

/-- A quotient without constants. -/
theorem ConstsOk.nil : ConstsOk [] where
  line _ h := absurd h List.not_mem_nil
  cap _ h := absurd h List.not_mem_nil
  cursor _ h := absurd h List.not_mem_nil
  fresh _ h := absurd h List.not_mem_nil
  nodup := List.nodup_nil

/-! ### Looking up a word -/

section
variable {X : MoreConsts}

/-- No constant has the name `x`: the table gives `x` the value it has with no constant. -/
theorem lookup_tab {x : String} (m : LayoutPlan) (code cert : Nat)
    (h : ∀ q ∈ declared m code cert ++ X.list, q.1 ≠ x) :
    (tab m code cert X).lookup x = (asmTable []).lookup x := by
  have : (declared m code cert ++ X.list).lookup x = none := by
    rw [List.lookup_eq_none_iff]
    intro q hq
    rw [bne_iff_ne]
    exact fun hx => h q hq hx.symm
  simp only [tab, asmTable, List.lookup, this]

/-- **A variable** can be printed in the assembly of the contract, if its name starts with a small
    letter. -/
@[text_ok] theorem nameOk_tab {x : String} (h : varOk x = true) (m : LayoutPlan)
    (code cert : Nat) : nameOk (tab m code cert X) x = true := by
  obtain ⟨h1, h2⟩ := varOk_iff h
  rwa [nameOk, lookup_tab m code cert]
  rintro q hq rfl
  have := (capOk_iff (allConsts_cap m code cert X q hq)).2.2
  rw [lower_upper h1] at this; exact absurd this (by decide)

/-- The same where there is no constant, in the key contract. -/
@[text_ok] theorem nameOk_none {x : String} (h : varOk x = true) :
    nameOk (asmTable []) x = true := (varOk_iff h).2

/-- The first entry with a name is the only one, if no name occurs twice. -/
theorem lookup_mem : ∀ {l : List (String × Nat)} {q : String × Nat}, (l.map (·.1)).Nodup → q ∈ l →
    l.lookup q.1 = some q.2
  | p :: l, q, hn, hq => by
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 hq with rfl | hq
      · simp [List.lookup]
      · have : (q.1 == p.1) = false := beq_eq_false_iff_ne.2 fun h =>
          hn.1 (h ▸ List.mem_map_of_mem hq)
        simp only [List.lookup, this, lookup_mem hn.2 hq]

/-- A constant's name stands for its value, for every constant of the contract. -/
theorem fmtOk_all (m : LayoutPlan) (code cert : Nat) : ∀ q ∈ declared m code cert ++ X.list, ∀ v,
    fmtOk (tab m code cert X) v (.name q.1) = (q.2 == v) := by
  intro q hq v
  obtain ⟨h1, -, h2⟩ := capOk_iff (allConsts_cap m code cert X q hq)
  have hw : ∀ s : String, s.toList.head?.any Char.isUpper = false → (q.1 == s) = false := by
    rintro s hs; rw [beq_eq_false_iff_ne]; rintro h; rw [h, hs] at h2; exact absurd h2 (by decide)
  have hn := (List.nodup_cons.1 ((List.nodup_cons.1
    (List.nodup_cons.1 (nodup_scope_more m code cert X)).2).2)).2
  simp only [fmtOk, h1, tab, asmTable, List.lookup, hw "true" (by decide), hw "false" (by decide),
    lookup_mem hn hq, Bool.true_and]
  rfl

/-- **The name of a constant that every contract has** stands for its value, whatever constants
    follow. -/
theorem fmtOk_const (m : LayoutPlan) (code cert : Nat) : ∀ q ∈ declared m code cert, ∀ v,
    fmtOk (tab m code cert X) v (.name q.1) = (q.2 == v) := fun q hq =>
  fmtOk_all m code cert q (List.mem_append_left _ hq)

/-- **The name of one of the constants `X`** stands for the value that `X` gives it. -/
theorem fmtOk_more (m : LayoutPlan) (code cert : Nat) : ∀ q ∈ X.list, ∀ v,
    fmtOk (tab m code cert X) v (.name q.1) = (q.2 == v) := fun q hq =>
  fmtOk_all m code cert q (List.mem_append_right _ hq)

/-- The same as `fmtOk_const`, for the entry at place `i`. -/
theorem fmtOk_at (m : LayoutPlan) (code cert : Nat) (X : MoreConsts) (v i : Nat) (s : String)
    (c : Nat) (h : (declared m code cert)[i]? = some (s, c)) :
    fmtOk (tab m code cert X) v (.name s) = (c == v) :=
  fmtOk_const m code cert (s, c) (List.mem_of_getElem? h) v

end

open Lean Meta in
/-- **What each name must stand for**: `fmtOk (tab …) v (.name "…")` becomes `c == v`, for the value
    `c` that the list gives the name. -/
simproc_decl nameLit (fmtOk (tab _ _ _ _) _ (.name _)) := fun e => do
  let some s := getStringValue? e.appArg!.appArg! | return .continue
  let #[m, code, cert, X] := e.appFn!.appFn!.appArg!.getAppArgs | return .continue
  let v := e.appFn!.appArg!
  let ls := mkApp3 (mkConst ``declared) m code cert
  let some l ← delta? ls | return .continue
  let some (_, es) := (← zetaReduce l).listLit? | return .continue
  let some i := es.findIdx? (fun q => getStringValue? q.appFn!.appArg! == some s)
    | return .continue
  let some q := es[i]? | return .continue
  let h ← mkEqRefl (← mkAppM ``some #[q])
  let r ← mkAppM ``BEq.beq #[q.appArg!, v]
  let p := mkAppN (mkConst ``fmtOk_at) #[m, code, cert, X, v, mkNatLit i, toExpr s, q.appArg!, h]
  return .visit { expr := r, proof? := p }

/-- The one variable in capitals. It is no constant: `Q_EVAL_CPTR_MPTR` is one. -/
@[text_ok] theorem nameOk_qEvalCptr {X : MoreConsts} (m : LayoutPlan) (code cert : Nat) :
    nameOk (tab m code cert X) "Q_EVAL_CPTR" = true := by
  rw [nameOk, lookup_tab]
  · decide +kernel
  · have h : ("Q_EVAL_CPTR" :: (declared m code cert).map (·.1)).Nodup := by
      simp only [declared, List.map_cons, List.map_nil, nodupLit]
    exact fun q hq hx => (List.mem_append.1 hq).elim
      (fun hq => (List.nodup_cons.1 h).1 (hx ▸ List.mem_map_of_mem hq)) (fun hq => X.cursor q hq hx)

end Midfall.Proofs.Coverage.Text
