import Proto.Code.LoopGen
import Proto.Code.Excerpt

/-!
# Proto.Code.ParamInst: the check accepts the instance block, for every parameter value

## Purpose
G1 of round 4, first loop. Round 3 checked the excerpt's instance block (19 instances) by kernel
evaluation. Here the block is a function of the number of instances `n`, the calldata pointer
`cptr0` and the first transcript word `t0`, and the check is proved to accept it for every
value, every layout, and every start state satisfying `InstPre`.

## Main definitions
* `instBlockP n cptr0 t0`: the parametric block (`instBlockP_excerpt`: the excerpt's block is
  `instBlockP 19 0x1ee4 5`).
* `InstPre`: what the start state must satisfy.
* `instQ … j m`: the lower bound at the head of iteration `j` (`m = j`) and after its body
  (`m = j + 1`); `instFin`: the lower bound after the block.

## Main statements
* `cw_check`: the check of a `common_word` call site, for any state (per-helper lemma).
* `inst_body`, `inst_post`, `inst_cond`, `inst_init`: the loop rule's obligations, for a
  symbolic iteration `j`.
* `inst_block`: the block as a lower-bound triple.
* `instBlockP_accepts`: **coverage of the instance block for every `n`**, in readable form.

## Proof strategy
The loop rule `Acc1.forN` of `Proto.Code.LoopGen`, with `T j = instQ … j j` and
`U j = instQ … j (j+1)`. Each obligation evaluates the check on a symbolic lower bound with the
conditional rewrite lemmas of `LoopGen` (`check_letE_ok`, `checkL_cons_ok`, …) and `cw_check`;
known values are compared name by name (`look_keepK`), slot sets through `DSet.has_run`.

## Assumptions
`InstPre` (each field is needed by one check; see the field docstrings).

## References
Deployed contract lines 926–940; round 3's `Proto.Code.Excerpt`.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- The context of the parametric blocks: any layout, the excerpt's helper table. -/
def pC (L : Layout) : Ctx := ⟨L, excF, fun _ => none⟩

/-- Iteration `j` of the parametric instance loop. -/
def instBodyP (t0 j : Nat) : List ACode :=
  [.letE "inst_be" (.cd (av "instance_cptr")),
   .assign "success" (.op2 .and (av "success") (.op2 .lt (av "inst_be") (av "r"))),
   .call false ["buf_len"] "common_word" [av "buf_len", av "inst_be"] (cwI (t0 + 1 + j))]

/-- The post block of the instance loop. -/
def instPostP (_ : Nat) : List ACode := [.assign "instance_cptr" (aadd (av "instance_cptr") (al 0x20))]

/-- The parametric instance block. -/
def instBlockP (n cptr0 t0 : Nat) : ACode := .block [
  .call false ["buf_len"] "common_word" [av "buf_len", al n] (cwI t0),
  .letE "instance_cptr" (al cptr0),
  .forN n [.letE "instance_cptr_end" (aadd (av "instance_cptr") (al (32 * n)))]
    (.op2 .lt (av "instance_cptr") (av "instance_cptr_end")) instPostP (instBodyP t0),
  .guard (.op1 .iszero (av "success"))]

/-- The excerpt's instance block is the parametric one at `n = 19`, `cptr0 = 0x1ee4`, `t0 = 5`. -/
theorem instBlockP_excerpt : excIR[3]? = some (instBlockP 19 0x1ee4 5) := rfl

/-- Names the instance block changes. -/
def instNames : List String := ["buf_len", "success", "instance_cptr", "instance_cptr_end", "inst_be"]

/-- `common_word`'s table entry. -/
theorem excF_cw : excF.lookup "common_word" = some ⟨["buf_len", "word"], ["ret"], cwYul⟩ := by
  simp [excF, List.lookup]

open YulSemantics.SyntaxEq in
/-- Every annotated instance of `common_word` erases to its body. -/
theorem cwI_erase (OT : OTable) (i : Nat) :
    stmtsBeq (emitL OT [.store (av "buf_len") "tr" i (av "word"),
      .assign "ret" (aadd (av "buf_len") (al 32))]) cwYul = true := by
  rw [show emitL OT [.store (av "buf_len") "tr" i (av "word"),
      .assign "ret" (aadd (av "buf_len") (al 32))] = cwYul from rfl]
  decide +kernel

/-- **The check of a `common_word` call site**, for any state: the address argument must be
    statically the address of `tr[i]`. -/
theorem cw_check (L : Layout) (fs : Option (List String)) (S : SState) (i : Nat) (a e : AExpr)
    (x : String) (hx : x ∈ S.ns) (hao : a.ok L S = true) (heo : e.ok L S = true)
    (ha : a.stat S.K = some (BitVec.ofNat 256 (L.addr "tr" i))) (hi : i < (L.region "tr").words) :
    (ACode.call false [x] "common_word" [a, e] (cwI i)).check (pC L) fs S =
      .ok ⟨some ⟨S.ns, kset S.K x (some (BitVec.ofNat 256 (L.addr "tr" i) + 32)),
        S.D.write L (L.addr "tr" i, 32) [("tr", i)]⟩, none⟩ := by
  simp [ACode.check, checkL, pC, excF_cw, cwI_erase, cwI, AExpr.ok, AExpr.stat, hao, heo, ha, hx, slotOk, hi,
    fnStart, known, bindE, atE, exitBlock, exitTo, joinO, kset, look_cons, ksetMany, Except.map, Op2.eval]
  done

/-- The lower bound at the loop head (`m = j`) and after the body (`m = j + 1`). -/
def instQ (L : Layout) (S : SState) (n cptr0 t0 j m : Nat) : SState :=
  ⟨"instance_cptr_end" :: "instance_cptr" :: S.ns,
   [("instance_cptr", BitVec.ofNat 256 (cptr0 + 32 * j)),
    ("instance_cptr_end", BitVec.ofNat 256 (cptr0 + 32 * n)),
    ("buf_len", BitVec.ofNat 256 (L.addr "tr" (t0 + 1 + m)))] ++ keepK instNames S,
   S.D.run L "tr" t0 (m + 1)⟩

/-- Hypotheses on the start state of the instance block. -/
structure InstPre (L : Layout) (S : SState) (n cptr0 t0 : Nat) : Prop where
  /-- `buf_len` is assigned, so it must be in scope. -/
  bl : "buf_len" ∈ S.ns
  /-- `success` is assigned. -/
  su : "success" ∈ S.ns
  /-- `r` is read. -/
  r : "r" ∈ S.ns
  /-- `let instance_cptr` needs a fresh name. -/
  ic : "instance_cptr" ∉ S.ns
  /-- `let instance_cptr_end` needs a fresh name. -/
  ie : "instance_cptr_end" ∉ S.ns
  /-- `let inst_be` needs a fresh name. -/
  ib : "inst_be" ∉ S.ns
  /-- The `mstore` address must be statically that of `tr[t0]`. -/
  K : look S.K "buf_len" = some (BitVec.ofNat 256 (L.addr "tr" t0))
  /-- The `n + 1` words written lie in `tr`. -/
  tr : t0 + n < (L.region "tr").words
  /-- The loop condition compares `cptr0 + 32 j` with `cptr0 + 32 n` without wrap-around. -/
  cp : cptr0 + 32 * n < 2 ^ 256

/-- The body block of iteration `j` goes from the head bound `j` to the bound after the body. -/
theorem inst_body (L : Layout) (S : SState) (n cptr0 t0 j : Nat) (fs : Option (List String))
    (hP : InstPre L S n cptr0 t0) (hj : j < n) :
    Acc1 (pC L) fs (instQ L S n cptr0 t0 j j) (.block (instBodyP t0 j)) (instQ L S n cptr0 t0 j (j + 1)) := by
  have hi : t0 + 1 + j < (L.region "tr").words := by have := hP.tr; omega
  apply Acc1.of_check (OMono.empty _)
  rw [check_block_eq]
  simp only [instBodyP]
  rw [checkL_cons_ok (check_letE_ok (by simp [instQ, AExpr.ok]) (by simp [instQ, hP.ib])),
    checkL_cons_ok (check_assign_ok (by simp [instQ, AExpr.ok, hP.su, hP.r]) (by simp [instQ, hP.su])),
    checkL_cons_ok (cw_check _ _ _ _ _ _ _ (by simp [instQ, hP.bl]) (by simp [instQ, AExpr.ok, hP.bl])
      (by simp [instQ, AExpr.ok]) (by simp [instQ, AExpr.stat, look_kset, look_cons]) hi),
    checkL_nil_eq, bindE_ok_eq]
  simp only [exitBlock]
  rw [exitTo_cons (xs := ["inst_be"]) rfl]
  refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
  · intro y v hy
    simp only [instQ, List.cons_append, List.nil_append, look_cons, look_keepK] at hy
    simp only [instQ, List.cons_append, List.nil_append]
    rw [look_scopeK]
    simp only [look_kset, look_cons, look_keepK, AExpr.stat]
    split at hy
    · rename_i h; subst h; simp at hy ⊢; exact hy
    split at hy
    · rename_i h; subst h; simp at hy ⊢; exact hy
    split at hy
    · rename_i h; subst h; simp at hy ⊢
      exact ⟨hP.bl, by rw [← hy, show t0 + 1 + (j + 1) = t0 + 1 + j + 1 by omega, addr_succ]⟩
    split at hy
    · rename_i hm
      simp only [instNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hm
      simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, h6, hy, instNames, h1, h2,
        h3, h4, h5]
    · cases hy
  · have := DLe.run_succ_store L S.D "tr" t0 (j + 1)
    rw [show t0 + (j + 1) = t0 + 1 + j by omega] at this
    exact this

/-- `lt` on two small literals. -/
theorem lt_eval_ofNat (a b : Nat) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    Op2.lt.eval (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = b2w (decide (a < b)) := by
  simp [Op2.eval, BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The post block: `instance_cptr += 32` takes the bound after the body of iteration `j` to the
    head bound of iteration `j + 1`. -/
theorem inst_post (L : Layout) (S : SState) (n cptr0 t0 j : Nat) (fs : Option (List String))
    (hP : InstPre L S n cptr0 t0) :
    Acc1 (pC L) fs (instQ L S n cptr0 t0 j (j + 1)) (.block (instPostP j))
      (instQ L S n cptr0 t0 (j + 1) (j + 1)) := by
  apply Acc1.of_check (OMono.empty _)
  rw [check_block_eq]
  simp only [instPostP]
  rw [checkL_cons_ok (check_assign_ok (by simp [instQ, AExpr.ok]) (by simp [instQ])),
    checkL_nil_eq, bindE_ok_eq]
  simp only [exitBlock]
  rw [exitTo_mk]
  refine ⟨_, rfl, rfl, rfl, ?_, DLe.refl _ _⟩
  intro y v hy
  simp only [instQ, List.cons_append, List.nil_append, look_cons, look_keepK] at hy
  simp only [instQ, List.cons_append, List.nil_append]
  rw [look_scopeK]
  simp only [look_kset, look_cons, look_keepK, AExpr.stat]
  split at hy
  · rename_i h; subst h; simp [Op2.eval] at hy ⊢
    rw [← hy, BitVec.ofNat_add_ofNat, show cptr0 + 32 * j + 32 = cptr0 + 32 * (j + 1) by omega]
  split at hy
  · rename_i h; subst h; simp at hy ⊢; exact hy
  split at hy
  · rename_i h; subst h; simp at hy ⊢; exact ⟨hP.bl, hy⟩
  split at hy
  · rename_i hm
    simp only [instNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hm
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, h6, hy, instNames, h1, h2,
      h3, h4, h5]
  · cases hy

/-- The loop condition at the head bound `j`. -/
theorem inst_cond (L : Layout) (S : SState) (n cptr0 t0 j : Nat) (hP : InstPre L S n cptr0 t0)
    (hj : j ≤ n) :
    (AExpr.op2 .lt (av "instance_cptr") (av "instance_cptr_end")).ok L (instQ L S n cptr0 t0 j j) = true ∧
    (AExpr.op2 .lt (av "instance_cptr") (av "instance_cptr_end")).stat (instQ L S n cptr0 t0 j j).K =
      some (b2w (decide (j < n))) := by
  have h1 : cptr0 + 32 * j < 2 ^ 256 := by have := hP.cp; omega
  refine ⟨by simp [instQ, AExpr.ok], ?_⟩
  simp [instQ, AExpr.stat, look_cons, lt_eval_ofNat _ _ h1 hP.cp]

/-- The state after `buf_len := common_word(buf_len, n)` (exactly as the check computes it). -/
def instP0 (L : Layout) (S : SState) (t0 : Nat) : SState :=
  ⟨S.ns, kset S.K "buf_len" (some (BitVec.ofNat 256 (L.addr "tr" t0) + 32)),
   S.D.write L (L.addr "tr" t0, 32) [("tr", t0)]⟩

/-- The state after `let instance_cptr := cptr0` (exactly as the check computes it). -/
def instP1 (L : Layout) (S : SState) (cptr0 t0 : Nat) : SState :=
  ⟨"instance_cptr" :: S.ns, kset (instP0 L S t0).K "instance_cptr" (some (BitVec.ofNat 256 cptr0)),
   (instP0 L S t0).D⟩

/-- The loop's `init` block takes `instP1` to the head bound of iteration 0. -/
theorem inst_init (L : Layout) (S : SState) (n cptr0 t0 : Nat) (fs : Option (List String))
    (hP : InstPre L S n cptr0 t0) :
    Acc (pC L) fs (instP1 L S cptr0 t0)
      [.letE "instance_cptr_end" (aadd (av "instance_cptr") (al (32 * n)))]
      (instQ L S n cptr0 t0 0 0) := by
  apply Acc.of_check (OMono.empty _)
  rw [checkL_cons_ok (check_letE_ok (by simp [instP1, AExpr.ok]) (by simp [instP1, instP0, hP.ie])),
    checkL_nil_eq]
  refine ⟨_, rfl, rfl, rfl, ?_, DSet.write_one L S.D "tr" t0⟩
  intro y v hy
  simp only [instQ, List.cons_append, List.nil_append, look_cons, look_keepK] at hy
  simp only [instP1, instP0, look_kset, AExpr.stat]
  split at hy
  · rename_i h; subst h; simp at hy ⊢; exact hy
  split at hy
  · rename_i h; subst h; simp [Op2.eval] at hy ⊢; rw [← hy, BitVec.ofNat_add_ofNat]
  split at hy
  · rename_i h; subst h; simp at hy ⊢; rw [← hy, addr_succ]
  split at hy
  · rename_i hm
    simp only [instNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hm
    simp [Ne.symm h1, Ne.symm h3, Ne.symm h4, hy]
  · cases hy

/-- The instance loop's erased body. -/
def instBodyYul : List (Stmt EVM.Op) := emitL (fun _ => none) (instBodyP 0 0)

open YulSemantics.SyntaxEq in
/-- Every iteration of the instance loop erases to iteration 0. -/
theorem inst_erase (L : Layout) (t0 i : Nat) :
    (stmtsBeq (emitL (pC L).OT (instBodyP t0 i)) (emitL (pC L).OT (instBodyP t0 0)) &&
      stmtsBeq (emitL (pC L).OT (instPostP i)) (emitL (pC L).OT (instPostP 0))) = true := by
  rw [show emitL (pC L).OT (instBodyP t0 i) = instBodyYul from rfl,
    show emitL (pC L).OT (instBodyP t0 0) = instBodyYul from rfl,
    show emitL (pC L).OT (instPostP i) = emitL (fun _ => none) (instPostP 0) from rfl,
    show emitL (pC L).OT (instPostP 0) = emitL (fun _ => none) (instPostP 0) from rfl]
  decide +kernel

/-- The state after the loop (the head bound of iteration `n`, restricted to the block's scope). -/
def instLoopEnd (L : Layout) (S : SState) (n cptr0 t0 : Nat) : SState :=
  ⟨"instance_cptr" :: S.ns, scopeK ("instance_cptr" :: S.ns) (instQ L S n cptr0 t0 n n).K,
   (instQ L S n cptr0 t0 n n).D⟩

/-- **The instance loop is accepted for every `n`** (as a lower-bound triple). -/
theorem inst_loop (L : Layout) (S : SState) (n cptr0 t0 : Nat) (fs : Option (List String))
    (hP : InstPre L S n cptr0 t0) :
    Acc1 (pC L) fs (instP1 L S cptr0 t0)
      (.forN n [.letE "instance_cptr_end" (aadd (av "instance_cptr") (al (32 * n)))]
        (.op2 .lt (av "instance_cptr") (av "instance_cptr_end")) instPostP (instBodyP t0))
      (instLoopEnd L S n cptr0 t0) :=
  Acc1.forN (fun j => instQ L S n cptr0 t0 j j) (fun j => instQ L S n cptr0 t0 j (j + 1))
    (inst_erase L t0) (inst_init L S n cptr0 t0 fs hP)
    (fun j hj => ⟨(inst_cond L S n cptr0 t0 j hP (by omega)).1, _,
      (inst_cond L S n cptr0 t0 j hP (by omega)).2, by simp [hj, b2w]⟩)
    ⟨(inst_cond L S n cptr0 t0 n hP (by omega)).1, by
      rw [(inst_cond L S n cptr0 t0 n hP (by omega)).2]; simp [b2w]⟩
    (fun j hj => inst_body L S n cptr0 t0 j fs hP hj)
    (fun j _ => inst_post L S n cptr0 t0 j fs hP)
    (exitTo_cons (xs := ["instance_cptr_end"]) rfl)

/-- The lower bound after the whole instance block. -/
def instFin (L : Layout) (S : SState) (n t0 : Nat) : SState :=
  ⟨S.ns, ("buf_len", BitVec.ofNat 256 (L.addr "tr" (t0 + 1 + n))) :: keepK instNames S, S.D.run L "tr" t0 (n + 1)⟩

/-- **The instance block is accepted for every `n`** (as a lower-bound triple). -/
theorem inst_block (L : Layout) (S : SState) (n cptr0 t0 : Nat) (fs : Option (List String))
    (hP : InstPre L S n cptr0 t0) :
    Acc1 (pC L) fs S (instBlockP n cptr0 t0) (instFin L S n t0) := by
  have ht0 : t0 < (L.region "tr").words := by have := hP.tr; omega
  refine Acc1.weaken (Acc1.block (T := instLoopEnd L S n cptr0 t0) ?_ (exitTo_cons (xs := ["instance_cptr"]) rfl)) ?_
  · refine Acc.cons (T1 := instP0 L S t0) ?_ (Acc.cons (T1 := instP1 L S cptr0 t0) ?_
      (Acc.cons (inst_loop L S n cptr0 t0 fs hP) (Acc.cons ?_ (Acc.nil (SLe.refl _ _)))))
    · exact Acc1.of_check (OMono.empty _) ⟨_, cw_check L fs S t0 _ _ _ hP.bl (by simp [AExpr.ok, hP.bl])
        rfl (by simp [AExpr.stat, hP.K]) ht0, rfl, OLe.refl _ _⟩
    · exact Acc1.of_check (OMono.empty _) ⟨_, check_letE_ok rfl (by simp [instP0, hP.ic]), rfl,
        OLe.refl _ _⟩
    · refine Acc1.of_check (OMono.empty _) ⟨_, check_guard_unknown (by simp [instLoopEnd, AExpr.ok, hP.su])
        ?_, rfl, OLe.refl _ _⟩
      simp [instLoopEnd, AExpr.stat, look_scopeK, instQ, look_cons, look_keepK, instNames]
  · refine ⟨rfl, ?_, DLe.refl _ _⟩
    intro y v hy
    simp only [instFin, look_cons, look_keepK] at hy
    simp only [instLoopEnd, look_scopeK, instQ, List.cons_append, List.nil_append, look_cons, look_keepK]
    split at hy
    · rename_i h; subst h; simp at hy ⊢; exact ⟨hP.bl, hy⟩
    split at hy
    · rename_i hm
      simp only [instNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hm
      simp [Ne.symm h1, Ne.symm h3, Ne.symm h4, hy, h6, instNames, h1, h2, h3, h4, h5]
    · cases hy

/-- **Coverage of the instance block, for every `n`.**

    In words: for every number of instances `n`, calldata pointer `cptr0`, transcript start word
    `t0`, layout `L` and function scope `fs`, and for every static state `S` satisfying
    `InstPre` (the names `buf_len`, `success`, `r` in scope and the loop's own names not; `buf_len`
    statically the address of `tr[t0]`; `tr[t0 … t0+n]` inside the region; no overflow of the
    calldata pointer `cptr0 + 32 n`), the check accepts the block, no run leaves, and if a run ends
    normally, the static state there has the same scope, knows `buf_len` is the address of
    `tr[t0+n+1]`, still knows every value it knew of a name in scope that the block does not
    change, and has as meaningful slots `tr[t0 … t0+n]` plus every slot meaningful before whose
    bytes miss those words.

    Hypotheses: each field of `InstPre` is needed by one check (`let` needs a fresh name, `:=` and
    reads need names in scope, the `mstore` needs its address and its slot in the region, the loop
    condition needs `cptr0 + 32 n` without wrap-around).

    What it does not say: anything about the meaning; that the exit state is exactly this one (it
    knows at least this). -/
theorem instBlockP_accepts (L : Layout) (n cptr0 t0 : Nat) (fs : Option (List String)) (S : SState)
    (hP : InstPre L S n cptr0 t0) :
    ∃ R, (instBlockP n cptr0 t0).check (pC L) fs S = .ok R ∧ R.lv = none ∧
      ∀ S', R.nx = some S' →
        S'.ns = S.ns ∧
        look S'.K "buf_len" = some (BitVec.ofNat 256 (L.addr "tr" (t0 + 1 + n))) ∧
        (∀ x v, x ∉ instNames → x ∈ S.ns → look S.K x = some v → look S'.K x = some v) ∧
        (∀ r i, (r = "tr" ∧ t0 ≤ i ∧ i ≤ t0 + n) ∨
            ((L.addr r i + 32 ≤ L.addr "tr" t0 ∨ L.addr "tr" t0 + 32 * (n + 1) ≤ L.addr r i) ∧
              S.D.has L r i = true) →
          S'.D.has L r i = true) := by
  obtain ⟨R, h, hlv, hnx⟩ := inst_block L S n cptr0 t0 fs hP S (SLe.refl _ _)
  refine ⟨R, h, hlv, fun S' hS' => ?_⟩
  rw [hS'] at hnx
  have hle : SLe L (instFin L S n t0) S' := hnx
  refine ⟨hle.ns, hle.K _ _ (by simp [instFin, look_cons]), fun x v hx hxs hv => hle.K x v ?_,
    fun r i hri => hle.D r i ?_⟩
  · simp only [instFin, look_cons, look_keepK]
    have : ¬ "buf_len" = x := fun h => hx (h ▸ by simp [instNames])
    simp [this, hx, hxs, hv]
  · simp only [instFin]
    rw [DSet.has_run]
    rcases hri with ⟨rfl, h1, h2⟩ | h
    · exact Or.inl ⟨rfl, h1, by omega⟩
    · exact Or.inr h

end Proto.AC
