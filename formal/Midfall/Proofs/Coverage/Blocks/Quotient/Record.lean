import Midfall.Proofs.Coverage.Blocks.Quotient.Ma7Bytes

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Record: loops over fixed-width records

## Purpose
What the loop groups of `modarith7` (template 943–1035) share. A group is a counted loop over
records of fixed width; a record (or each of its seven limbs) is: read a few fields at the program
counter, advance it, add one term to `q_acc`. This file proves both levels once: `grp_ok`, a loop
whose body moves `q_pc` by the width; `rec_ok`, a body that reads fields and accumulates a term.
A group's own proof is then its field reads and its term (`Ma7Groups.lean`).

## Main definitions
* `nsM`, `KM`, `SM`: the scope, the known values and the bound in the middle of `modarith7`.
* `SX xs ks`: the bound inside a group's loops: `xs`, `ks` are the group's own names and those
  of them that are known.
* `loopNs`, `Own`: which names a group may own, and the condition on `xs`, `ks`.
* `decls`: the state after reading fields.

## Main statements
* `Acc1.block_to`: closing a block into a given bound.
* `grp_ok`: the loop rule for a group.
* `accAdd_ok`: `q_acc := addmod(q_acc, t, r)` for any accepted `t`.
* `constRead_ok`, `load_ok`: the two reads a term is made of.
* `rec_ok`: one record.
* `read3_ok`: the three-field read shared by the linear, row and extra-term records.

## Proof strategy
The check is never unfolded on a whole body: each statement is one application of `Acc1.letE_low`
or `Acc1.assign_low`, so the lemmas hold for any `xs`, `ks`. `grp_ok` is `Acc1.cloop` with the
bound at iteration `j` having `q_pc` at byte `k0 + w j`.

## Assumptions
The start facts `QPre`; `Own xs ks`, decided at each use.

## References
`CLoop.lean` (`Acc1.cloop`), `Ma7Bytes.lean` (`Rec3`), SPEC §18.10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

/-! ### Any code -/

/-- **Closing a block into a given bound** `U` of the same scope: the names the body declared (`ys`)
    are dropped; every known value of `U` is one of a name in scope, known at the body's end. -/
theorem Acc1.block_to {C : Ctx} {fs : Option (List String)} {T T' U : SState} {b : List ACode}
    (ys : List String) (h : Acc C fs T b T') (hns : T'.ns = ys ++ T.ns) (hU : U.ns = T.ns)
    (hc : U.clean = false) (hf : U.flags = [])
    (hK : ∀ p ∈ U.K, p.1 ∈ T.ns ∧ look T'.K p.1 = some p.2) (hD : DLe C.L U.D T'.D) :
    Acc1 C fs T (.block b) U := by
  refine Acc1.weaken (Acc1.block h (exitTo_cons hns))
    ⟨hU.symm, fun x v hx => ?_, hD, FLe.of_bot hc hf⟩
  obtain ⟨h1, h2⟩ := hK _ (look_mem hx)
  simp only [look_scopeK, h1, ite_true]
  exact h2

/-- **The state after `let`s of known values**: the names and values `ds`, innermost first, over
    `T`; then `x` holds `v`. -/
def decls (ds : List (String × U256)) (x : String) (v : U256) (T : SState) : SState :=
  ⟨ds.map Prod.fst ++ T.ns, (x, v) :: ds ++ T.K, T.D, false, []⟩

/-- Setting a name to a known value, as a new innermost binding. -/
theorem kle_kset (K : List (String × U256)) (x : String) {o : Option U256} {v : U256}
    (h : o = some v) : KLe ((x, v) :: K) (kset K x o) := by
  subst h
  intro y w hy
  rw [look_kset]
  simpa only [look_cons] using hy

/-- **`let x := e` with `e` known**: `x` is known. -/
theorem Acc1.letE_known {C : Ctx} {fs : Option (List String)} {T : SState} {x : String}
    {e : AExpr} {v : U256} (he : e.ok C.L T = true) (hv : e.stat T.K = some v)
    (hx : x ∉ T.ns) (hf : C.L.varFree x = true) :
    Acc1 C fs T (.letE x e) ⟨x :: T.ns, (x, v) :: T.K, T.D, false, []⟩ :=
  Acc1.letE_low he hx hf (kle_kset _ _ hv)

/-- **`x := e` with `e` known**: `x` is known. -/
theorem Acc1.assign_known {C : Ctx} {fs : Option (List String)} {T : SState} {x : String}
    {e : AExpr} {v : U256} (he : e.ok C.L T = true) (hv : e.stat T.K = some v)
    (hx : x ∈ T.ns) (hf : C.L.varFree x = true) :
    Acc1 C fs T (.assign x e) ⟨T.ns, (x, v) :: T.K, T.D, false, []⟩ :=
  Acc1.assign_low he hx hf (kle_kset _ _ hv)

/-! ### The middle of `modarith7` -/

section
variable {cfg : QCfg} {prog : List QInstr} {F : Fns}

/-- Every name but the key's address variable may be assigned. -/
theorem varFree_q {x : String} (h : x ≠ "vk") : (qC cfg prog F).L.varFree x = true := by
  simp [qC, Layout.varFree, qrom, qRom_var, h]

/-- **The scope in the middle of `modarith7`**: the arm's nine names, the opcode, the registers,
    the start state's. -/
def nsM (S0 : SState) : List String :=
  ["q_product_count", "q_mem_count", "q_pairwise_count", "q_row_count", "q_lin_count",
    "q_counts_word", "q_acc", "q_cond_ptr", "q_flags", "q_op"] ++ regs ++ S0.ns

variable (cfg prog) in
/-- **The known values in the middle of `modarith7`**, `q_pc` at program byte `pc`: the counts, the
    flags, the condition pointer, the opcode, and the registers after the spill (`q_has_top`
    unchanged, `q_top` and `q_acc` unknown). -/
def KM (a : QAbs) (m : MA7) (pc : Nat) : List (String × U256) :=
  [("q_pc", BitVec.ofNat 256 (cfg.progAddr + pc)),
   ("q_lin_count", BitVec.ofNat 256 m.lin.length),
   ("q_row_count", BitVec.ofNat 256 m.rows.length),
   ("q_pairwise_count", BitVec.ofNat 256 m.pairs.length),
   ("q_mem_count", BitVec.ofNat 256 m.mems.length),
   ("q_product_count", BitVec.ofNat 256 m.prods.length), ("q_flags", BitVec.ofNat 256 m.flags),
   ("q_cond_ptr", BitVec.ofNat 256 (m.cond.getD 0)), ("q_op", BitVec.ofNat 256 0x21),
   ("q_has_top", BitVec.ofNat 256 a.top.toNat),
   ("q_sp", BitVec.ofNat 256 (cfg.stackAddr (qlen prog) + 32 * a.pushD)),
   ("q_end", BitVec.ofNat 256 (cfg.progAddr + qlen prog)),
   ("q_program_mptr", BitVec.ofNat 256 cfg.progAddr),
   ("q_const_mptr", BitVec.ofNat 256 cfg.constAddr)]

variable (cfg prog) in
/-- **The bound inside a group's loops**, `q_pc` at program byte `pc`: the middle of the arm, with
    the group's own names `xs` declared and `ks` known. -/
def SX (S0 : SState) (a : QAbs) (m : MA7) (xs : List String) (ks : List (String × U256))
    (pc : Nat) : SState :=
  ⟨xs ++ nsM S0, ks ++ KM cfg prog a m pc, Dh cfg prog S0 a.pushD, false, []⟩

variable (cfg prog) in
/-- **The bound in the middle of `modarith7`**, `q_pc` at program byte `pc`. -/
abbrev SM (S0 : SState) (a : QAbs) (m : MA7) (pc : Nat) : SState := SX cfg prog S0 a m [] [] pc

/-- The names a group owns across its loops: the counters and a row's left value. -/
def loopNs : List String :=
  ["q_lin_block", "q_i", "q_row_block", "q_lhs", "q_lhs_value", "q_pair_block", "q_mem_block",
    "q_product_block"]

/-- The names a record declares and drops, and the accumulator: never known inside a loop. -/
def recNs : List String := ["q_word", "qconst", "q_ptr", "q_rhs", "q_acc"]

/-- **The group's own names `xs` and their known values `ks`**: `xs` are names a group may own;
    each value in `ks` is that of a name of `xs`, given once. -/
def Own (xs : List String) (ks : List (String × U256)) : Prop :=
  (∀ x ∈ xs, x ∈ loopNs) ∧ ∀ p ∈ ks, p.1 ∈ xs ∧ look ks p.1 = some p.2

/-- No values, no names. -/
theorem Own.nil : Own [] [] := ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩

/-- One more own name, with its value. -/
theorem Own.cons {xs : List String} {ks : List (String × U256)} (h : Own xs ks) {x : String}
    {v : U256} (hx : x ∈ loopNs) (hn : x ∉ xs) : Own (x :: xs) ((x, v) :: ks) := by
  refine ⟨fun y hy => ?_, fun p hp => ?_⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact h.1 y hy
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨List.mem_cons_self, by simp [look_cons]⟩
    · have hne : x ≠ p.1 := fun e => hn (e ▸ (h.2 p hp).1)
      exact ⟨List.mem_cons_of_mem _ (h.2 p hp).1,
        by rw [look_cons, ite_eq_right hne]; exact (h.2 p hp).2⟩

/-- One more own name, its value not known. -/
theorem Own.name {xs : List String} {ks : List (String × U256)} (h : Own xs ks) {x : String}
    (hx : x ∈ loopNs) : Own (x :: xs) ks :=
  ⟨fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact h.1 y hy,
   fun p hp => ⟨List.mem_cons_of_mem _ (h.2 p hp).1, (h.2 p hp).2⟩⟩

/-- **A name outside the group's own is read through `ks`.** -/
theorem Own.look {xs : List String} {ks K : List (String × U256)} (h : Own xs ks) {x : String}
    (hx : x ∉ loopNs) : Midfall.Ir.look (ks ++ K) x = Midfall.Ir.look K x := by
  have : ∀ p ∈ ks, p.1 ≠ x := fun p hp e => hx (e ▸ h.1 _ (h.2 p hp).1)
  clear h
  induction ks with
  | nil => rfl
  | cons p ks ih =>
      rw [List.cons_append, look_cons, ite_eq_right (this p List.mem_cons_self)]
      exact ih fun q hq => this q (List.mem_cons_of_mem _ hq)

/-- A value the group owns is read in `ks`. -/
theorem look_append_some {ks K : List (String × U256)} {x : String} {v : U256}
    (h : look ks x = some v) : look (ks ++ K) x = some v := by
  induction ks with
  | nil => simp [look] at h
  | cons p ks ih =>
      rw [List.cons_append, look_cons] at *
      split <;> simp_all

/-- No known value of the middle of the arm is a name a group owns, declares or accumulates in;
    each is that of a name in scope, given once. -/
theorem KM_keys (S0 : SState) (a : QAbs) (m : MA7) (pc : Nat) :
    ∀ p ∈ KM cfg prog a m pc, p.1 ∈ nsM S0 ∧ p.1 ∉ loopNs ∧ p.1 ∉ recNs ∧
      look (KM cfg prog a m pc) p.1 = some p.2 := by
  intro p hp
  simp only [KM, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> simp [nsM, regs, loopNs, recNs, KM, look_cons]

/-- **Only `q_pc` depends on the program byte.** -/
theorem KM_pc (a : QAbs) (m : MA7) (pc pc' : Nat) {x : String} (hx : x ≠ "q_pc") :
    look (KM cfg prog a m pc') x = look (KM cfg prog a m pc) x := by
  simp only [KM, look_cons, ite_eq_right (Ne.symm hx)]

/-- The names of the groups and of the records are not in the middle's scope, but `q_acc`. -/
theorem fresh_nsM {S0 : SState} (hP : QPre cfg prog S0) :
    (∀ x ∈ loopNs, x ∉ nsM S0) ∧ "q_word" ∉ nsM S0 ∧ "qconst" ∉ nsM S0 ∧ "q_ptr" ∉ nsM S0 ∧
      "q_rhs" ∉ nsM S0 := by
  have fr := hP.fr
  simp [loopNs, nsM, regs, fr]

/-- **The known values at `SX`** are of names in scope, each given once. -/
theorem SX_keys {S0 : SState} {a : QAbs} {m : MA7} {xs : List String}
    {ks : List (String × U256)} (ho : Own xs ks) (pc : Nat) :
    ∀ p ∈ (SX cfg prog S0 a m xs ks pc).K, p.1 ∈ (SX cfg prog S0 a m xs ks pc).ns ∧
      look (SX cfg prog S0 a m xs ks pc).K p.1 = some p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ⟨List.mem_append_left _ (ho.2 p hp).1, look_append_some (ho.2 p hp).2⟩
  · obtain ⟨h1, h2, -, h4⟩ := KM_keys S0 a m pc p hp
    exact ⟨List.mem_append_right _ h1, (ho.look h2).trans h4⟩

/-! ### The loop of a group -/

open YulSemantics.SyntaxEq in
/-- **The loop rule for a group** (outer or inner loop): the counter `i` is a fresh group name, the
    bound is known to be `n < 256`, every iteration erases to the same Yul and moves `q_pc` by
    `w` bytes. Then the loop moves it from `k0` to `k0 + w n`. -/
theorem grp_ok {S0 : SState} (hP : QPre cfg prog S0) (a : QAbs) (m : MA7) {xs : List String}
    {ks : List (String × U256)} (ho : Own xs ks) {n : Nat} (w k0 : Nat) {i : String}
    {bound : PExpr} {body : Nat → List PCode} (hi : i ∈ loopNs) (hix : i ∉ xs) (hn : n < 256)
    (hbnd : bound = pd n ∨ ∃ x, bound = pv x ∧ x ∉ loopNs ∧ x ∈ nsM S0 ∧
      ∀ pc, look (KM cfg prog a m pc) x = some (BitVec.ofNat 256 n))
    (herase : ∀ j, stmtsBeq (emitL (toACodeL (body j))) (emitL (toACodeL (body 0))) = true)
    (hbody : ∀ j, j < n → Acc1 (qC cfg prog F) none
      (SX cfg prog S0 a m (i :: xs) ((i, BitVec.ofNat 256 j) :: ks) (k0 + w * j))
      (.block (toACodeL (body j)))
      (SX cfg prog S0 a m (i :: xs) ((i, BitVec.ofNat 256 j) :: ks) (k0 + w * (j + 1)))) :
    Acc1 (qC cfg prog F) none (SX cfg prog S0 a m xs ks k0) (cloopPC n i bound body).toACode
      (SX cfg prog S0 a m xs ks (k0 + w * n)) := by
  -- Strategy: `Acc1.cloop`; its bound with the counter is `SX` with one more own name.
  have hv : i ≠ "vk" := fun e => absurd (e ▸ hi) (by decide)
  refine Acc1.cloop (fun j => SX cfg prog S0 a m xs ks (k0 + w * j)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun j p hp => (SX_keys ho _ p hp).1) (SLe.refl _ _) ?_
    (varFree_q hv) (by omega) ?_ herase hbody
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact hix h
    · exact (fresh_nsM hP).1 i hi h
  · intro j _
    rcases hbnd with rfl | ⟨x, rfl, hx, hxs, hl⟩
    · exact ⟨rfl, rfl⟩
    · have hxi : i ≠ x := fun e => hx (e ▸ hi)
      refine ⟨by simp [PExpr.toAExpr, AExpr.ok, cnt, SX, hxs], ?_⟩
      simp only [PExpr.toAExpr, AExpr.stat, cnt, SX, look_cons, ite_eq_right hxi]
      exact (ho.look hx).trans (hl _)

/-! ### One record -/

/-- **`q_acc := addmod(q_acc, t, r)`** for any term `t` the check accepts, where the accumulator's
    value is not known. -/
theorem accAdd_ok {T : SState} {t : PExpr} (ht : t.toAExpr.ok (qLayout cfg prog) T = true)
    (ha : "q_acc" ∈ T.ns) (hr : "r" ∈ T.ns) (hl : look T.K "q_acc" = none) :
    Acc1 (qC cfg prog F) none T (accAddPC t).toACode ⟨T.ns, T.K, T.D, false, []⟩ := by
  rw [accAddPC_toACode]
  exact Acc1.assign_low (by simp [AExpr.ok, ha, hr]; exact ht) ha
    (varFree_q (by decide)) (KLe.kset_fresh _ hl)

/-- **A constant read is accepted** where `qconst` is a constant's index. -/
theorem constRead_ok (h : Fit cfg prog) {S0 T : SState} {d c : Nat} (hD : T.D = Dh cfg prog S0 d)
    (hc : cfg.c8 c = true) (h1 : "qconst" ∈ T.ns) (h2 : "q_const_mptr" ∈ T.ns)
    (h3 : look T.K "qconst" = some (BitVec.ofNat 256 c))
    (h4 : look T.K "q_const_mptr" = some (BitVec.ofNat 256 cfg.constAddr)) :
    (constReadPX cfg c).toAExpr.ok (qLayout cfg prog) T = true := by
  simp only [QCfg.c8, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [constReadPX_toAExpr, AExpr.ok, AExpr.stat, h1, h2, h3, h4, decide_true, Bool.true_and,
    Op2.eval, toNat_ofNat_small (show 5 < 2 ^ 32 by decide), bv_shl, bv_add, hD]
  exact const_ok h S0 d c hc.1

/-- **A data read is accepted** where the variable `x` holds a data pointer. -/
theorem load_ok (h : Fit cfg prog) {S0 T : SState} (hP : QPre cfg prog S0) {d p : Nat}
    {x : String} (hD : T.D = Dh cfg prog S0 d) (hp : cfg.dptr (qlen prog) p = true)
    (h1 : x ∈ T.ns) (h2 : look T.K x = some (BitVec.ofNat 256 p)) :
    (AExpr.load (av x) "data" (dIdx cfg (qlen prog) p)).ok (qLayout cfg prog) T = true := by
  simp only [QCfg.dptr, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hp16, hp1⟩, hp2⟩, hp3⟩ := hp
  have hpa : cfg.dataAddr (qlen prog) + 32 * ((p - cfg.dataAddr (qlen prog)) / 32) = p := by omega
  simp [AExpr.ok, AExpr.stat, h1, h2, hD, dIdx, Layout.addr, qreg_data h, slotOk, hpa, hp3,
    hasQ_data h hP d _ hp3]

/-- **One record**: a body that reads the fields `ds` (their names are record or group names, but
    not the accumulator), moves `q_pc` by `w`, and adds an accepted term to `q_acc`, moves the
    bound by `w`. Shared by every record of `modarith7`. -/
theorem rec_ok {S0 : SState} (hP : QPre cfg prog S0) {a : QAbs} {m : MA7} {xs : List String}
    {ks : List (String × U256)} (ho : Own xs ks) {k w : Nat} {rd : List PCode} {t : PExpr}
    (ds : List (String × U256)) (hds : ∀ p ∈ ds, p.1 ∈ "q_lhs" :: recNs ∧ p.1 ≠ "q_acc" ∧ p.1 ∉ xs)
    (hrd : Acc (qC cfg prog F) none (SX cfg prog S0 a m xs ks k) (toACodeL rd)
      (decls ds "q_pc" (BitVec.ofNat 256 (cfg.progAddr + (k + w))) (SX cfg prog S0 a m xs ks k)))
    (ht : t.toAExpr.ok (qLayout cfg prog) (decls ds "q_pc"
      (BitVec.ofNat 256 (cfg.progAddr + (k + w))) (SX cfg prog S0 a m xs ks k)) = true) :
    Acc1 (qC cfg prog F) none (SX cfg prog S0 a m xs ks k) (.block (toACodeL (rd ++ [accAddPC t])))
      (SX cfg prog S0 a m xs ks (k + w)) := by
  -- Strategy: the reads, then `accAdd_ok`; `block_to` drops the fields; a value known before is
  -- not shadowed by a field, and only `q_pc` moved.
  have hl : ∀ x, (∀ p ∈ ds, p.1 ≠ x) → ∀ K, look (ds ++ K) x = look K x := by
    clear hrd ht hds
    intro x hx K
    induction ds with
    | nil => rfl
    | cons p ds ih =>
        rw [List.cons_append, look_cons, ite_eq_right (hx p List.mem_cons_self)]
        exact ih fun q hq => hx q (List.mem_cons_of_mem _ hq)
  have hr := hP.hr
  rw [toACodeL_append]
  refine Acc1.block_to (ds.map Prod.fst) (Acc.append hrd (Acc.cons (accAdd_ok ht ?_ ?_ ?_)
    (Acc.nil (SLe.refl _ _)))) rfl rfl rfl rfl ?_ (DLe.refl _ _)
  · simp [decls, SX, nsM]
  · simp [decls, SX, nsM, hr]
  · simp only [decls, SX, List.cons_append, look_cons]
    rw [ite_eq_right (by decide), hl _ fun p hp => (hds p hp).2.1, ho.look (by decide)]
    simp [KM, look_cons]
  · intro p hp
    obtain ⟨h1, h2⟩ := SX_keys ho _ p hp
    refine ⟨h1, ?_⟩
    simp only [decls, SX, List.cons_append, look_cons]
    rcases List.mem_append.mp hp with hp | hp
    · have hx := (ho.2 p hp).1
      have hne : ∀ x, x ∉ loopNs → x ≠ p.1 := fun x hx' e => hx' (e ▸ ho.1 _ hx)
      rw [ite_eq_right (hne _ (by decide)), hl _ fun q hq e => (hds q hq).2.2 (e ▸ hx)]
      exact look_append_some (ho.2 p hp).2
    · obtain ⟨-, h4, h5, h6⟩ := KM_keys S0 a m _ p hp
      split
      · rename_i e
        rw [← e] at h6
        simpa [KM, look_cons] using h6
      · rename_i e
        rw [hl _ fun q hq e' => ?_, ho.look h4, KM_pc a m (k + w) k (Ne.symm e)]
        · exact h6
        · rcases List.mem_cons.mp (hds q hq).1 with h7 | h7
          · exact h4 (e' ▸ h7 ▸ by decide)
          · exact h5 (e' ▸ h7)

/-- **The three-field read** (`term3PC`: template 946–949, 964–967, 1008–1011): from the term's
    bytes at `q_pc`, `qconst` is its constant's index, `ptr` its pointer. -/
theorem read3_ok {S0 : SState} (hP : QPre cfg prog S0) (h : Fit cfg prog)
    (ht : 32 ≤ cfg.tail.size) {a : QAbs} {m : MA7} {xs : List String}
    {ks : List (String × U256)} (ho : Own xs ks) {k : Nat} {t : Nat × Nat}
    (hR : Rec3 cfg prog k t) (ptr : String) (hptr : ptr = "q_ptr" ∨ ptr = "q_rhs") :
    Acc (qC cfg prog F) none (SX cfg prog S0 a m xs ks k)
      (toACodeL (term3PC cfg (qRom cfg prog) k ptr))
      (decls [(ptr, BitVec.ofNat 256 t.2), ("qconst", BitVec.ofNat 256 t.1),
        ("q_word", BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k))] "q_pc"
        (BitVec.ofNat 256 (cfg.progAddr + (k + 3))) (SX cfg prog S0 a m xs ks k)) := by
  -- Strategy: four one-line rules; the fields by `fld8`, `fld16`.
  obtain ⟨c, p⟩ := t
  have hok := hR.ok
  simp only [QCfg.t3, QCfg.c8, QCfg.dptr, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨-, hc8⟩, ⟨⟨hp16, -⟩, -⟩, -⟩ := hok
  have h1 := fld8 (k := k) (t := 0) (by decide) hc8
    ((hR.bytes 0 (by decide)).trans (by simp [term3, byteFrom]))
  have h2 := fld16 (k := k) 1 (by decide) hp16
    ((hR.bytes 1 (by decide)).trans (by simp [term3, u16, byteFrom]))
    ((hR.bytes 2 (by decide)).trans (by simp [term3, u16, byteFrom]))
  obtain ⟨fl, f1, f2, f3, f4⟩ := fresh_nsM hP
  have hxs : ∀ x, x ∉ loopNs → x ∉ xs := fun x hx hm => hx (ho.1 x hm)
  have hpc : look (ks ++ KM cfg prog a m k) "q_pc" = some (BitVec.ofNat 256 (cfg.progAddr + k)) :=
    (ho.look (by decide)).trans (by simp [KM, look_cons])
  have hw := word_ok h ht S0 a.pushD k hR.lt
  have hpm : "q_pc" ∈ nsM S0 := by simp [nsM, regs]
  rw [term3PC_toACode]
  refine Acc.cons (Acc1.letE_known (v := BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k))
    ?_ rfl ?_ (varFree_q (by decide))) ?_
  · simp [AExpr.ok, AExpr.stat, SX, hpc, hpm]; exact hw
  · simp [SX, f1, hxs "q_word" (by decide)]
  refine Acc.cons (Acc1.letE_known (v := BitVec.ofNat 256 c) (by simp [AExpr.ok])
    (by simpa [AExpr.stat, look_cons] using h1) ?_ (varFree_q (by decide))) ?_
  · simp [SX, f2, hxs "qconst" (by decide)]
  refine Acc.cons (Acc1.letE_known (v := BitVec.ofNat 256 p) (by simp [AExpr.ok])
    (by simpa [AExpr.stat, look_cons] using h2) ?_ (varFree_q ?_)) ?_
  · rcases hptr with rfl | rfl
    · simp [SX, f3, hxs "q_ptr" (by decide)]
    · simp [SX, f4, hxs "q_rhs" (by decide)]
  · rcases hptr with rfl | rfl <;> decide
  refine Acc.cons (Acc1.assign_known (v := BitVec.ofNat 256 (cfg.progAddr + (k + 3)))
    (by simp [AExpr.ok, SX, hpm]) ?_ (by simp [SX, hpm]) (varFree_q (by decide)))
    (Acc.nil (SLe.refl _ _))
  rcases hptr with rfl | rfl <;>
    simp [AExpr.stat, SX, look_cons, hpc, ev_add, bv_add, Nat.add_assoc]

end

end Midfall.Proofs.Coverage.Qvm
