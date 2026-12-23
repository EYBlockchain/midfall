import Midfall.Proofs.Coverage.Blocks.Quotient.Mid

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Record: the arms' records

## Purpose
What the arms that read records share: `modarith7` (template 888–1045), `lin7` (771–801), the
fused products (632–683). A record is read as one word; its fields are extracted by `let`s, the
program counter moves past it, and one term is added to an accumulator (`q_acc` or `q_top`). This
file proves this once, for any list of fields, any term and any surrounding code (`Mid`); then for
the two terms the arms have.

## Main definitions
* `FldAt`: a field's value is in the payload at a record's place; `fldVals`: the values declared.
* `Rec3`: the three bytes of a (constant, pointer) term are at a program byte.
* `same_yul`: the tactic that closes erasure equalities between two records.

## Main statements
* `constRead_ok`, `load_ok`: the two reads a term is made of; `mul_ok`: a product modulo `r`.
* `read_ok`: the read of a record.
* `record_ok`, `recordB_ok`: a record: its read, then its term added to the accumulator; as a block.
* `linear_ok`, `product_ok`: the records `acc += c · data[p]` and `acc += data[p] · data[q] · c`.

## Proof strategy
The check is never unfolded on a whole body: each statement is one application of `Acc1.letE_low`
or `Acc1.assign_low`, so the lemmas hold for any `Mid`. The fields are treated by induction on
their list.

## Assumptions
The start facts `QPre`; the names a record declares are fresh (given at each use).

## References
`Mid.lean`, `Reads.lean` (`fld8`, `fld16`), SPEC §18.10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {acc : String} {ns : List String}
  {K : Nat → List (String × U256)}

/-! ### The parts of a record -/

/-- **`acc := addmod(acc, t, r)`** for any term `t` the check accepts, where the accumulator's
    value is not known. -/
theorem accTo_ok (h : Fit L cfg prog) {T : SState} {x : String} {t : PExpr}
    (ht : t.toAExpr.ok L T = true) (ha : x ∈ T.ns) (hv : x ≠ "vk")
    (hr : "r" ∈ T.ns) (hl : look T.K x = none) :
    Acc1 (qC L F) none T (accToPC x t).toACode
      { ns := T.ns, K := T.K, D := T.D, clean := false, flags := [] } := by
  rw [accToPC_toACode]
  exact Acc1.assign_low (by simp [AExpr.ok, ha, hr]; exact ht) ha (h.varFree hv)
    (KLe.kset_fresh _ hl)

/-- **A constant read is accepted** where `qconst` is a constant's index. -/
theorem constRead_ok (h : Fit L cfg prog) {S0 T : SState} {d c : Nat}
    (hD : T.D = Dh L cfg prog S0 d)
    (hc : cfg.c8 c = true) (h1 : "qconst" ∈ T.ns) (h2 : "q_const_mptr" ∈ T.ns)
    (h3 : look T.K "qconst" = some (BitVec.ofNat 256 c))
    (h4 : look T.K "q_const_mptr" = some (BitVec.ofNat 256 cfg.constAddr)) :
    (constReadPX cfg c).toAExpr.ok L T = true := by
  simp only [QCfg.c8, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [constReadPX_toAExpr, AExpr.ok, AExpr.stat, h1, h2, h3, h4, decide_true, Bool.true_and,
    Op2.eval, toNat_ofNat_small (show 5 < 2 ^ 32 by decide), bv_shl, bv_add, hD]
  exact Bool.or_eq_true _ _ |>.mpr (Or.inl (const_ok h S0 d c hc.1))

/-- **A data read is accepted** where the variable `x` holds a data pointer. -/
theorem load_ok (h : Fit L cfg prog) {S0 T : SState} (hP : QPre L cfg S0) {d p : Nat}
    {x : String} (hD : T.D = Dh L cfg prog S0 d) (hp : cfg.dptr (qlen prog) p = true)
    (h1 : x ∈ T.ns) (h2 : look T.K x = some (BitVec.ofNat 256 p)) :
    (AExpr.load (av x) .data (dIdx cfg (qlen prog) p)).ok L T = true := by
  obtain ⟨-, hpa, hp3, hdd⟩ := dptr_facts h hP hp
  simp [AExpr.ok, AExpr.stat, h1, h2, hD, dIdx, Layout.addr, h.dat, slotOk, hpa, hp3, hdd d]

/-- A product modulo `r` of two accepted factors is accepted. -/
theorem mul_ok {L : Layout} {T : SState} {x y : AExpr} (hx : x.ok L T = true) (hy : y.ok L T = true)
    (hr : "r" ∈ T.ns) : (AExpr.op3 .mulmod x y (av "r")).ok L T = true := by
  simp [AExpr.ok, hx, hy, hr]

variable (cfg prog) in
/-- **The field `f` of the record at program byte `k` is `v`**, in the payload's bytes. -/
def FldAt (k v : Nat) : Fld → Prop
  | .b j => j < 32 ∧ v < 256 ∧ pbyte cfg prog (k + j) = UInt8.ofNat v
  | .w j => j + 2 ≤ 32 ∧ v < 65536 ∧ pbyte cfg prog (k + j) = UInt8.ofNat (v / 256) ∧
      pbyte cfg prog (k + (j + 1)) = UInt8.ofNat v

/-- **A field's expression has the field's value**, where `q_word` is the word at the record. -/
theorem FldAt.stat {f : Fld} {k v : Nat} (h : FldAt cfg prog k v f) {K : List (String × U256)}
    (hK : look K "q_word" = some (BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k))) :
    f.px.toAExpr.stat K = some (BitVec.ofNat 256 v) := by
  -- Strategy: `fld8`, `fld16`; the leading field has no mask, which changes nothing: what is
  -- shifted by 240 is below `2^16`.
  match f, h with
  | .b j, ⟨h1, h2, h3⟩ => simpa [Fld.px, PExpr.toAExpr, AExpr.stat, hK] using fld8 h1 h2 h3
  | .w 0, ⟨h1, h2, h3, h4⟩ =>
      have e := fld16 (cfg := cfg) (prog := prog) (k := k) 0 h1 h2 h3 h4
      simp only [Fld.px, PExpr.toAExpr, AExpr.stat, hK, Option.some.injEq]
      rw [← e]
      generalize BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k) = W
      apply BitVec.eq_of_toNat_eq
      have := W.isLt
      simp only [Op2.eval, BitVec.toNat_and, BitVec.toNat_ushiftRight,
        toNat_ofNat_small (show 240 < 2 ^ 32 by decide), Nat.reduceSub, Nat.reduceMul,
        Nat.reduceAdd, show (BitVec.ofNat 256 0xffff).toNat = 2 ^ 16 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
      omega
  | .w (j + 1), ⟨h1, h2, h3, h4⟩ =>
      simpa [Fld.px, PExpr.toAExpr, AExpr.stat, hK] using fld16 (j + 1) h1 h2 h3 h4

/-- A field's expression is accepted where the word is in scope. -/
theorem fld_ok (f : Fld) {L : Layout} {T : SState} (h : "q_word" ∈ T.ns) :
    f.px.toAExpr.ok L T = true := by
  match f with
  | .b j | .w 0 | .w (j + 1) => simp [Fld.px, PExpr.toAExpr, AExpr.ok, h]

/-- **The values the fields `fs` declare** (name, field, value) over `ds`, innermost first. -/
def fldVals (ds : List (String × U256)) (fs : List (String × Fld × Nat)) : List (String × U256) :=
  fs.foldl (fun ds f => (f.1, BitVec.ofNat 256 f.2.2) :: ds) ds

/-- A name that is no field's is read below the fields. -/
theorem look_fldVals {x : String} (K : List (String × U256)) :
    ∀ (fs : List (String × Fld × Nat)) (ds : List (String × U256)), x ∉ fs.map (·.1) →
      look (fldVals ds fs ++ K) x = look (ds ++ K) x
  | [], _, _ => rfl
  | f :: fs, ds, hx => by
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      refine (look_fldVals K fs _ hx.2).trans ?_
      rw [List.cons_append, look_cons, ite_eq_right (Ne.symm hx.1)]

/-- A field's variable holds the field's value, and is declared. -/
theorem look_fld (K : List (String × U256)) : ∀ (fs : List (String × Fld × Nat))
    (ds : List (String × U256)), (fs.map (·.1)).Nodup → ∀ f ∈ fs,
      look (fldVals ds fs ++ K) f.1 = some (BitVec.ofNat 256 f.2.2)
  | g :: fs, ds, hn, f, hf => by
      simp only [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp hf with rfl | hf
      · exact (look_fldVals K fs _ hn.1).trans (by simp [look_cons])
      · exact look_fld K fs _ hn.2 f hf

/-- **The read of a record is accepted** at program byte `k`: from the fields' values in the
    payload, each field's variable is known to hold its value, and `q_pc` moves past the record. -/
theorem read_ok (M : Mid cfg prog acc ns K) (h : Fit L cfg prog) (ht : 32 ≤ cfg.tail.size)
    {S0 : SState} {d k w : Nat} (hk : k < qlen prog) (fs : List (String × Fld × Nat)) {adv : PExpr}
    (hadv : adv.toAExpr = al w) (hf : ∀ f ∈ fs, FldAt cfg prog k f.2.2 f.2.1)
    (hn : ("q_word" :: fs.map (·.1)).Nodup)
    (hfr : ∀ x ∈ "q_word" :: fs.map (·.1), x ∉ ns ∧ x ≠ "vk") :
    Acc (qC L F) none (SB L cfg prog S0 ns K d k)
      (toACodeL (recReadPC cfg (qRom cfg prog) k (fs.map fun f => (f.1, f.2.1)) adv))
      (decls (fldVals [("q_word", BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k))] fs) "q_pc"
        (BitVec.ofNat 256 (cfg.progAddr + (k + w))) (SB L cfg prog S0 ns K d k)) := by
  -- Strategy: the word's read; then, by induction on the fields with the values `ds` declared so
  -- far, one `let` per field; then the assignment of `q_pc`.
  have hpc := M.pcv k
  have hpm := (M.mem hpc).1
  have hw := word_ok h ht S0 d k hk
  let St : List (String × U256) → SState := fun ds =>
    { ns := ds.map Prod.fst ++ ns, K := ds ++ K k, D := Dh L cfg prog S0 d, clean := false,
      flags := [] }
  have hflds : ∀ (fs : List (String × Fld × Nat)) (ds : List (String × U256)),
      (∀ f ∈ fs, FldAt cfg prog k f.2.2 f.2.1) →
      look ds "q_word" = some (BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k)) →
      "q_word" ∉ fs.map (·.1) → (fs.map (·.1)).Nodup →
      (∀ x ∈ fs.map (·.1), x ∉ ns ∧ x ≠ "vk" ∧ x ∉ ds.map Prod.fst) →
      Acc (qC L F) none (St ds)
        (toACodeL ((fs.map fun f => (f.1, f.2.1)).map fun f => .letE f.1 f.2.px))
        (St (fldVals ds fs)) := by
    intro fs
    induction fs with
    | nil => intro ds _ _ _ _ _; exact Acc.nil (SLe.refl _ _)
    | cons f fs ih =>
        intro ds hf hq hqn hn hfr
        simp only [List.map_cons, List.mem_cons, not_or, List.nodup_cons] at hqn hn hfr
        obtain ⟨h1, h2, h3⟩ := hfr _ (Or.inl rfl)
        have hqw : "q_word" ∈ ds.map Prod.fst := List.mem_map_of_mem (look_mem hq)
        refine Acc.cons (T1 := St ((f.1, BitVec.ofNat 256 f.2.2) :: ds)) ?_
          (ih _ (fun g hg => hf g (List.mem_cons_of_mem _ hg)) ?_ hqn.2 hn.2 fun x hx => ?_)
        · exact Acc1.letE_known (fld_ok _ (List.mem_append_left _ hqw))
            ((hf f List.mem_cons_self).stat (Lowering.look_append_some hq))
            (by simp only [St, List.mem_append, not_or]; exact ⟨h3, h1⟩) (h.varFree h2)
        · rw [look_cons, ite_eq_right (Ne.symm hqn.1)]; exact hq
        · obtain ⟨h4, h5, h6⟩ := hfr x (Or.inr hx)
          exact ⟨h4, h5, by
            simp only [List.map_cons, List.mem_cons, not_or]
            exact ⟨fun e => hn.1 (e ▸ hx), h6⟩⟩
  simp only [List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hn hfr
  have hall := hflds fs [("q_word", BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k))] hf
    (by simp [look_cons]) hn.1 hn.2 fun x hx => ⟨(hfr.2 x hx).1, (hfr.2 x hx).2, by
      simp only [List.map_cons, List.map_nil, List.mem_singleton]; exact fun e => hn.1 (e ▸ hx)⟩
  -- No field is called `q_pc`: its value is still the surrounding code's.
  have hq := (look_fldVals (K k) fs [("q_word", BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k))]
    (fun hx => (hfr.2 _ hx).1 hpm)).trans (by simpa [look_cons] using hpc)
  rw [recReadPC, List.cons_append, toACodeL, toACodeL_append]
  refine Acc.cons (T1 := St _) (Acc1.letE_known ?_ rfl hfr.1.1 (h.varFree hfr.1.2))
    (Acc.append hall (Acc.cons (Acc1.assign_known ?_ ?_ ?_ (h.varFree (by decide)))
      (Acc.nil (SLe.refl _ _))))
  · simp [PExpr.toAExpr, AExpr.ok, AExpr.stat, SB, hpc, hpm]; exact Or.inl hw
  · simp [PExpr.toAExpr, hadv, AExpr.ok, St, hpm]
  · simp only [PExpr.toAExpr, hadv, AExpr.stat, St]
    simp [hq, ev_add, bv_add, Nat.add_assoc]
  · simp [St, hpm]

/-- **A record is accepted** at program byte `k`: its read, then `acc := addmod(acc, t, r)`, for any
    term `t` the check accepts wherever the constant table's address and the fields' variables are
    known and the names around the record are in scope (`htm`). The fields' names are fresh. -/
theorem record_ok (M : Mid cfg prog acc ns K) (h : Fit L cfg prog) (ht : 32 ≤ cfg.tail.size)
    {S0 : SState} {d k w : Nat} (hk : k < qlen prog) (fs : List (String × Fld × Nat)) {adv : PExpr}
    (hadv : adv.toAExpr = al w) (hf : ∀ f ∈ fs, FldAt cfg prog k f.2.2 f.2.1)
    (hn : ("q_word" :: fs.map (·.1)).Nodup)
    (hfr : ∀ x ∈ "q_word" :: fs.map (·.1), x ∉ ns ∧ x ≠ "vk") {t : PExpr}
    (htm : ∀ T : SState, T.D = Dh L cfg prog S0 d → (∀ x ∈ ns, x ∈ T.ns) →
      look T.K "q_const_mptr" = some (BitVec.ofNat 256 cfg.constAddr) →
      (∀ f ∈ fs, f.1 ∈ T.ns ∧ look T.K f.1 = some (BitVec.ofNat 256 f.2.2)) →
      t.toAExpr.ok L T = true) :
    Acc (qC L F) none (SB L cfg prog S0 ns K d k)
      (toACodeL (recReadPC cfg (qRom cfg prog) k (fs.map fun f => (f.1, f.2.1)) adv ++
        [accToPC acc t]))
      (decls (fldVals [("q_word", BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k))] fs) "q_pc"
        (BitVec.ofNat 256 (cfg.progAddr + (k + w))) (SB L cfg prog S0 ns K d k)) := by
  -- Strategy: `read_ok`, then `accTo_ok`; what the state after the read knows is read off with
  -- `look_fldVals` (a surrounding name) and `look_fld` (a field).
  have hd := (List.nodup_cons.mp hn).2
  have hpm := (M.mem (M.pcv k)).1
  have hpcf : ∀ {x}, x ∈ "q_word" :: fs.map (·.1) → "q_pc" ≠ x := fun hx e =>
    (hfr _ hx).1 (e ▸ hpm)
  have hns : ∀ x ∈ ns, x ∉ "q_word" :: fs.map (·.1) := fun x hx h => (hfr x h).1 hx
  have hl : ∀ x ∈ ns, "q_pc" ≠ x →
      look (decls (fldVals [("q_word", BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k))] fs) "q_pc"
        (BitVec.ofNat 256 (cfg.progAddr + (k + w))) (SB L cfg prog S0 ns K d k)).K x =
      look (K k) x := fun x hx hxp => by
    have := hns x hx
    simp only [List.mem_cons, not_or] at this
    simp only [decls, SB, List.cons_append, look_cons, ite_eq_right hxp]
    rw [look_fldVals _ _ _ this.2, List.cons_append, look_cons, ite_eq_right (Ne.symm this.1)]
    rfl
  have hcst := M.mem (M.cst k)
  rw [toACodeL_append]
  refine Acc.append (read_ok M h ht hk fs hadv hf hn hfr) (Acc.cons (accTo_ok h (htm _ rfl
    (fun x hx => List.mem_append_right _ hx) ((hl _ hcst.1 (by decide)).trans (M.cst k))
    fun f hfs => ⟨List.mem_append_left _ ?_, ?_⟩) (List.mem_append_right _ M.scope.2.1)
    M.scope.2.2 (List.mem_append_right _ M.scope.1) ?_) (Acc.nil (SLe.refl _ _)))
  · exact List.mem_map_of_mem (f := Prod.fst) (look_mem (by
      have := look_fld [] fs [("q_word", BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k))] hd f hfs
      rwa [List.append_nil] at this))
  · simp only [decls, List.cons_append, look_cons]
    rw [ite_eq_right (hpcf (List.mem_cons_of_mem _ (List.mem_map_of_mem hfs)))]
    exact look_fld _ fs _ hd f hfs
  · exact (hl _ M.scope.2.1 (M.mem (M.pcv k)).2).trans (M.acc_none k)

/-- **A record as a loop's body** (`record_ok`, its block closed): the surrounding code's bound,
    `q_pc` moved by the record's width. -/
theorem recordB_ok (M : Mid cfg prog acc ns K) (h : Fit L cfg prog) (ht : 32 ≤ cfg.tail.size)
    {S0 : SState} {d k w : Nat} (hk : k < qlen prog) (fs : List (String × Fld × Nat)) {adv : PExpr}
    (hadv : adv.toAExpr = al w) (hf : ∀ f ∈ fs, FldAt cfg prog k f.2.2 f.2.1)
    (hn : ("q_word" :: fs.map (·.1)).Nodup)
    (hfr : ∀ x ∈ "q_word" :: fs.map (·.1), x ∉ ns ∧ x ≠ "vk") {t : PExpr}
    (htm : ∀ T : SState, T.D = Dh L cfg prog S0 d → (∀ x ∈ ns, x ∈ T.ns) →
      look T.K "q_const_mptr" = some (BitVec.ofNat 256 cfg.constAddr) →
      (∀ f ∈ fs, f.1 ∈ T.ns ∧ look T.K f.1 = some (BitVec.ofNat 256 f.2.2)) →
      t.toAExpr.ok L T = true) :
    Acc1 (qC L F) none (SB L cfg prog S0 ns K d k)
      (.block (toACodeL (recReadPC cfg (qRom cfg prog) k (fs.map fun f => (f.1, f.2.1)) adv ++
        [accToPC acc t])))
      (SB L cfg prog S0 ns K d (k + w)) := by
  -- Strategy: `block_to` drops the fields; a value known before is not shadowed by a field, and
  -- only `q_pc` moved.
  refine Acc1.block_to _ (record_ok M h ht hk fs hadv hf hn hfr htm) rfl rfl rfl rfl
    (fun p hp => ?_) (DLe.refl _ _)
  obtain ⟨h1, -, h3⟩ := M.keys _ p hp
  refine ⟨h1, ?_⟩
  have hx : p.1 ∉ "q_word" :: fs.map (·.1) := fun hx => (hfr _ hx).1 h1
  simp only [List.mem_cons, not_or] at hx
  simp only [decls, SB, List.cons_append, look_cons]
  split
  · rename_i e
    rw [← h3, ← e, M.pcv]
  · rename_i e
    rw [look_fldVals _ _ _ hx.2, List.cons_append, look_cons, ite_eq_right (Ne.symm hx.1),
      List.nil_append, M.only (k + w) k _ (Ne.symm e)]
    exact h3

/-! ### The two terms -/

/-- **A (constant, pointer) term is at program byte `k`**: its three bytes, inside the program,
    and its operands in range. -/
structure Rec3 (cfg : QCfg) (prog : List QInstr) (k : Nat) (t : Nat × Nat) : Prop where
  /-- Inside the program. -/
  lt : k < qlen prog
  /-- The operands are in range. -/
  ok : cfg.t3 (qlen prog) t = true
  /-- The bytes. -/
  bytes : ∀ s, s < 3 → pbyte cfg prog (k + s) = byteFrom (term3 t.1 t.2) s

/-- The constant and the pointer of a term are in range. -/
theorem Rec3.args {k : Nat} {t : Nat × Nat} (h : Rec3 cfg prog k t) :
    cfg.c8 t.1 = true ∧ cfg.dptr (qlen prog) t.2 = true := by
  simpa [QCfg.t3] using h.ok

/-- The two fields of a term. -/
theorem Rec3.flds {k : Nat} {t : Nat × Nat} (h : Rec3 cfg prog k t) :
    FldAt cfg prog k t.1 (.b 0) ∧ FldAt cfg prog k t.2 (.w 1) := by
  obtain ⟨h1, h2⟩ := h.args
  simp only [QCfg.c8, QCfg.dptr, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  exact ⟨⟨by decide, h1.2, (h.bytes 0 (by decide)).trans (by simp [term3, byteFrom])⟩,
    by decide, h2.1.1.1, (h.bytes 1 (by decide)).trans (by simp [term3, u16, byteFrom]),
    (h.bytes 2 (by decide)).trans (by simp [term3, u16, byteFrom])⟩

/-- A constant's index is one byte. -/
theorem c8_lt {c : Nat} (h : cfg.c8 c = true) : c < 256 := by
  simp only [QCfg.c8, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- The bodies of a group's loop erase to the same Yul (annotations do not reach the text). -/
macro "same_yul" : tactic => `(tactic| exact fun _ => erase_same (by
  simp [emitL, ACode.emit, AExpr.toYul, toACodeL, toACodeL_append, term3PC_toACode,
    rowHeadPC_toACode, prodReadPC_toACode, accAddPC_toACode, linTermPX_toAExpr,
    prodTermPX_toAExpr, constReadPX_toAExpr, cloopPC_toACode, PCode.toACode, PExpr.toAExpr]))

variable {S0 : SState} {d : Nat}

/-- **One linear term**: from its three bytes at `q_pc`, `q_acc += const · data` and `q_pc += 3`
    (template 946–954, 1008–1016, and 789–797 in `lin7`). -/
theorem linear_ok (M : Mid cfg prog "q_acc" ns K) (h : Fit L cfg prog) (ht : 32 ≤ cfg.tail.size)
    (hP : QPre L cfg S0) {k : Nat} {t : Nat × Nat} (hR : Rec3 cfg prog k t)
    (hfr : "q_word" ∉ ns ∧ "qconst" ∉ ns ∧ "q_ptr" ∉ ns) :
    Acc1 (qC L F) none (SB L cfg prog S0 ns K d k)
      (.block (toACodeL (term3PC cfg (qRom cfg prog) k "q_ptr" ++
        [accAddPC (linTermPX cfg (qlen prog) t)])))
      (SB L cfg prog S0 ns K d (k + 3)) :=
  recordB_ok M h ht hR.lt [("qconst", .b 0, t.1), ("q_ptr", .w 1, t.2)] rfl
    (by simpa using hR.flds) (by simp) (by simp [hfr]) fun T hD hs hc hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
      exact mul_ok (constRead_ok h hD hR.args.1 hf.1.1 (hs _ (M.mem (M.cst 0)).1) hf.1.2 hc)
        (load_ok h hP hD hR.args.2 hf.2.1 hf.2.2) (hs _ M.scope.1)

/-- **One product term** with the constant's index at byte `jc` and the pointers at bytes `jl`,
    `jr` of its record, in the order `fs` they are read: `acc += data · data · const` and
    `q_pc += 5` (template 1021–1034; 668–682 with the accumulator `q_top`). -/
theorem product_ok (M : Mid cfg prog acc ns K) (h : Fit L cfg prog)
    (ht : 32 ≤ cfg.tail.size) (hP : QPre L cfg S0) {k : Nat} {t : Nat × Nat × Nat}
    (hk : k < qlen prog) (hc : cfg.c8 t.1 = true) (hl : cfg.dptr (qlen prog) t.2.1 = true)
    (hr : cfg.dptr (qlen prog) t.2.2 = true) (fs : List (String × Fld × Nat))
    (hf : ∀ f ∈ fs, FldAt cfg prog k f.2.2 f.2.1) (hn : ("q_word" :: fs.map (·.1)).Nodup)
    (hfr : ∀ x ∈ "q_word" :: fs.map (·.1), x ∉ ns ∧ x ≠ "vk") {jc jl jr : Fld}
    (h1 : ("qconst", jc, t.1) ∈ fs) (h2 : ("q_lhs", jl, t.2.1) ∈ fs)
    (h3 : ("q_rhs", jr, t.2.2) ∈ fs) :
    Acc1 (qC L F) none (SB L cfg prog S0 ns K d k)
      (.block (toACodeL (recReadPC cfg (qRom cfg prog) k (fs.map fun f => (f.1, f.2.1)) (pd 5) ++
        [accToPC acc (prodTermPX cfg (.load (pv "q_lhs") .data (dIdx cfg (qlen prog) t.2.1))
          (.load (pv "q_rhs") .data (dIdx cfg (qlen prog) t.2.2)) t.1)])))
      (SB L cfg prog S0 ns K d (k + 5)) :=
  recordB_ok M h ht hk fs rfl hf hn hfr fun T hD hs hcm hf => by
    have hrs := hs _ M.scope.1
    exact mul_ok (mul_ok (load_ok h hP hD hl (hf _ h2).1 (hf _ h2).2)
      (load_ok h hP hD hr (hf _ h3).1 (hf _ h3).2) hrs)
      (constRead_ok h hD hc (hf _ h1).1 (hs _ (M.mem (M.cst 0)).1) (hf _ h1).2 hcm) hrs

end

end Midfall.Proofs.Coverage.Qvm
