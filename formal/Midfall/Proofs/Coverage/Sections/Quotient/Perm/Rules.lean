import Midfall.Proofs.Coverage.Sections.Quotient.Wf

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Perm.Rules: known addresses and counted loops

## Purpose
The permutation body computes the addresses of its tables' words at run time, from variables whose
values the check knows. This file has the rules for such expressions, for loads and stores of
scratch words at such addresses, and for a loop that counts up from a known number. Layer: coverage
(SPEC §3).

## Main definitions
None.

## Main statements
* `Holds K e n`, the notation of the file: the check knows that `e` has the value `n`.
* `stat_add'`, `stat_mul`, `stat_sub`, `stat_shl5`: the value of an operation on known values.
* `stack_at`, `stack_reput`: a scratch word at a known address can be read and written again;
  `data_at`: a data word can be read.
* `block_up`: a block that writes scratch words.
* `cut_ok`: `if gt(x, y) { x := y }`.
* `upLoop_ok`: **a loop that counts from `a` to `a + n`.**

## Proof strategy
The values are words `BitVec.ofNat 256 n`; the ring operations commute with `BitVec.ofNat`, so no
bound is needed except for the loop's comparison and for a difference. The loop rule is `Acc1.forN`,
as in `Acc1.cloop`.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Ir/Blocks/Quotient/Permutation.lean`; Rust `quotient.rs` 1057-1140, 1358-1534.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm.Perm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-! ### Known values -/

/-- **The check knows that the expression `e` has the value `n`.** -/
abbrev Holds (K : List (String × U256)) (e : AExpr) (n : Nat) : Prop :=
  e.stat K = some (BitVec.ofNat 256 n)

section
variable {K : List (String × U256)} {a b : AExpr} {x y : Nat}

/-- A sum of known values. -/
theorem stat_add' (ha : Holds K a x) (hb : Holds K b y) : Holds K (.op2 .add a b) (x + y) := by
  simp only [Holds, AExpr.stat] at ha hb ⊢
  rw [ha, hb]; simp only [Op2.eval, BitVec.ofNat_add]

/-- A product of known values. -/
theorem stat_mul (ha : Holds K a x) (hb : Holds K b y) : Holds K (.op2 .mul a b) (x * y) := by
  simp only [Holds, AExpr.stat] at ha hb ⊢
  rw [ha, hb]; simp only [Op2.eval, BitVec.ofNat_mul]

/-- A difference of known values that is not negative. -/
theorem stat_sub (ha : Holds K a x) (hb : Holds K b y) (hxy : y ≤ x) :
    Holds K (.op2 .sub a b) (x - y) := by
  simp only [Holds, AExpr.stat] at ha hb ⊢
  rw [ha, hb]; simp only [Op2.eval, Option.some.injEq]
  have : BitVec.ofNat 256 x = BitVec.ofNat 256 (x - y) + BitVec.ofNat 256 y := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hxy]
  rw [this, BitVec.add_sub_cancel]

/-- A shift by 5 of a known value: the offset of a word. -/
theorem stat_shl5 (hb : Holds K b y) : Holds K (.op2 .shl (.lit 5) b) (32 * y) := by
  simp only [Holds, AExpr.stat] at hb ⊢
  rw [hb]; simp only [Op2.eval, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  norm_num
  rw [Nat.mul_comm 32 y]

/-- A number. -/
theorem stat_lit (n : Nat) : Holds K (.lit n) n := rfl

/-- The comparison `gt` of known values below `2^256`. -/
theorem stat_gt (ha : Holds K a x) (hb : Holds K b y) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (AExpr.op2 .gt a b).stat K = some (b2w (decide (y < x))) := by
  have := stat_lt hb ha hy hx
  simp only [Holds, AExpr.stat] at ha hb this ⊢
  rw [ha, hb] at this ⊢; exact this

end

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {S0 : SState}
  {ns : List String} {K : List (String × U256)} {d : Nat} {m : MainMap}

/-- The interpreter's stack is below `2^32`: so is every number of its words. -/
theorem stack_small (h : Fit L cfg prog) {n : Nat} (hn : n ≤ cfg.nstack) : 32 * n < 2 ^ 32 := by
  have := h.small
  simp only [QCfg.endAddr] at this
  omega

/-! ### Scratch words at known addresses -/

/-- **A scratch word that was written can be read** at an address whose value is known. -/
theorem stack_at (h : Fit L cfg prog) (hm : MapFits cfg prog m) {i : Nat} {a : AExpr}
    (ha : a.ok L (GS L cfg prog S0 ns K d) = true) (hs : Holds K a (m.stack + 32 * i))
    (hi : i < d) (hd : d ≤ cfg.nstack) :
    (AExpr.load a "stack" i).ok L (GS L cfg prog S0 ns K d) = true := by
  have hD : (GS L cfg prog S0 ns K d).D.has L "stack" i = true := hasQ_stack S0 d i hi
  have hw : i < (L.region "stack").words := by rw [h.stack]; exact Nat.lt_of_lt_of_le hi hd
  have hb : m.stack + 32 * i = L.addr "stack" i := by rw [Layout.addr, h.stack, hm.stack]
  rw [Holds, hb] at hs
  simp only [AExpr.ok, ha, hs, slotOk, hD, hw, decide_true, Bool.and_self]

/-- Writing again a scratch word that is meaningful keeps the slots. -/
theorem dle_restack (h : Fit L cfg prog) (S0 : SState) {i d : Nat} (hi : i < d) :
    DLe L (Dh L cfg prog S0 d) ((Dh L cfg prog S0 d).write L "stack" i 1) := by
  -- Strategy: as `dle_rewrite`: linear arithmetic on the addresses of the slot `(r, j)`.
  intro r j hj
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have v1 := h.vk; have v2 := h.sel; have v3 := h.numer; have v4 := h.stack
  rw [DSet.has_write_iff]
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff, v1, v2, v3, v4] at hj ⊢
  by_cases hs : r = "stack"
  · subst hs; simp [v4] at hj ⊢; grind
  by_cases hn : r = "numer"
  · subst hn; simp [v3] at hj ⊢; grind
  by_cases hl : r = "sel"
  · subst hl; simp [v2] at hj ⊢; grind
  · simp [hs, hn, hl] at hj ⊢; grind

/-- **A store into a scratch word that was written** keeps the state. -/
theorem stack_reput (h : Fit L cfg prog) (hm : MapFits cfg prog m) {i : Nat} {a e : AExpr}
    (ha : a.ok L (GS L cfg prog S0 ns K d) = true) (hs : Holds K a (m.stack + 32 * i))
    (he : e.ok L (GS L cfg prog S0 ns K d) = true) (hi : i < d) (hd : d ≤ cfg.nstack) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K d) (.store a "stack" i e)
      (GS L cfg prog S0 ns K d) :=
  Acc1.store_to ha (by rw [hs, Layout.addr, h.stack, hm.stack]) he
    (by rw [h.stack]; exact Nat.lt_of_lt_of_le hi hd) h.isRom.2.2.2.2 (dle_restack h S0 hi)

/-- **A data word can be read** at an address whose value is known. -/
theorem data_at (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog m) {a : AExpr}
    {p : Nat} (ha : a.ok L (GS L cfg prog S0 ns K d) = true) (hs : Holds K a p)
    (hp : DataAt cfg prog p) :
    (AExpr.load a "data" (dataIx m.dataBase p)).ok L (GS L cfg prog S0 ns K d) = true := by
  have hD : (GS L cfg prog S0 ns K d).D.has L "data" (dataIx m.dataBase p) = true := by
    rw [hm.dat]; exact hasQ_data h hP d _ hp.1
  have hw : dataIx m.dataBase p < (L.region "data").words := by rw [h.dat, hm.dat]; exact hp.1
  have hb : p = L.addr "data" (dataIx m.dataBase p) := by
    rw [Layout.addr, h.dat, hm.dat]; exact hp.2.symm
  rw [Holds, hb, ← hb] at hs
  simp only [AExpr.ok, ha, slotOk, hD, hw, decide_true, Bool.and_true, Bool.true_and,
    decide_eq_true_eq]
  rw [hs, ← hb]

/-! ### Expressions, part by part -/

/-! ### Assignments, blocks and loops -/

/-- A name with a known value. -/
theorem stat_var {x : String} {n : Nat} (h : look K x = some (BitVec.ofNat 256 n)) :
    Holds K (.var x) n := h

/-- **A known value of the list is known to the check.** -/
theorem holds_var (hS : Around ns K) {x : String} {n : Nat} (h : (x, BitVec.ofNat 256 n) ∈ K) :
    Holds K (.var x) n := (hS.keys _ h).2

/-- **`if gt(x, y) { x := y }`** for known values `e` of `x` and `n` of `y`: then `x` is known to be
    the smaller of the two. -/
theorem cut_ok {C : Ctx} {fs : Option (List String)} {D : DSet} {x y : String} {e n : Nat}
    (hS : Around (x :: ns) ((x, BitVec.ofNat 256 e) :: K))
    (hK : (y, BitVec.ofNat 256 n) ∈ K) (hx : C.L.varFree x = true) (he : e < 2 ^ 256)
    (hn : n < 2 ^ 256) :
    Acc1 C fs (lb (x :: ns) ((x, BitVec.ofNat 256 e) :: K) D)
      (.ifNZ (.op2 .gt (.var x) (.var y)) [.assign x (.var y)])
      (lb (x :: ns) ((x, BitVec.ofNat 256 (min e n)) :: K) D) := by
  -- Strategy: the condition is known. If it is 1, the body sets `x` to the value of `y`; if 0, the
  -- state is unchanged and `e` is the minimum.
  have hky := holds_var hS (List.mem_cons_of_mem _ hK)
  have hyn : y ∈ x :: ns := (hS.keys _ (List.mem_cons_of_mem _ hK)).1
  have hst := stat_gt (holds_var hS (List.mem_cons_self ..)) hky he hn
  have hok : (AExpr.op2 .gt (.var x) (.var y)).ok C.L
      (lb (x :: ns) ((x, BitVec.ofNat 256 e) :: K) D) = true :=
    ok_op2 (ok_var List.mem_cons_self) (ok_var hyn)
  refine Acc1.of_check ?_
  by_cases hc : n < e
  · refine ⟨⟨some ⟨x :: ns, scopeK (x :: ns)
      (kset ((x, BitVec.ofNat 256 e) :: K) x ((AExpr.var y).stat
        ((x, BitVec.ofNat 256 e) :: K))), D, false, []⟩, none⟩, ?_, rfl, rfl, fun z v hz => ?_,
      DLe.refl _ _, .of_bot rfl rfl⟩
    · simp only [ACode.check, hok, hst, hc, decide_true]
      rw [show bodyS (lb (x :: ns) ((x, BitVec.ofNat 256 e) :: K) D)
        (.op2 .gt (.var x) (.var y)) = lb (x :: ns) ((x, BitVec.ofNat 256 e) :: K) D from rfl,
        checkL_cons_ok (check_assign_ok (ok_var hyn) List.mem_cons_self hx), checkL_nil_eq]
      simp only [bindE, exitBlock, exitTo_mk, Except.map, setFlag]
      simp [b2w, scopeF, isFlagE]
    · rw [Nat.min_eq_right (Nat.le_of_lt hc)] at hz
      rw [look_scopeK, look_kset, hky]
      rw [look_cons] at hz
      by_cases h : x = z
      · rw [ite_eq_left h] at hz ⊢; rw [ite_eq_left (h ▸ List.mem_cons_self)]; exact hz
      · rw [ite_eq_right h] at hz ⊢
        have := hS.keys _ (List.mem_cons_of_mem _ (look_mem hz))
        rw [ite_eq_left this.1]; exact this.2
  · refine ⟨⟨some (lb (x :: ns) ((x, BitVec.ofNat 256 e) :: K) D), none⟩, ?_, rfl, ?_⟩
    · simp only [ACode.check, hok, hst, hc, decide_false]
      rfl
    · rw [Nat.min_eq_left (Nat.le_of_not_lt hc)]; exact SLe.refl _ _

/-- **`let x := e`** for a fresh name whose value is known to be `n`. -/
theorem known_ok {C : Ctx} {fs : Option (List String)} {D : DSet} {x : String} {e : AExpr} {n : Nat}
    (he : e.ok C.L (lb ns K D) = true) (hs : Holds K e n) (hx : x ∉ ns)
    (hv : C.L.varFree x = true) :
    Acc1 C fs (lb ns K D) (.letE x e) (lb (x :: ns) ((x, BitVec.ofNat 256 n) :: K) D) :=
  Acc1.letE_low he hx hv (by rw [hs]; exact kle_front rfl)

/-- **Leaving a block that wrote scratch words**: the names it declared are dropped; the first
    `d''` words are kept. -/
theorem block_up (h : Fit L cfg prog) (hS : Around ns K) {xs : List String}
    {K' : List (String × U256)} {d' d'' : Nat} {b : List ACode} (hd : d'' ≤ d')
    (hd' : d' ≤ cfg.nstack) (hK : ∀ p ∈ K, look K' p.1 = some p.2)
    (hb : Acc (qC L F) none (GS L cfg prog S0 ns K d) b (GS L cfg prog S0 (xs ++ ns) K' d')) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K d) (.block b) (GS L cfg prog S0 ns K d'') :=
  Acc1.block_to xs hb rfl rfl rfl rfl (fun p hp => ⟨(hS.keys p hp).1, hK p hp⟩)
    (dle_le h S0 d'' d' hd hd')

open YulSemantics.SyntaxEq in
/-- **The rule for a loop that counts from `a` to `a + n`** by 1:
    `for { let i := init } lt(i, bound) { i := add(i, 1) } { … }`.

    Hypotheses: the values of `init` and `bound` are known, `i` is a fresh name; before iteration
    `j`, `i` is known to be `a + j` and `d j` scratch words are meaningful; every iteration erases
    to the same Yul. -/
theorem upLoop_ok (h : Fit L cfg prog) (hS : Around ns K) {i : String} {init bound : PExpr}
    {body : Nat → List PCode} {n a : Nat} (d : Nat → Nat) (hi : i ∉ ns)
    (hio : init.toAExpr.ok L (GS L cfg prog S0 ns K (d 0)) = true) (his : Holds K init.toAExpr a)
    (hbo : ∀ j ≤ n, bound.toAExpr.ok L
      (GS L cfg prog S0 (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d j)) = true)
    (hbs : ∀ j ≤ n, Holds ((i, BitVec.ofNat 256 (a + j)) :: K) bound.toAExpr (a + n))
    (hlt : a + n < 2 ^ 256)
    (herase : ∀ j, stmtsBeq (emitL (toACodeL (body j))) (emitL (toACodeL (body 0))) = true)
    (hbody : ∀ j < n, Acc1 (qC L F) none
      (GS L cfg prog S0 (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d j))
      (.block (toACodeL (body j)))
      (GS L cfg prog S0 (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d (j + 1)))) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K (d 0))
      (PCode.forN n [.letE i init] (.op2 .lt (pv i) bound)
        (fun _ => [.assign i (padd (pv i) (pd 1))]) body .line).toACode
      (GS L cfg prog S0 ns K (d n)) := by
  -- Strategy: `Acc1.forN`; at iteration `j` the condition compares the known numbers `a + j` and
  -- `a + n`; the post block adds 1 to the counter; the exit drops the counter.
  have hv : L.varFree i = true := hS.free h hi
  have hl : ∀ j, look ((i, BitVec.ofNat 256 (a + j)) :: K) i = some (BitVec.ofNat 256 (a + j)) :=
    fun j => by simp [look_cons]
  have hc : ∀ j ≤ n, (AExpr.op2 .lt (.var i) bound.toAExpr).ok L
      (GS L cfg prog S0 (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d j)) = true ∧
      (AExpr.op2 .lt (.var i) bound.toAExpr).stat ((i, BitVec.ofNat 256 (a + j)) :: K) =
        some (b2w (decide (a + j < a + n))) := fun j hj =>
    ⟨by simp only [AExpr.ok, hbo j hj, Bool.and_true]; simp,
      stat_lt (stat_var (hl j)) (hbs j hj) (by omega) hlt⟩
  refine Acc1.weaken (Acc1.forN
    (fun j => GS L cfg prog S0 (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d j))
    (fun j => GS L cfg prog S0 (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d (j + 1)))
    ?_ ?_ ?_ ?_ hbody ?_ (exitTo_cons (xs := [i]) rfl)) ?_
  · intro j
    simp only [herase j, Bool.true_and]
    exact stmtsBeq_refl _
  · exact Acc.cons (known_ok hio his hi hv) (Acc.nil (SLe.refl _ _))
  · intro j hj
    obtain ⟨h1, h2⟩ := hc j (Nat.le_of_lt hj)
    exact ⟨h1, _, h2, by simp [hj, b2w]⟩
  · obtain ⟨h1, h2⟩ := hc n (Nat.le_refl n)
    exact ⟨h1, h2.trans (by simp [b2w])⟩
  · intro j _
    refine Acc1.weaken (Acc1.block (Acc.cons (Acc1.assign_low
      (K' := (i, BitVec.ofNat 256 (a + (j + 1))) :: K) ?_ List.mem_cons_self hv ?_)
      (Acc.nil (SLe.refl _ _))) (exitTo_same rfl)) ?_
    · simp [PExpr.toAExpr, AExpr.ok]
    · have hs := stat_add' (stat_var (hl j)) (stat_lit (K := (i, BitVec.ofNat 256 (a + j)) :: K) 1)
      intro y v hy
      rw [look_kset]
      rw [look_cons] at hy
      by_cases e : i = y
      · rw [ite_eq_left e] at hy ⊢; exact hs.trans hy
      · rw [ite_eq_right e] at hy ⊢; rwa [look_cons, ite_eq_right e]
    · refine ⟨rfl, fun y v hy => ?_, DLe.refl _ _, .of_bot rfl rfl⟩
      rw [look_scopeK, ite_eq_left ?_]
      · exact hy
      · rw [look_cons] at hy
        by_cases e : i = y
        · exact e ▸ List.mem_cons_self
        · rw [ite_eq_right e] at hy
          exact List.mem_cons_of_mem _ (hS.keys _ (look_mem hy)).1
  · refine ⟨rfl, fun y v hy => ?_, DLe.refl _ _, .of_bot rfl rfl⟩
    have hy' := (hS.keys _ (look_mem hy)).1
    rw [look_scopeK, ite_eq_left hy', look_cons, ite_eq_right fun e : i = y => hi (e ▸ hy')]
    exact hy

end

end Midfall.Proofs.Coverage.Qvm.Perm
