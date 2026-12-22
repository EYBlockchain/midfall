import Midfall.Proofs.Coverage.Sections.Quotient.Steps
import Midfall.Proofs.Coverage.Sections.Quotient.LookupScratch
import Midfall.Proofs.Coverage.Sections.Quotient.Perm.Rules
import Midfall.Ir.Blocks.Quotient.Block

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Start: the quotient block before its first identity

## Purpose
The quotient block first declares three registers, sets the accumulator and the selector buckets
to 0 and fills the table of the powers of `y`. This file proves that the check accepts those lines
and that what follows them starts in a state `GS`, the one that the triples of the interpreter and
of the generated parts are about; then the five registers of the machine. Layer: coverage (SPEC §3).

## Main definitions
* `Start`: what the block needs of the state before it: names and meaningful slots.
* `outNames`: every name that can be in scope around the block.
* `S0q`: the start state for the interpreter's theorems: the names and slots after the powers.

## Main statements
* `Start.pre`: `S0q` satisfies `QPre`, the start facts of the interpreter.
* `start_ok`: **the lines before the first identity are accepted**, and end in `GS … 0`.
* `vmRegs_ok`: the machine's registers are accepted, and end at the loop's bound `QBound`.

## Proof strategy
The buckets and the powers are counted loops (`count_ok`): after `t` iterations the first `t` words
are written (`dle_snoc`). The interpreter's slots `Dh` are among those then written (`dle_ready`),
by linear arithmetic on the consecutive regions.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Ir/Blocks/Quotient/Prologue.lean`, `Block.lean`; template `QuotientNumeratorBlock.yul`
lines 80-170.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-! ### The state before the block -/

/-- **Every name that can be in scope around the quotient block**: those of the cuts of the main
    block. The block's own names are none of them. -/
def outNames : List String := allNames

section
variable (L : Layout) (cfg : QCfg) (prog : List QInstr) (ns : List String) (D : DSet)

/-- **What the block needs of the state before it**, with the names `ns` and the slots `D`. -/
structure Start : Prop where
  /-- The names are names of a cut. -/
  names : ∀ x ∈ ns, x ∈ outNames
  /-- `r` is bound. -/
  hr : "r" ∈ ns
  /-- The key's address variable is bound. -/
  hvk : "vk" ∈ ns
  /-- The data words are meaningful. -/
  hdata : ∀ i < cfg.ndata, D.has L "data" i = true
  /-- The payload was loaded. -/
  hrom : ∀ i < cfg.nrom (qlen prog), D.has L "vk" i = true

/-- The slots after the accumulator and `t` buckets are set to 0 and `u` powers are stored. -/
def Dq (t u : Nat) : DSet := ((D.write L "numer" 0 1).write L "sel" 0 t).write L "spow" 1 u

/-- **The start state for the interpreter**: the names around the block, and the slots after the
    lines before the first identity. No value is recorded. -/
def S0q : SState := lb ns [] (Dq L D cfg.nsel (cfg.npow - 1))

/-- The three registers declared first. -/
def ns1 : List String := "q_program_mptr" :: "q_const_mptr" :: "y" :: ns

/-- Their known values. -/
def K1 : List (String × U256) :=
  [("q_program_mptr", BitVec.ofNat 256 cfg.progAddr),
   ("q_const_mptr", BitVec.ofNat 256 cfg.constAddr)]

end

/-! ### Slots -/

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {ns : List String} {D : DSet}

/-- Writing no word keeps the slots. -/
theorem dle_zero (D : DSet) (r : RegionName) (a : Nat) : DLe L (D.write L r a 0) D := by
  intro q i hi
  rcases (DSet.has_write_iff ..).mp hi with ⟨_, h1, h2⟩ | ⟨h, _⟩
  · omega
  · exact h

/-- **One more word**: writing the words `a … a+n-1` and then the word `a+n` makes the words
    `a … a+n` meaningful. -/
theorem dle_snoc (D : DSet) (r : RegionName) (a n : Nat) :
    DLe L (D.write L r a (n + 1)) ((D.write L r a n).write L r (a + n) 1) := by
  intro q i hi
  simp only [DSet.has_write_iff] at hi ⊢
  rcases hi with ⟨rfl, h1, h2⟩ | ⟨h, h'⟩
  · by_cases he : i = a + n
    · exact .inl ⟨rfl, by omega, by omega⟩
    · exact .inr ⟨.inl ⟨rfl, h1, by omega⟩, by omega⟩
  · exact .inr ⟨.inr ⟨h, by omega⟩, by omega⟩

/-- **A slot before the block keeps its meaning**, for a word of `data` or of the payload. -/
theorem Dq_low (h : Fit L cfg prog) {t u : Nat} {r : RegionName} {i : Nat}
    (hD : D.has L r i = true)
    (hr : (L.region r).base + 32 * i + 32 ≤ cfg.selAddr (qlen prog)) :
    (Dq L D t u).has L r i = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  simp only [Dq, DSet.has_write_iff, h.numer, h.sel, h.spow]
  exact .inr ⟨.inr ⟨.inr ⟨hD, by omega⟩, by omega⟩, by omega⟩

/-- The accumulator, after the lines. -/
theorem Dq_numer (h : Fit L cfg prog) {t u : Nat} (ht : t ≤ cfg.nsel) :
    (Dq L D t u).has L "numer" 0 = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  simp only [Dq, DSet.has_write_iff, h.numer, h.sel, h.spow]
  exact .inr ⟨.inr ⟨.inl ⟨trivial, by omega, by omega⟩, by omega⟩, by omega⟩

/-- The buckets, after the lines. -/
theorem Dq_sel (h : Fit L cfg prog) {t u i : Nat} (hi : i < t) (ht : t ≤ cfg.nsel) :
    (Dq L D t u).has L "sel" i = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  simp only [Dq, DSet.has_write_iff, h.sel, h.spow]
  exact .inr ⟨.inl ⟨trivial, by omega, by omega⟩, by omega⟩

/-- The powers, after the lines. -/
theorem Dq_spow {t u i : Nat} (h1 : 1 ≤ i) (hi : i < 1 + u) :
    (Dq L D t u).has L "spow" i = true := by
  simp only [Dq, DSet.has_write_iff]; exact .inl ⟨trivial, h1, hi⟩

/-- **The start facts of the interpreter.** -/
theorem Start.pre (h : Fit L cfg prog) (hs : Start L cfg prog ns D) :
    QPre L cfg (S0q L cfg ns D) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine ⟨fun x hx hc => ?_, hs.hr, hs.hvk, fun i hi => ?_, fun i h1 hi => ?_, fun i hi => ?_⟩
  · have : ∀ y ∈ regs ++ armNames, y ∉ outNames := by decide
    exact this x hx (hs.names x hc)
  · exact Dq_low h (hs.hdata i hi) (by rw [h.dat]; dsimp only; omega)
  · exact Dq_spow h1 (by omega)
  · exact Dq_sel h hi (Nat.le_refl _)

/-- **The interpreter's slots are meaningful after the lines before the first identity.** -/
theorem dle_ready (h : Fit L cfg prog) (hs : Start L cfg prog ns D) :
    DLe L (Dh L cfg prog (S0q L cfg ns D) 0) (Dq L D cfg.nsel (cfg.npow - 1)) := by
  -- Strategy: a slot of `Dh` is a word of the payload, a bucket, the accumulator, or a slot of the
  -- start state; each is in `Dq`.
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  intro r i hi
  simp only [Dh, Dg, Xq, room, DSet.has_write_iff, DSet.has_kill_iff] at hi
  rcases hi with ⟨_, h1, h2⟩ | ⟨⟨⟨rfl, h1, h2⟩ | ⟨⟨rfl, h1, h2⟩ | ⟨⟨rfl, h1, h2⟩ | ⟨h0, -⟩, -⟩, -⟩,
    -⟩, -⟩
  · omega
  · obtain rfl : i = 0 := by omega
    exact Dq_numer h (Nat.le_refl _)
  · exact Dq_sel h (by omega) (Nat.le_refl _)
  · exact Dq_low h (hs.hrom i (by omega)) (by rw [h.vk]; dsimp only; omega)
  · exact h0

/-! ### The names -/

/-- The scope after the three registers. -/
theorem Start.around (hs : Start L cfg prog ns D) : Around .horner (ns1 ns) (K1 cfg) := by
  refine ⟨by simp [ns1, hs.hr], fun _ => by simp [ns1], fun p hp => ?_⟩
  simp only [K1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp [ns1, K1, look_cons]

/-- **A name of the block is not in scope before it.** -/
theorem Start.fresh (hs : Start L cfg prog ns D) {x : String} (hx : x ∉ outNames) : x ∉ ns :=
  fun hc => hx (hs.names x hc)

/-- A name that is new after the three registers. -/
theorem Start.fresh1 (hs : Start L cfg prog ns D) {x : String}
    (hx : x ∉ "q_program_mptr" :: "q_const_mptr" :: "y" :: outNames) : x ∉ ns1 ns := by
  simp only [ns1, List.mem_cons, not_or] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hs.fresh hx.2.2.2⟩

/-! ### The lines -/

/-- **The three registers and the accumulator.** -/
theorem regs_ok (h : Fit L cfg prog) (hs : Start L cfg prog ns D) (hy : cfg.yIdx < cfg.ndata) :
    Acc (qC L F) none (lb ns [] D) (toACodeL (qRegsPC cfg (qlen prog)))
      (lb (ns1 ns) (K1 cfg) (D.write L "numer" 0 1)) := by
  rw [qRegsPC_toACode]
  have n1 : "y" ∉ ns := hs.fresh (by decide)
  have n2 : "q_const_mptr" ∉ ns := hs.fresh (by decide)
  have n3 : "q_program_mptr" ∉ ns := hs.fresh (by decide)
  refine Acc.cons (Acc1.letE_low (K' := []) ?_ n1 (h.varFree (by decide))
    (fun _ _ h => by simp at h)) ?_
  · exact load_at rfl (stat_lit _) (by rw [Layout.addr, h.dat]) (by rw [h.dat]; exact hy)
      (hs.hdata _ hy)
  refine Acc.cons (Acc1.letE_known (v := BitVec.ofNat 256 cfg.constAddr) rfl rfl (by simp [n2])
    (h.varFree (by decide))) ?_
  refine Acc.cons (Acc1.letE_known (v := BitVec.ofNat 256 cfg.progAddr) rfl rfl (by simp [n3])
    (h.varFree (by decide))) ?_
  exact Acc.cons (Acc1.store_to rfl (by rw [AExpr.stat, Layout.addr, h.numer]; rfl) rfl
    (by rw [h.numer]; exact Nat.one_pos) h.isRom.2.2.1 (DLe.refl _ _)) (Acc.nil (SLe.refl _ _))

/-- **The buckets are set to 0.** -/
theorem buckets_ok (h : Fit L cfg prog) (hs : Start L cfg prog ns D) (D : DSet) :
    Acc (qC L F) none (lb (ns1 ns) (K1 cfg) D) (toACodeL (qBucketsPC cfg (qlen prog)))
      (lb (ns1 ns) (K1 cfg) (D.write L "sel" 0 cfg.nsel)) := by
  -- Strategy: `count_ok` with the counter's value `32 j`; the store is `store_to`.
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have hsm := h.small
  have hS := hs.around
  unfold qBucketsPC
  split
  · next h0 =>
    rw [h0]
    exact Acc.nil ⟨rfl, fun _ _ h => h, dle_zero _ _ _, .of_bot rfl rfl⟩
  have ni : "q_sel_zero_off" ∉ ns1 ns := hs.fresh1 (by decide)
  refine Acc.cons (Acc1.strengthen (count_ok (v := fun j => 32 * j)
    (fun j => D.write L "sel" 0 j) hS ni (h.varFree (by decide)) ⟨rfl, rfl⟩ (fun j hj => ?_)
    (fun j hj => ?_) (fun j => rfl) fun j hj => ?_)
    ⟨rfl, fun _ _ h => h, dle_zero _ _ _, .of_bot rfl rfl⟩) (Acc.nil (SLe.refl _ _))
  · refine ⟨by simp [PExpr.toAExpr, AExpr.ok], ?_⟩
    simp only [PExpr.toAExpr, AExpr.stat, look_cons, ite_true]
    rw [lt_eval_ofNat _ _ (by omega) (by omega)]
    congr 2; exact decide_eq_decide.mpr (by omega)
  · refine ⟨by simp [PExpr.toAExpr, AExpr.ok], ?_⟩
    simp only [PExpr.toAExpr, AExpr.stat, look_cons, ite_true, Op2.eval, ← BitVec.ofNat_add]
    rfl
  · have hK := hS.known ni (BitVec.ofNat 256 (32 * j))
    refine Acc1.block_to [] (Acc.cons (Acc1.store_to (D' := D.write L "sel" 0 (j + 1)) ?_ ?_ rfl ?_
      h.isRom.2.1 ?_) (Acc.nil (SLe.refl _ _))) rfl rfl rfl rfl hK.keys (DLe.refl _ _)
    · simp [PExpr.toAExpr, AExpr.ok, selPE]
    · simp only [selPE, PExpr.toAExpr, AExpr.stat, look_cons, ite_true, Op2.eval,
        ← BitVec.ofNat_add, Layout.addr, h.sel]
    · rw [h.sel]; exact hj
    · have := dle_snoc (L := L) D "sel" 0 j
      rwa [Nat.zero_add] at this

/-- **The powers of `y` are stored.** `hp`: without a bucket there is no table. -/
theorem powers_ok (h : Fit L cfg prog) (hs : Start L cfg prog ns D)
    (hp : cfg.nsel = 0 → cfg.npow ≤ 1) (D : DSet) :
    Acc (qC L F) none (lb (ns1 ns) (K1 cfg) D) (toACodeL (qPowersPC cfg (qlen prog)))
      (lb (ns1 ns) (K1 cfg) (D.write L "spow" 1 (cfg.npow - 1))) := by
  -- Strategy: a block with one variable whose value is not kept, then `count_ok` with the
  -- counter's value `t + 1`.
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have hsm := h.small
  have hS := hs.around
  unfold qPowersPC
  split
  · next h0 =>
    have : cfg.npow - 1 = 0 := by rcases h0 with h0 | h0 <;> [have := hp h0; skip] <;> omega
    rw [this]
    exact Acc.nil ⟨rfl, fun _ _ h => h, dle_zero _ _ _, .of_bot rfl rfl⟩
  have nw : "q_y_power" ∉ ns1 ns := hs.fresh1 (by decide)
  have hS1 := hS.cons "q_y_power"
  have ni : "q_y_power_i" ∉ "q_y_power" :: ns1 ns := by
    rw [List.mem_cons, not_or]; exact ⟨by decide, hs.fresh1 (by decide)⟩
  refine Acc.cons (Acc1.block_to ["q_y_power"]
    (U := lb (ns1 ns) (K1 cfg) (D.write L "spow" 1 (cfg.npow - 1)))
    (T' := lb ("q_y_power" :: ns1 ns) (K1 cfg) (D.write L "spow" 1 (cfg.npow - 1)))
    (Acc.cons (Acc1.letE_new hS rfl nw (h.varFree (by decide)))
    (Acc.cons ?_ (Acc.nil (SLe.refl _ _)))) rfl rfl rfl rfl hS.keys (DLe.refl _ _))
    (Acc.nil (SLe.refl _ _))
  refine Acc1.strengthen (count_ok (v := fun j => j + 1) (fun j => D.write L "spow" 1 j) hS1
    ni (h.varFree (by decide)) ⟨rfl, rfl⟩ (fun j hj => ?_) (fun j hj => ?_) (fun j => rfl)
    fun j hj => ?_) ⟨rfl, fun _ _ h => h, dle_zero _ _ _, .of_bot rfl rfl⟩
  · refine ⟨by simp [PExpr.toAExpr, AExpr.ok], ?_⟩
    simp only [PExpr.toAExpr, AExpr.stat, look_cons, ite_true]
    rw [lt_eval_ofNat _ _ (by omega) (by omega)]
    congr 2; exact decide_eq_decide.mpr (by omega)
  · refine ⟨by simp [PExpr.toAExpr, AExpr.ok], ?_⟩
    simp only [PExpr.toAExpr, AExpr.stat, look_cons, ite_true, Op2.eval, ← BitVec.ofNat_add]
  · have hK := hS1.known ni (BitVec.ofNat 256 (j + 1))
    have hr := hK.hr; have hyn := hK.hy rfl
    refine Acc1.block_to [] (Acc.cons (Acc1.assign_keep ?_ (by simp) ?_ (h.varFree (by decide)))
      (Acc.cons (Acc1.store_to (D' := D.write L "spow" 1 (j + 1)) ?_ ?_ ?_ ?_
      h.isRom.2.2.2.1 ?_) (Acc.nil (SLe.refl _ _)))) rfl rfl rfl rfl hK.keys (DLe.refl _ _)
    · simp only [PExpr.toAExpr, AExpr.ok, decide_eq_true hr, decide_eq_true hyn, Bool.and_true]
      simp
    · simp [K1, look]
    · simp [PExpr.toAExpr, AExpr.ok]
    · have hj' : Holds (("q_y_power_i", BitVec.ofNat 256 (j + 1)) :: K1 cfg)
          (.var "q_y_power_i") (j + 1) := by simp [Holds, AExpr.stat, look_cons]
      have := stat_add' (stat_lit (cfg.spowAddr (qlen prog))) (stat_shl5 hj')
      simp only [Layout.addr, h.spow]
      exact this
    · simp [PExpr.toAExpr, AExpr.ok]
    · rw [h.spow]; dsimp only; omega
    · have := dle_snoc (L := L) D "spow" 1 j
      rwa [Nat.add_comm 1 j] at this

/-- **The lines before the first identity are accepted**, and what follows starts in `GS … 0`. -/
theorem start_ok (h : Fit L cfg prog) (hs : Start L cfg prog ns D) (hy : cfg.yIdx < cfg.ndata)
    (hp : cfg.nsel = 0 → cfg.npow ≤ 1) :
    Acc (qC L F) none (lb ns [] D)
      (toACodeL (qRegsPC cfg (qlen prog) ++ qBucketsPC cfg (qlen prog) ++
        qPowersPC cfg (qlen prog)))
      (GS L (room cfg prog) (Xq L cfg prog (S0q L cfg ns D)) (ns1 ns) (K1 cfg) 0) := by
  rw [toACodeL_append, toACodeL_append]
  exact Acc.weaken (Acc.append (Acc.append (regs_ok h hs hy) (buckets_ok h hs _))
    (powers_ok h hs hp _)) ⟨rfl, fun _ _ h => h, dle_ready h hs, .of_bot rfl rfl⟩

/-- **The machine's registers are accepted**, and lead to the loop's bound. -/
theorem vmRegs_ok (h : Fit L cfg prog) (hs : Start L cfg prog ns D) :
    Acc (qC L F) none (GS L (room cfg prog) (Xq L cfg prog (S0q L cfg ns D)) (ns1 ns) (K1 cfg) 0)
      (toACodeL (qVmRegsPC cfg (qlen prog))) (QBound L cfg prog (S0q L cfg ns D) QAbs.init) := by
  -- Strategy: five declarations with known values, each of a new name; then the state is the loop's
  -- bound for the machine at its start.
  rw [qVmRegsPC_toACode]
  have hf : ∀ x ∈ regs, L.varFree x = true := fun x hx => h.varFree
    ((by decide : ∀ x ∈ regs, x ≠ "vk") x hx)
  have n : ∀ x ∈ ["q_pc", "q_end", "q_sp", "q_top", "q_has_top"],
      x ∉ "q_program_mptr" :: "q_const_mptr" :: "y" :: outNames := by decide
  have n1 := hs.fresh1 (n "q_pc" (by simp))
  have n2 := hs.fresh1 (n "q_end" (by simp))
  have n3 := hs.fresh1 (n "q_sp" (by simp))
  have n4 := hs.fresh1 (n "q_top" (by simp))
  have n5 := hs.fresh1 (n "q_has_top" (by simp))
  refine Acc.cons (Acc1.letE_known (v := BitVec.ofNat 256 cfg.progAddr) (by simp [AExpr.ok, ns1])
    (by simp [AExpr.stat, K1, look_cons]) n1 (hf _ (by decide))) ?_
  refine Acc.cons (Acc1.letE_known (v := BitVec.ofNat 256 (cfg.progAddr + qlen prog))
    (by simp [AExpr.ok, ns1]) (by simp [AExpr.stat, K1, look_cons, Op2.eval, BitVec.ofNat_add])
    (by simp [n2]) (hf _ (by decide))) ?_
  refine Acc.cons (Acc1.letE_known (v := BitVec.ofNat 256 (cfg.stackAddr (qlen prog))) rfl rfl
    (by simp [n3]) (hf _ (by decide))) ?_
  refine Acc.cons (Acc1.letE_known (v := 0#256) rfl rfl (by simp [n4]) (hf _ (by decide))) ?_
  refine Acc.cons (Acc1.letE_known (v := 0#256) rfl rfl (by simp [n5]) (hf _ (by decide))) ?_
  refine Acc.nil (qle (fun p hp => ?_) (DLe.refl _ _))
  simp only [Kq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [look_cons, K1, QAbs.init]

end

end Midfall.Proofs.Coverage.Qvm
