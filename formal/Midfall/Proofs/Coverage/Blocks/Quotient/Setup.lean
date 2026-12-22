import Midfall.Proofs.Coverage.Seq
import Midfall.Ir.Blocks.Quotient.Block

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Setup: the static bound of an iteration

## Purpose
The function `QBound : QAbs → SState` of the stepwise acceptance theorem: the
static state at the head of an iteration, a function of the abstract state only (and of the fixed
context: the configuration, the program, the state `S0` the block starts in). Its known values are
the six registers the abstract state determines; its meaningful slots are a fixed set (the
read-only region, the selector buckets, the accumulator, the inputs of `S0`) plus the spilled
words `stack[0 … depth)`.

## Main definitions
* `qlen`, `Fit`, `qC`, `regs`, `Kq`, `Dh`, `QBound`: the bound.
* `QPre`: what the block's start state must give (decided on a concrete `S0`).

## Main statements
* `Fit.own`: the interpreter's own layout has the interpreter's memory.
* `QPre.of_above`: the start facts, when every slot above the payload is meaningful.
* `hasQ_*`: the slots the arms read are meaningful at the bound.
* `dle_spill`, `dle_pop`, `dle_numer_sel`: the arms' writes keep the bound's slots.

## Proof strategy
Slot facts: `DSet.has_write_iff` three times and linear arithmetic on the consecutive layout.

## Assumptions
`QPre` lists what is assumed of the start state: fresh names, `vk` and `r` bound, and meaningful
slots (data, accumulator, buckets, powers from the first on).

## References
`Midfall.Ir.Qvm.Instr` (the abstract state), `Midfall.Ir.Blocks.Quotient.Layout` (the regions);
SPEC §7.1, §18.10; PLAN §3 decision 47.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

section
variable (L : Layout) (cfg : QCfg) (prog : List QInstr)

/-- The program's byte length. -/
abbrev qlen : Nat := (encodeProg prog).length

/-- **The layout `L` has the interpreter's memory**: the six regions the interpreter uses are
    where the configuration says, the read-only region is the program's payload, and no fixed table
    has the name of one of them. The interpreter's own layout has these facts (`Fit.own`); so has
    the layout of a main block, in which the same bytes also have other names. -/
structure Fit : Prop where
  /-- The interpreter's memory ends below `2^32`. -/
  small : cfg.endAddr (qlen prog) < 2 ^ 32
  /-- The key's payload. -/
  vk : L.region "vk" = ⟨cfg.base, cfg.nrom (qlen prog)⟩
  /-- The data words. -/
  dat : L.region "data" = ⟨cfg.dataAddr (qlen prog), cfg.ndata⟩
  /-- The selector powers. -/
  spow : L.region "spow" = ⟨cfg.spowAddr (qlen prog), cfg.npow⟩
  /-- The selector buckets. -/
  sel : L.region "sel" = ⟨cfg.selAddr (qlen prog), cfg.nsel⟩
  /-- The main accumulator. -/
  numer : L.region "numer" = ⟨cfg.numerAddr (qlen prog), 1⟩
  /-- The spill stack. -/
  stack : L.region "stack" = ⟨cfg.stackAddr (qlen prog), cfg.nstack⟩
  /-- The read-only region holds the payload, with the program in it. -/
  rom : L.rom = some (qRom cfg prog)
  /-- None of the regions is a fixed table. -/
  tab : L.isTab "vk" = false ∧ L.isTab "data" = false ∧ L.isTab "sel" = false ∧
    L.isTab "numer" = false ∧ L.isTab "spow" = false ∧ L.isTab "stack" = false

/-- The registers, innermost first, as the code before the loop declares them. -/
def regs : List String :=
  ["q_has_top", "q_top", "q_sp", "q_end", "q_pc", "q_program_mptr", "q_const_mptr", "y"]

/-- The names the arms declare (must be fresh in the block's start state). -/
def armNames : List String :=
  ["q_op", "qconst", "q_ptr", "q_flags", "q_cond_ptr", "q_acc", "q_counts_word", "q_lin_count",
    "q_row_count", "q_pairwise_count", "q_mem_count", "q_product_count", "q_lin_block", "q_i",
    "q_word", "q_row_block", "q_lhs", "q_lhs_value", "q_rhs", "q_pair_block", "q_pair_word",
    "q_lhs_base", "q_rhs_base", "q_coeff_pc", "q_j", "q_mem_block", "q_product_block",
    "q_native_idx", "q_selector_payload", "q_sel_idx", "q_sel_gap", "q_eval", "q_target_ptr",
    "q_sel_acc", "q_count", "q_run_end"]

/-- **The known values at the head of an iteration**: the six registers the abstract state
    determines (`q_top` is not kept). -/
def Kq (a : QAbs) : List (String × U256) :=
  [("q_has_top", BitVec.ofNat 256 a.top.toNat),
   ("q_sp", BitVec.ofNat 256 (cfg.stackAddr (qlen prog) + 32 * a.depth)),
   ("q_end", BitVec.ofNat 256 (cfg.progAddr + qlen prog)),
   ("q_pc", BitVec.ofNat 256 (cfg.progAddr + a.off)),
   ("q_program_mptr", BitVec.ofNat 256 cfg.progAddr),
   ("q_const_mptr", BitVec.ofNat 256 cfg.constAddr)]

/-- **The meaningful slots at the head of an iteration with `d` spilled words**: the start
    state's, after the key load, with the selector buckets, the accumulator and the spilled prefix
    `stack[0, d)` written; nothing else meets the stack region (it is killed first, so a pop, which
    shrinks the prefix, keeps the bound). (A slot of the start state that overlaps one of these
    regions without being one of its words is forgotten; the arms only rewrite words of these
    regions, spill the word `stack[d]` and pop the word `stack[d - 1]`.) -/
def Dh (S0 : SState) (d : Nat) : DSet :=
  ((((S0.D.write L "vk" 0 (cfg.nrom (qlen prog))).write L "sel" 0
    cfg.nsel).write L "numer" 0 1).kill (cfg.stackAddr (qlen prog))
    (cfg.stackAddr (qlen prog) + 32 * cfg.nstack)).write L "stack" 0 d

/-- **The bound at the head of an iteration** with abstract state `a`. -/
def QBound (S0 : SState) (a : QAbs) : SState :=
  ⟨regs ++ S0.ns, Kq cfg prog a, Dh L cfg prog S0 a.depth, false, []⟩

/-- **What the block's start state gives**: the arms' names are fresh, `r` and the key's address
    variable `vk` are bound, and the inputs (data words, selector powers, selector buckets) are
    meaningful. -/
structure QPre (S0 : SState) : Prop where
  /-- The registers and the arms' names are not bound. -/
  fresh : ∀ x ∈ regs ++ armNames, x ∉ S0.ns
  /-- `r` is bound. -/
  hr : "r" ∈ S0.ns
  /-- The key's address variable is bound (outside the block, by `loadimmutable`). -/
  hvk : "vk" ∈ S0.ns
  /-- The data words are meaningful. -/
  hdata : ∀ i, i < cfg.ndata → S0.D.has L "data" i = true
  /-- The selector powers are meaningful, from the first on (the template never writes word `0`,
      and never reads it: `fold_selector` skips the power when the gap is `0`). -/
  hspow : ∀ i, 1 ≤ i → i < cfg.npow → S0.D.has L "spow" i = true
  /-- The selector buckets are meaningful (a loop the block does not contain zeroes them). -/
  hsel : ∀ i, i < cfg.nsel → S0.D.has L "sel" i = true

/-- The context of the interpreter in the layout `L`, with a helper table `F`. The interpreter calls
    no helper; a generated native body may (the generator has an optional helper `q_pow5`), so the
    table is a parameter. -/
abbrev qC (L : Layout) (F : Fns) : Ctx := ⟨L, F⟩

/-- The names a native arm has declared before its body, innermost first. -/
def natNs : NK → List String
  | .ident _ => ["q_native_idx", "q_op"]
  | _ => ["q_op"]

/-- The known values of `natNs`: the opcode, the identity's index. -/
def natK : NK → List (String × U256)
  | .ident k => [("q_native_idx", BitVec.ofNat 256 k), ("q_op", 0x1b#256)]
  | n => [("q_op", BitVec.ofNat 256 n.op)]

/-- **The bound before the body of native arm `n`**, with `q_pc` at program byte `off`: the
    opcode (and the identity's index), every register known (the top and its flag 0, the stack
    pointer at the stack's base), the bound's slots with nothing spilled. The native body's
    hypothesis is a triple from this state to itself: the check accepts the body, which keeps every
    register's value and the bound's slots. -/
def NB (S0 : SState) (n : NK) (off : Nat) : SState :=
  ⟨natNs n ++ (regs ++ S0.ns),
   natK n ++ [("q_has_top", 0#256), ("q_top", 0#256),
    ("q_sp", BitVec.ofNat 256 (cfg.stackAddr (qlen prog))),
    ("q_end", BitVec.ofNat 256 (cfg.progAddr + qlen prog)),
    ("q_pc", BitVec.ofNat 256 (cfg.progAddr + off)),
    ("q_program_mptr", BitVec.ofNat 256 cfg.progAddr),
    ("q_const_mptr", BitVec.ofNat 256 cfg.constAddr)],
   Dh L cfg prog S0 0, false, []⟩

end

/-- The freshness facts of `QPre`, one per name (a conjunction `simp` splits into rewrite
    rules). -/
theorem QPre.fr {L : Layout} {cfg : QCfg} {S0 : SState} (hP : QPre L cfg S0) :
    "q_has_top" ∉ S0.ns ∧ "q_top" ∉ S0.ns ∧ "q_sp" ∉ S0.ns ∧ "q_end" ∉ S0.ns ∧ "q_pc" ∉ S0.ns ∧
    "q_program_mptr" ∉ S0.ns ∧ "q_const_mptr" ∉ S0.ns ∧ "y" ∉ S0.ns ∧ "q_op" ∉ S0.ns ∧
    "qconst" ∉ S0.ns ∧ "q_ptr" ∉ S0.ns ∧ "q_flags" ∉ S0.ns ∧ "q_cond_ptr" ∉ S0.ns ∧
    "q_acc" ∉ S0.ns ∧ "q_counts_word" ∉ S0.ns ∧ "q_lin_count" ∉ S0.ns ∧ "q_row_count" ∉ S0.ns ∧
    "q_pairwise_count" ∉ S0.ns ∧ "q_mem_count" ∉ S0.ns ∧ "q_product_count" ∉ S0.ns ∧
    "q_lin_block" ∉ S0.ns ∧ "q_i" ∉ S0.ns ∧ "q_word" ∉ S0.ns ∧ "q_row_block" ∉ S0.ns ∧
    "q_lhs" ∉ S0.ns ∧ "q_lhs_value" ∉ S0.ns ∧ "q_rhs" ∉ S0.ns ∧ "q_pair_block" ∉ S0.ns ∧
    "q_pair_word" ∉ S0.ns ∧ "q_lhs_base" ∉ S0.ns ∧ "q_rhs_base" ∉ S0.ns ∧ "q_coeff_pc" ∉ S0.ns ∧
    "q_j" ∉ S0.ns ∧ "q_mem_block" ∉ S0.ns ∧ "q_product_block" ∉ S0.ns ∧
    "q_native_idx" ∉ S0.ns ∧ "q_selector_payload" ∉ S0.ns ∧ "q_sel_idx" ∉ S0.ns ∧
    "q_sel_gap" ∉ S0.ns ∧ "q_eval" ∉ S0.ns ∧ "q_target_ptr" ∉ S0.ns ∧ "q_sel_acc" ∉ S0.ns ∧
    "q_count" ∉ S0.ns ∧ "q_run_end" ∉ S0.ns := by
  have fr := hP.fresh
  simp only [regs, armNames, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at fr
  exact fr

/-! ### The regions -/

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr}

/-- **The interpreter's own layout has the interpreter's memory**, when it ends below `2^32`. -/
theorem Fit.own (h : cfg.endAddr (qlen prog) < 2 ^ 32) : Fit (qLayout cfg prog) cfg prog := by
  have e : ∀ r, (qLayout cfg prog).region r = qRegion cfg (qlen prog) r := fun r => by
    simp only [qLayout, decide_eq_true h, ite_true]
  exact ⟨h, by rw [e]; rfl, by rw [e]; rfl, by rw [e]; rfl, by rw [e]; rfl, by rw [e]; rfl,
    by rw [e]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What the evaluation of a check needs of the layout: its read-only region and its tables. -/
theorem Fit.side (h : Fit L cfg prog) : L.rom = some (qRom cfg prog) ∧ L.isTab "vk" = false ∧
    L.isTab "data" = false ∧ L.isTab "sel" = false ∧ L.isTab "numer" = false ∧
    L.isTab "spow" = false ∧ L.isTab "stack" = false := ⟨h.rom, h.tab⟩

/-- The interpreter's own layout has its memory when the program is well formed. -/
theorem Fit.of_wf (h : Qvm.wf cfg prog = true) : Fit (qLayout cfg prog) cfg prog := by
  simp only [Qvm.wf, Bool.and_eq_true, QCfg.ok, decide_eq_true_eq] at h
  exact .own h.1.1.1.1

/-- Every name but the key's address variable may be declared and assigned. -/
theorem Fit.varFree (h : Fit L cfg prog) {x : String} (hx : x ≠ "vk") : L.varFree x = true := by
  simp [Layout.varFree, h.rom, qRom_var, hx]

/-- A region of the interpreter other than the payload may be written. -/
theorem Fit.isRom (h : Fit L cfg prog) : L.isRom "data" = false ∧ L.isRom "sel" = false ∧
    L.isRom "numer" = false ∧ L.isRom "spow" = false ∧ L.isRom "stack" = false := by
  simp [Layout.isRom, h.rom, h.tab, qRom_name]

/-- The address arithmetic of the layout, as linear facts. -/
theorem qaddrs : cfg.dataAddr (qlen prog) = cfg.base + 32 * cfg.nrom (qlen prog) ∧
    cfg.spowAddr (qlen prog) = cfg.numerAddr (qlen prog) + 32 * (1 + cfg.ngap) ∧
    cfg.selAddr (qlen prog) = cfg.dataAddr (qlen prog) + 32 * cfg.ndata ∧
    cfg.numerAddr (qlen prog) = cfg.selAddr (qlen prog) + 32 * cfg.nsel ∧
    cfg.stackAddr (qlen prog) = cfg.spowAddr (qlen prog) + 32 * cfg.npow ∧
    cfg.endAddr (qlen prog) = cfg.stackAddr (qlen prog) + 32 * cfg.nstack ∧
    cfg.progAddr = cfg.base + 32 * cfg.pre.length ∧
    cfg.nrom (qlen prog) = cfg.pre.length + (qlen prog + 31) / 32 + cfg.tail.size / 32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The start facts from the main block's entry state.** If every slot that starts at or above the
    end of the payload is meaningful, the slots `QPre` asks for are: the data words, the buckets and
    the powers all lie above the payload. Nothing is asked of the payload's own slots nor of the
    bytes below it, so `hD` holds of the entry state that forgets both (`has_kill_iff`), before and
    after the key load (`has_write_iff`). After code has written above the payload `hD` is too
    strong (it speaks of every region name, listed in the layout or not); prove `QPre`'s fields
    instead. -/
theorem QPre.of_above (h : Fit L cfg prog) {S0 : SState} (fresh : ∀ x ∈ regs ++ armNames, x ∉ S0.ns)
    (hr : "r" ∈ S0.ns) (hvk : "vk" ∈ S0.ns)
    (hD : ∀ r i, cfg.dataAddr (qlen prog) ≤ (L.region r).base + 32 * i →
      S0.D.has L r i = true) : QPre L cfg S0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine ⟨fresh, hr, hvk, fun i _ => hD _ i ?_, fun i _ _ => hD _ i ?_, fun i _ => hD _ i ?_⟩ <;>
    simp only [h.dat, h.spow, h.sel] <;> omega

/-! ### Meaningful slots at the bound -/

/-- A word of the read-only region is meaningful at the bound. -/
theorem hasQ_vk (h : Fit L cfg prog) (S0 : SState) (d k : Nat) (hk : k < cfg.nrom (qlen prog)) :
    (Dh L cfg prog S0 d).has L "vk" k = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff, h.vk, h.sel, h.numer,
    h.stack]
  simp; omega

/-- A spilled word of the stack is meaningful at the bound. -/
theorem hasQ_stack (S0 : SState) (d k : Nat) (hk : k < d) :
    (Dh L cfg prog S0 d).has L "stack" k = true := by
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff]
  simp; omega

/-- The accumulator is meaningful at the bound. -/
theorem hasQ_numer (h : Fit L cfg prog) (S0 : SState) (d : Nat) :
    (Dh L cfg prog S0 d).has L "numer" 0 = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff, h.numer, h.stack]
  simp; omega

/-- A selector bucket is meaningful at the bound. -/
theorem hasQ_sel (h : Fit L cfg prog) (S0 : SState) (d k : Nat) (hk : k < cfg.nsel) :
    (Dh L cfg prog S0 d).has L "sel" k = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff, h.sel, h.numer, h.stack]
  simp; omega

/-- A data word is meaningful at the bound, if it was at the start. -/
theorem hasQ_data (h : Fit L cfg prog) {S0 : SState} (hP : QPre L cfg S0) (d k : Nat)
    (hk : k < cfg.ndata) : (Dh L cfg prog S0 d).has L "data" k = true := by
  have h0 := hP.hdata k hk
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff, h.vk, h.dat, h.sel,
    h.numer,
    h.stack]
  simp [h0]; omega

/-- A selector power is meaningful at the bound, if it was at the start. -/
theorem hasQ_spow (h : Fit L cfg prog) {S0 : SState} (hP : QPre L cfg S0) (d k : Nat)
    (h1 : 1 ≤ k) (hk : k < cfg.npow) :
    (Dh L cfg prog S0 d).has L "spow" k = true := by
  have h0 := hP.hspow k h1 hk
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff, h.vk, h.spow, h.sel,
    h.numer,
    h.stack]
  simp [h0]; omega

/-- **Rewriting a bucket or the accumulator keeps the bound**: the bound's writes are the
    read-only region, the buckets, the accumulator and the spilled prefix; a meaningful slot that
    meets bucket `k` or the accumulator is that word. -/
theorem dle_rewrite (h : Fit L cfg prog) (S0 : SState) (d : Nat) (r : RegionName) (k : Nat)
    (hr : (r = "sel" ∧ k < cfg.nsel) ∨ (r = "numer" ∧ k = 0)) :
    DLe L (Dh L cfg prog S0 d)
      ((Dh L cfg prog S0 d).write L r k 1) := by
  -- Strategy: unfold the four writes on both sides (`has_write_iff`); the regions are named, the
  -- slot `(r', i)` is arbitrary: case on which disjunct holds, linear arithmetic on addresses.
  intro r' i hi
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have v1 := h.vk; have v2 := h.sel; have v3 := h.numer; have v4 := h.stack
  rw [DSet.has_write_iff]
  rcases hr with ⟨rfl, hk⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff, v1, v2, v3, v4] at hi ⊢
    by_cases hs : r' = "stack"
    · subst hs; simp [v4] at hi ⊢; grind
    by_cases hn : r' = "numer"
    · subst hn; simp [v3] at hi ⊢; grind
    by_cases hl : r' = "sel"
    · subst hl; simp [v2] at hi ⊢; grind
    · simp [hs, hn, hl] at hi ⊢; grind

/-- **A spill keeps the bound one word deeper**: writing `stack[d]` makes `stack[0, d + 1)` the
    spilled prefix. -/
theorem dle_spill (h : Fit L cfg prog) (S0 : SState) (d : Nat) :
    DLe L (Dh L cfg prog S0 (d + 1))
      ((Dh L cfg prog S0 d).write L "stack" d 1) := by
  -- Strategy: as `dle_rewrite`.
  intro r' i hi
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have v1 := h.vk; have v2 := h.sel; have v3 := h.numer; have v4 := h.stack
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff, v1, v2, v3, v4] at hi ⊢
  by_cases hs : r' = "stack"
  · subst hs; simp [v4] at hi ⊢; grind
  by_cases hn : r' = "numer"
  · subst hn; simp [v3] at hi ⊢; grind
  by_cases hl : r' = "sel"
  · subst hl; simp [v2] at hi ⊢; grind
  · simp [hs, hn, hl] at hi ⊢; grind

/-- **A shorter spilled prefix is a weaker bound** (a pop, the native arm's reset). -/
theorem dle_le (h : Fit L cfg prog) (S0 : SState) (d' d : Nat) (hd' : d' ≤ d)
    (hd : d ≤ cfg.nstack) :
    DLe L (Dh L cfg prog S0 d') (Dh L cfg prog S0 d) := by
  -- Strategy: as `dle_rewrite`.
  intro r' i hi
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have v1 := h.vk; have v2 := h.sel; have v3 := h.numer; have v4 := h.stack
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff, v1, v2, v3, v4] at hi ⊢
  by_cases hs : r' = "stack"
  · subst hs; simp [v4] at hi ⊢; grind
  by_cases hn : r' = "numer"
  · subst hn; simp [v3] at hi ⊢; grind
  by_cases hl : r' = "sel"
  · subst hl; simp [v2] at hi ⊢; grind
  · simp [hs, hn, hl] at hi ⊢; grind

/-- **A pop keeps the bound one word shallower**: the spilled prefix shrinks. -/
theorem dle_pop (h : Fit L cfg prog) (S0 : SState) (d : Nat) (hd : d ≤ cfg.nstack) :
    DLe L (Dh L cfg prog S0 (d - 1)) (Dh L cfg prog S0 d) :=
  dle_le h S0 (d - 1) d (by omega) hd

/-- The writes of `fold_selector` (the accumulator, then bucket `k`) keep the bound. -/
theorem dle_numer_sel (h : Fit L cfg prog) (S0 : SState) (d k : Nat) (hk : k < cfg.nsel) :
    DLe L (Dh L cfg prog S0 d)
      (((Dh L cfg prog S0 d).write L "numer" 0 1).write L "sel" k 1)
    := by
  -- Strategy: as `dle_rewrite`, with one more write unfolded.
  intro r' i hi
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have v1 := h.vk; have v2 := h.sel; have v3 := h.numer; have v4 := h.stack
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff, v1, v2, v3, v4] at hi ⊢
  by_cases hs : r' = "stack"
  · subst hs; simp [v4] at hi ⊢; grind
  by_cases hn : r' = "numer"
  · subst hn; simp [v3] at hi ⊢; grind
  by_cases hl : r' = "sel"
  · subst hl; simp [v2] at hi ⊢; grind
  · simp [hs, hn, hl] at hi ⊢; grind

end

end Midfall.Proofs.Coverage.Qvm
