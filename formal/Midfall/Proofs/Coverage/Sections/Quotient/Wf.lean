import Midfall.Proofs.Coverage.Sections.Quotient.Emit
import Midfall.Gen.Main

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Wf: what the quotient block needs of its records

## Purpose
The facts about the planner's records under which the check accepts the quotient block. The triples
of the generated parts take them as hypotheses; that they hold for every plan is proved apart, in
the files `Plan….lean`. Layer: coverage (SPEC §3).

## Main definitions
* `NamedWf`: the seven words that the native bodies read by name are data words.
* `PermWf`: a permutation argument's record is well formed.
* `LookupsWf`: a list of lookup records is well formed.
* `PartsWf`: the generated parts are made from such records.
* `QuotFacts`: **what the quotient block needs.**

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
That a plan's records satisfy these conditions: `Plan.lean` of this folder. What the code computes.

## References
`Midfall/Gen/Plan/Quotient/Parts.lean` (`partsOf`, `interpCfg`, `checkMap`); `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open Midfall.Ir Midfall.Ir.Qvm

section
variable (cfg : QCfg) (prog : List QInstr)

/-- **The words the native bodies read by name are data words**: the challenges `θ`, `β`, `γ`, the
    point `x` and the three Lagrange values. -/
structure NamedWf (P : NativePlan) : Prop where
  /-- `THETA_MPTR`. -/
  theta : DataAt cfg prog P.theta
  /-- `BETA_MPTR`. -/
  beta : DataAt cfg prog P.beta
  /-- `GAMMA_MPTR`. -/
  gamma : DataAt cfg prog P.gamma
  /-- `X_MPTR`. -/
  x : DataAt cfg prog P.x
  /-- `L_0_MPTR`. -/
  l0 : DataAt cfg prog P.l0
  /-- `L_LAST_MPTR`. -/
  lLast : DataAt cfg prog P.lLast
  /-- `L_BLIND_MPTR`. -/
  lBlind : DataAt cfg prog P.lBlind

/-- **The record of the permutation argument is well formed**: one `σ` evaluation for each column,
    `⌈n / chunk⌉` sets, a last-row evaluation for every set but the last, all in data words; and the
    tables fit in the interpreter's stack. -/
structure PermWf (p : PermPlan) : Prop where
  /-- A set has at least one column, and the number is a word that a sum with a column's number does
      not overflow. -/
  chunk : 0 < p.chunk ∧ p.chunk < 2 ^ 255
  /-- The number of sets. -/
  sets : p.zs.length = (p.vals.length + p.chunk - 1) / p.chunk
  /-- The permutation evaluations. -/
  sigmas : p.sigmas.length = p.vals.length
  /-- The last-row evaluations. -/
  last : (p.zs.filterMap fun z => z.2.2).length = p.zs.length - 1
  /-- The columns' values are data words. -/
  valsAt : ∀ w, some w ∈ p.vals → DataAt cfg prog w.addr
  /-- So are the permutation evaluations. -/
  sigmasAt : ∀ w ∈ p.sigmas, DataAt cfg prog w.addr
  /-- So are the products. -/
  zsAt : ∀ z ∈ p.zs, DataAt cfg prog z.1.addr ∧ DataAt cfg prog z.2.1.addr ∧
    ∀ w, z.2.2 = some w → DataAt cfg prog w.addr
  /-- The tables fit. -/
  room : p.scratchWords ≤ cfg.nstack

/-- **The records of the lookups are well formed**: every evaluation is a data word, the queries of
    the polynomials are named without confusion, and the three tables fit in the interpreter's
    stack. -/
structure LookupsWf (ls : List LookupPlan) : Prop where
  /-- The evaluations of the argument. -/
  evals : ∀ l ∈ ls, DataAt cfg prog l.m.addr ∧ DataAt cfg prog l.z.addr ∧
    DataAt cfg prog l.zNext.addr ∧ ∀ h ∈ l.hs, DataAt cfg prog h.addr
  /-- The polynomials: for one table of names, every query reads the word of its name. -/
  exprs : ∃ N : String → EvalWord → Prop, NamesFit cfg prog N ∧ ∀ l ∈ ls,
    ∀ e ∈ l.selector :: (l.table ++ l.chunks.flatten.flatten),
      e.All fun k i rot w => N (colVar k i rot) w
  /-- The tables fit. -/
  room : lookupScratchWords ls ≤ cfg.nstack

/-- **The generated parts of the block are made from well-formed records**, over the memory map
    `m` and with the helpers `hs`. -/
structure PartsWf (m : MainMap) (hs : List PFn) (q : QParts) : Prop where
  /-- The gates before the loop. -/
  inline : ∃ is : List QIdent, q.inline = is.flatMap (identPC m) ∧ ∀ i ∈ is, IdentWf cfg prog hs i
  /-- The native gates: one for each number the program can name. -/
  ident : ∀ k < cfg.nident, ∃ i : QIdent, q.native (.ident k) = identPC m i ∧ IdentWf cfg prog hs i
  /-- The permutation argument; no code when the circuit has none. -/
  perm : q.native .perm = [] ∨ ∃ (P : NativePlan) (p : PermPlan), P.toMainMap = m ∧
    NamedWf cfg prog P ∧ PermWf cfg prog p ∧ q.native .perm = permBodyPC P p
  /-- The lookups. -/
  lookup : ∃ (P : NativePlan) (ls : List LookupPlan), P.toMainMap = m ∧ NamedWf cfg prog P ∧
    LookupsWf cfg prog ls ∧ q.native .lookup = lookupBodyPC P ls ∧
    ∀ f ∈ optHelpers, f.name ∈ Midfall.Gen.Quotient.callsL (lookupBodyPC P ls) → f ∈ hs
  /-- The trash arguments. -/
  trash : q.trash = [] ∨ ∃ (tau : Nat) (ts : List QTrash), q.trash = [trashPC m tau ts] ∧
    DataAt cfg prog tau ∧ ∀ t ∈ ts, TrashWf cfg prog hs t
  /-- The last powers: the bucket and the power exist, and no power is `y^0`. -/
  tails : ∀ t ∈ q.tails, t.sel < cfg.nsel ∧ 1 ≤ t.pow ∧ t.pow < cfg.npow
  /-- The word of the result. -/
  quotEval : DataAt cfg prog q.quotEval

end

end Midfall.Proofs.Coverage.Qvm

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Proofs.Coverage.Qvm

/-- **What the quotient block needs** of the main block's record `M`, of its memory map `m` and of
    the layout `L`. -/
structure QuotFacts (L : Layout) (m : MainMap) (M : MainPlan) : Prop where
  /-- The program is well formed for the configuration (`compile_wf`). -/
  wf : Qvm.wf M.qCfg M.prog = true
  /-- The interpreter's map is the main map (`Plan.quotientMap`). -/
  sel : M.qCfg.nsel = m.nsel ∧ M.qCfg.npow = m.npow
  /-- The regions are where the map has them (`checkMap`). -/
  map : MapFits M.qCfg M.prog m
  /-- The payload starts at the map's address, and the regions `data` and `stack` have the map's
      sizes (`interpCfg`, `rfl`). -/
  room : M.qCfg.base = m.vk ∧ M.qCfg.ndata = (m.sel - m.dataBase) / 32 ∧
    M.qCfg.nstack = (m.top - m.stack) / 32
  /-- The stack has at least one word: the scratch of a generated gate. -/
  stack : 0 < M.qCfg.nstack
  /-- Without a bucket there is no table of powers: no line would fill it. -/
  powers : M.qCfg.nsel = 0 → M.qCfg.npow ≤ 1
  /-- **The layout's read-only region is the payload the interpreter reads**: the constants and the
      program where the configuration has them (`Plan.keyWords`, `KeyPlan.runtime`). -/
  rom : ∀ ro, L.rom = some ro → ro.bytes = M.qCfg.romBytes M.prog
  /-- The generated parts (`partsOf`). -/
  parts : PartsWf M.qCfg M.prog m M.qHelpers M.quotient

end Midfall.Proofs.Coverage
