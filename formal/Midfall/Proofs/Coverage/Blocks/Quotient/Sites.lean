import Midfall.Ir.Blocks.Quotient.Block
import Midfall.Proofs.Lowering.Block

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Sites: the interpreter block has no precompile call

## Purpose
The soundness theorem numbers the precompile calls of a block (`sitesL`), so that a statement about
the block can name the answer of each. The interpreter calls no precompile, whatever the program:
this file proves that the site pass goes through the block `qBlock` and counts none, when the
native bodies have none. Layer: coverage (SPEC §3).

## Main definitions
None.

## Main statements
* `cloop_sites`: a counted loop whose body has no site has none.
* `ma7_sites`, `lin7_sites`, `run_sites`: the arms with loops have none.
* `iter_sites`: an iteration has none.
* `qBlock_sites`: the block has none.

## Proof strategy
The site pass is computed on straight-line code (`simp`); a loop and a `switch` have no site when
each iteration and each arm has none (`loopSites_id`).

## Assumptions
The native bodies have no site (a hypothesis of each statement that has them).

## References
SPEC §6 (sites); `Midfall/Ir/Code.lean` (`sitesL`), `Midfall/Proofs/Lowering/Block.lean`
(`loopSites_id`, `sitesL_append`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Lowering

/-- A counted loop whose body has no call site has none. -/
theorem cloop_sites (k : Nat) (x : String) (bd : PExpr) (body : Nat → List PCode)
    (h : ∀ i n, sitesL (toACodeL (body i)) n = some n) (n : Nat) :
    (cloopPC k x bd body).toACode.sites n = some n := by
  simp only [cloopPC_toACode, ACode.sites, sitesL]
  exact loopSites_id _ _ h (fun _ _ => rfl) _ _ _

/-- Computing the site pass of straight-line code, given (as `*`) that of its loops. -/
macro "sites_tac" : tactic => `(tactic| simp [toACodeL, toACodeL_append, sitesL, sitesL_append,
  ACode.sites, PCode.toACode, term3PC_toACode, rowHeadPC_toACode, prodReadPC_toACode,
  accAddPC_toACode, ma7PrePC_toACode, ma7PostPC_toACode, spillPC_toACode, pushMemU16PC_toACode,
  pushConstU8PC_toACode, popPC_toACode, negPC_toACode, constU8PC_toACode, memU16PC_toACode,
  addConstMemPC_toACode, addProdPC_toACode, foldSelectorPC_toACode,
  nativePermPC_toACode, nativeLookupPC_toACode, vkKeyPC_toACode, qRegsPC_toACode,
  qVmRegsPC_toACode, qEpiloguePC_toACode, *])

/-- **`modarith7` has no call site**: five counted loops, some with a counted loop inside. -/
theorem ma7_sites (cfg : QCfg) (len : Nat) (ro : Rom) (o d : Nat) (m : MA7) (n : Nat) :
    sitesL (toACodeL (modarith7PC cfg len ro o d m)) n = some n := by
  have hl : ∀ n, (linGroupPC cfg len ro (m.kLin o) m.lin).toACode.sites n = some n :=
    cloop_sites _ _ _ _ fun b n => by
      simp only [toACodeL, sitesL]; rw [cloop_sites]; intro i n; sites_tac
  have hr : ∀ n, (rowGroupPC cfg len ro (m.kRow o) m.rows).toACode.sites n = some n :=
    cloop_sites _ _ _ _ fun b n => by
      simp only [toACodeL_append, rowHeadPC_toACode, List.cons_append, List.nil_append, toACodeL,
        sitesL, ACode.sites]
      rw [cloop_sites]; intro i n; sites_tac
  have hp : ∀ n, (pairGroupPC cfg len ro (m.kPair o) m.pairs).toACode.sites n = some n :=
    cloop_sites _ _ _ _ fun b n => by
      simp only [toACodeL, PCode.toACode, sitesL, ACode.sites, advPC]
      rw [cloop_sites]; intro i n
      simp only [toACodeL, PCode.toACode, sitesL, ACode.sites]
      rw [cloop_sites]; intro j n; sites_tac
  have hm : ∀ n, (memGroupPC cfg len ro (m.kMem o) m.mems).toACode.sites n = some n :=
    cloop_sites _ _ _ _ fun b n => by sites_tac
  have hq : ∀ n, (prodGroupPC cfg len ro (m.kProd o) m.prods).toACode.sites n = some n :=
    cloop_sites _ _ _ _ fun b n => by sites_tac
  simp only [modarith7PC, ma7GroupsPC]
  sites_tac

/-- A run has no call site: one loop. -/
theorem run_sites (cfg : QCfg) (len : Nat) (ro : Rom) (k : Nat) (ts : List (Nat × Nat × Nat))
    (n : Nat) : sitesL (toACodeL (runPC cfg len ro k ts)) n = some n := by
  simp only [runPC_toACode, sitesL, ACode.sites]
  rw [loopSites_id _ _ (fun j n => by simp only [runItemPC_toACode]; sites_tac) (fun _ _ => rfl)]

/-- `lin7` has no call site: one counted loop. -/
theorem lin7_sites (cfg : QCfg) (len : Nat) (ro : Rom) (k d : Nat) (ts : List (Nat × Nat))
    (n : Nat) : sitesL (toACodeL (lin7PC cfg len ro k d ts)) n = some n := by
  have hl := fun n => cloop_sites 7 "q_i" (pd 7) (fun j => term3PC cfg ro (k + 3 * j) "q_ptr" ++
    [accAddPC (linTermPX cfg len (ts.getD j (0, 0)))]) (fun j n => by sites_tac) n
  simp only [lin7PC_toACode, sitesL, hl]
  sites_tac

/-- **An iteration has no call site**, whatever its annotations, when the native bodies have
    none. -/
theorem iter_sites (cfg : QCfg) (len : Nat) (ro : Rom) (nb : NK → List PCode)
    (ops : List Nat) (hnbs : ∀ k n, sitesL (toACodeL (nb k)) n = some n) (a : QAbs) (i : QInstr)
    (n : Nat) : sitesL (toACodeL (iterPC cfg len ro nb ops a i)) n = some n := by
  have hid : ∀ j n, sitesL (toACodeL (if j < cfg.nident then nb (.ident j) else [.revert0])) n =
      some n := fun j n => by split <;> sites_tac
  have harm : ∀ o n, sitesL (toACodeL (qArmPC cfg len ro nb a i o)) n = some n := by
    intro o n
    unfold qArmPC
    split <;> first
      | exact ma7_sites ..
      | exact lin7_sites ..
      | exact run_sites ..
      | simp [nativeIdentPC_toACode, sitesL, ACode.sites, loopSites_id _ _ hid (fun _ _ => rfl)]
        done
      | sites_tac
  simp only [iterPC_toACode, sitesL, ACode.sites]
  rw [loopSites_id _ _ (fun j => harm _) (fun _ _ => rfl)]

/-- **The interpreter block has no call site**, when the native bodies have none: the site pass
    returns the number it starts from. -/
theorem qBlock_sites (cfg : QCfg) (prog : List QInstr) (hash : Nat) (nb : NK → List PCode)
    (hnbs : ∀ k n, sitesL (toACodeL (nb k)) n = some n) :
    sitesL (qBlock cfg prog hash nb) 0 = some 0 := by
  have hl : ∀ n, (qLoopPC cfg prog nb).toACode.sites n = some n := fun n =>
    loopSites_id _ _ (fun i m => iter_sites cfg _ _ nb _ hnbs ..) (fun _ _ => rfl) _ _ _
  rw [qBlock_eq]
  sites_tac

end Midfall.Proofs.Coverage.Qvm
