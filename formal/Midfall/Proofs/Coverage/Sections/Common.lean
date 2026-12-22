import Midfall.Proofs.Lowering.Window
import Midfall.Proofs.Coverage.Sections.Main

/-!
# Midfall.Proofs.Coverage.Sections.Common: what every section's proof uses

## Purpose
The lemmas that more than one section task needs, so that no two tasks write them: which slots are
meaningful when the block starts (`entryD_has`), and the facts of `MainMap.ok` as bounds on region
sizes (`IsMain.words`). A task that finds it needs a lemma another task could use adds it here, not
in its own file. Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `entryD_has`: at entry a slot is meaningful if it misses the window, the payload and the tables.
* `helpers_lookup`: the fixed helpers have their signatures in the table of every main block.
* `IsMain.lowWords`: the scratch below the payload has at least six words.

## Proof strategy
Unfolding and `omega`.

## Assumptions
`m.ok = true`, as in `Slots`.

## References
`docs/COVERAGE.md` §2 and §5.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-- A cut with the selector sums is above the one without. -/
theorem cutS_mono {L : Layout} {m : MainMap} (h : IsMain L m) (hm : m.ok = true)
    (ns : List String) (sel clean : Bool) :
    SLe L (cutS L ns false clean) (cutS L ns sel clean) := by
  refine ⟨rfl, KLe.refl _, fun r i hh => ?_, FLe.refl _⟩
  have hz := h.zone hm
  change (persD L false).has L r i = true at hh
  change (persD L sel).has L r i = true
  rcases persD_elim false hh with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨hs, _⟩ | ha
  · exact persD_data h hm sel hi
  · exact persD_vk h hm sel hi
  · cases hs
  · cases sel
    · exact hh
    · have hb := L.bounded "sel"
      show (((persD L false).write L "sel" 0 (L.region "sel").words)).has L r i = true
      rw [DSet.has_write_iff]
      simp only [Layout.addr] at ha
      exact Or.inr ⟨hh, by omega⟩

/-- **At entry a slot is meaningful if its bytes miss solc's window, the payload and every fixed
    table.** Stated on addresses; the three hypotheses are closed by `omega` from the order of
    the regions. -/
theorem entryD_has {L : Layout} {m : MainMap} (h : IsMain L m) (lo hi : Nat) (r : RegionName)
    (i : Nat) (hw : L.addr r i + 32 ≤ lo ∨ hi ≤ L.addr r i)
    (hv : L.addr r i + 32 ≤ m.vk ∨ m.dataBase ≤ L.addr r i)
    (ht : L.addr r i + 32 ≤ m.numer) : (L.entryD lo hi).has L r i = true := by
  obtain ⟨pay, hp⟩ := h.rom
  have key : ∀ (ts : List (RegionName × List Nat)) (D : DSet), (∀ t ∈ ts, t ∈ L.tabs) →
      D.has L r i = true →
      (ts.foldl (fun D t => D.kill (L.addr t.1 0) (L.addr t.1 t.2.length)) D).has L r i = true := by
    intro ts
    induction ts with
    | nil => exact fun _ _ hD => hD
    | cons t ts ih =>
        intro D hts hD
        refine ih _ (fun u hu => hts u (List.mem_cons_of_mem _ hu)) ?_
        obtain ⟨s, hs, e⟩ := h.tabs t (hts t List.mem_cons_self)
        rw [DSet.has_kill_iff]
        refine ⟨hD, ?_⟩
        simp only [Layout.addr, e, h.ptr s hs] at ht ⊢
        omega
  unfold Layout.entryD
  refine key _ _ (fun _ ht => ht) ?_
  simp only [hp, DSet.has_kill_iff, DSet.has_all, true_and]
  simp only [Layout.addr, h.vk] at hw hv ⊢
  omega

/-- **The helpers printed before the code have their signatures in the block's table**, for every
    plan: `scalar_inv`, `transcript_init`, `common_word`, `common_uncompressed_g1`, `squeeze_to`,
    `batch_invert`, `ec_pairing`, in this order. The hypotheses on the helper table of the section
    triples, for the table of the whole block. -/
theorem helpers_lookup (M : MainPlan) :
    (partsFns M.parts).lookup "scalar_inv" = some (scalarInvPF M.siA 0).sig.2 ∧
    (partsFns M.parts).lookup "transcript_init" =
      some (transcriptInitPF M.transcript.transcriptMptr).sig.2 ∧
    (partsFns M.parts).lookup "common_word" = some (commonWordPF 0).sig.2 ∧
    (partsFns M.parts).lookup "common_uncompressed_g1" = some (g1PF 0).sig.2 ∧
    (partsFns M.parts).lookup "squeeze_to" =
      some (squeezePF M.transcript.transcriptMptr 0 "data" 0).sig.2 ∧
    (partsFns M.parts).lookup "batch_invert" =
      some (batchInvertPF (M.lagrange.batchAt 0)).sig.2 ∧
    (partsFns M.parts).lookup "ec_pairing" = some (ecPairingPF M.pairing 0 0 0).sig.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace IsMain
variable {L : Layout} {m : MainMap}

/-- The scratch below the payload has at least six words: the frame of `scalar_inv`. -/
theorem lowWords (h : IsMain L m) (hm : m.ok = true) {r : RegionName} (hr : r ∈ lowNames) :
    L.region r = ⟨m.low, (m.vk - m.low) / 32⟩ ∧ 6 ≤ (m.vk - m.low) / 32 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, -⟩ := (MainMap.ok_iff m).mp hm
  exact ⟨h.low r hr, by omega⟩

end IsMain

end Midfall.Proofs.Coverage
