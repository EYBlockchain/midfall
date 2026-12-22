import Midfall.Proofs.Coverage.Sections.Common
import Midfall.Proofs.Coverage.Blocks.Quotient.Block
import Midfall.Proofs.Coverage.Sections.Quotient.Finish

/-!
# Midfall.Proofs.Coverage.Sections.Quotient: the check accepts the quotient block

## Purpose
Section S7 of the main block: the interpreter of the quotient's program, the identities printed
without it, and the code around the loop. The check accepts the block from the cut after the
Lagrange section and reaches the cut with the selector sums, for every layout of a main block and
every record that satisfies `QuotFacts`. Layer: coverage (SPEC §3).

## Main definitions
None. `QuotFacts` is in `Quotient/Wf.lean`; its proof from the plan, `QuotFacts.of_plan`, in
`Quotient/Plan.lean`.

## Main statements
* `fit_main`: a main block's layout has the interpreter's memory (`Qvm.Fit`).
* `block_parts`: the block's lines, inside its braces, are accepted from a state without flags.
* `Acc1.keep_r`: a quiet statement keeps the value of `r` and a clean flag state.
* `quot_ok`: **the check accepts the quotient block.**

## Proof strategy
1. The pieces, in order, each from the end of the one before: the registers, buckets and powers
   (`start_ok`), the inline identities (`idents_ok`), the machine's registers (`vmRegs_ok`), the
   loop (`Qvm.loop_ok`, with the native bodies by `nat_ok`), the guards (`Qvm.epi_ok`), the end
   (`finish_ok`).
2. The pieces' states record neither the value of `r` nor that no failed call is untested. Both hold
   before the block, and the block is quiet (`quiet_block`), so they hold after it: the frame lemma
   `check_frame` and `check_clean`.
3. The slots of the next cut are among those of the last state (`persD_write`).

## Assumptions
None beyond `QuotFacts`, the layout's facts `IsMain` and `MainMap.ok`, and that the helpers the
generated lines call are in the helper table.

## Not covered
What the block computes: `Midfall/Proofs/Algebra`, `Midfall/Proofs/Quotient`.

## References
`docs/COVERAGE.md` §3; `Midfall/Ir/Blocks/Quotient/Tail.lean` (`quotientBlockPC`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Proofs.Coverage.Qvm

/-! ### The layout and the start -/

/-- **A main block's layout has the interpreter's memory**: the regions are the map's (`IsMain`),
    and the map has them where the interpreter's configuration does. -/
theorem fit_main {L : Layout} {m : MainMap} {M : MainPlan} (h : IsMain L m)
    (hQ : QuotFacts L m M) : Fit L M.qCfg M.prog := by
  -- Strategy: each region by its two equations; the bound below `2^32` is in `wf`; the fixed
  -- tables have the names `ptr0 … ptr7`.
  obtain ⟨b1, b2, b3⟩ := hQ.room
  obtain ⟨m1, m2, m3, m4, m5⟩ := hQ.map
  have hw := hQ.wf
  simp only [Qvm.wf, Bool.and_eq_true, QCfg.ok, decide_eq_true_eq] at hw
  have e : M.qCfg.dataAddr (qlen M.prog) = M.qCfg.base + 32 * M.qCfg.nrom (qlen M.prog) := rfl
  have ht : ∀ r, r ∉ ["ptr0", "ptr1", "ptr2", "ptr3", "ptr4", "ptr5", "ptr6", "ptr7"] →
      L.isTab r = false := by
    intro r hr
    simp only [Layout.isTab, List.any_eq_false, decide_eq_true_eq]
    intro t ht e
    obtain ⟨s, hs, he⟩ := h.tabs t ht
    exact hr (e ▸ he ▸ evalTab_mem hs)
  refine ⟨hw.1.1.1.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ht _ (by decide), ht _ (by decide),
    ht _ (by decide), ht _ (by decide), ht _ (by decide), ht _ (by decide)⟩
  · rw [h.vk, b1, m1, e, b1]; congr 1; omega
  · rw [h.dat, b2, m1]
  · rw [h.spow, m4, hQ.sel.2]
  · rw [h.sel, m2, hQ.sel.1]
  · rw [h.numer, m3]
  · rw [h.stack, b3, m5]
  · obtain ⟨pay, hp⟩ := h.rom
    rw [hp]
    have := hQ.rom _ hp
    simp only [Rom.bytes] at this
    rw [qRom, ← this]

/-- **The cut before the block is a start for it.** -/
theorem start_main {L : Layout} {m : MainMap} {M : MainPlan} (h : IsMain L m) (hm : m.ok = true)
    (hf : Fit L M.qCfg M.prog) : Start L M.qCfg M.prog (tNames M.transcript) (persD L false) where
  names := fun _ hx => mem_allNames hx
  hr := List.mem_append_right _ (by decide)
  hvk := List.mem_append_right _ (by decide)
  hdata := fun _ hi => persD_data h hm false (by rw [hf.dat]; exact hi)
  hrom := fun _ hi => persD_vk h hm false (by rw [hf.vk]; exact hi)

/-- An address that is none of memory counts as meaningful before the block. -/
theorem persD_far {L : Layout} {r : RegionName} {i : Nat} (ha : 2 ^ 256 ≤ L.addr r i) :
    (persD L false).has L r i = true := by
  have b1 := L.bounded "data"
  have b2 := L.bounded "vk"
  have h0 : noneD.has L r i = true := by rw [has_noneD, decide_eq_false (by omega)]; rfl
  simp only [persD, Bool.false_eq_true, ite_false, DSet.has_write_iff]
  simp only [Layout.addr] at ha
  exact .inr ⟨.inr ⟨h0, by omega⟩, by omega⟩

/-- Such an address keeps this for the interpreter: all its writes are in memory. -/
theorem dh_far {L : Layout} {cfg : QCfg} {prog : List QInstr} {ns : List String} {D : DSet}
    {r : RegionName} {i : Nat} (h : Fit L cfg prog) (hD : D.has L r i = true)
    (ha : 2 ^ 256 ≤ L.addr r i) : (Dh L cfg prog (S0q L cfg ns D) 0).has L r i = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have hsm := h.small
  simp only [Layout.addr] at ha
  simp only [Dh, S0q, Dq, DSet.has_write_iff, DSet.has_kill_iff, h.vk, h.sel, h.numer, h.stack,
    h.spow]
  exact .inr ⟨⟨.inr ⟨.inr ⟨.inr ⟨.inr ⟨.inr ⟨.inr ⟨hD, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
    by omega⟩, by omega⟩, by omega⟩, by omega⟩

/-! ### The block's lines -/

/-- The slots at the block's end. -/
abbrev Dend (L : Layout) (M : MainPlan) (ns : List String) : DSet :=
  (Dh L M.qCfg M.prog (S0q L M.qCfg ns (persD L false)) 0).write L "data"
    (dataIx (M.qCfg.dataAddr (qlen M.prog)) M.quotient.quotEval) 1

/-- **The block's lines are accepted**, from the cut's names and slots; at the end the names around
    the block are the last ones in scope. -/
theorem block_parts {L : Layout} {F : Fns} {m : MainMap} {M : MainPlan} {ns : List String}
    (h : Fit L M.qCfg M.prog) (hs : Start L M.qCfg M.prog ns (persD L false))
    (hQ : QuotFacts L m M) (hF : ∀ f ∈ M.qHelpers, F.lookup f.name = some (PFn.sig f).2) :
    ∃ xs K, Acc (qC L F) none (lb ns [] (persD L false))
      (toACodeL (qProloguePC M.qCfg (qlen M.prog) (M.quotient.inline.map .flush) ++
        [.pre qLoopTrivia (qLoopPC M.qCfg M.prog fun k => (M.quotient.native k).map .flush)] ++
        qEpiloguePC ++ qSuffixPC M.qCfg (qlen M.prog) (M.quotient.trash.map .flush)
          M.quotient.tails M.quotient.quotEval))
      (lb (xs ++ ns) K (Dend L M ns)) := by
  -- Strategy: the module docstring's step 1.
  have hwf := hQ.wf
  have hwf' := hwf
  simp only [Qvm.wf, Bool.and_eq_true, QCfg.ok, decide_eq_true_eq] at hwf'
  obtain ⟨⟨⟨⟨-, hy⟩, -⟩, -⟩, hw⟩ := hwf'
  have hP := hs.pre h
  have hnat := nat_ok h hwf hs hQ.map hQ.stack hF hQ.parts
  have hl := loop_ok h hwf _ hP hnat
  have hd := depth_le ((wfFrom_iff _ _ M.prog).mp hw).1 M.prog.length (Nat.le_refl _)
  have hend := ((wfFrom_iff _ _ M.prog).mp hw).2
  have hfin : absAt M.prog M.prog.length = QAbs.fin M.prog := by
    simp only [Bool.not_eq_true'] at hend
    have ho := off_end (prog := M.prog)
    cases e : absAt M.prog M.prog.length
    simp_all [QAbs.fin, qlen]
  rw [hfin] at hl hd
  have hin : ∀ x ∈ regs ++ ns, x ∈ inNames := fun x hx => by
    simp only [inNames, List.mem_cons, List.mem_append] at hx ⊢
    exact hx.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (hs.names x h)))
  have hA : Around (regs ++ ns) (Kq M.qCfg M.prog (QAbs.fin M.prog)) := by
    refine ⟨List.mem_append_right _ hs.hr, List.mem_append_left _ (by decide),
      List.mem_append_right _ hs.hvk, fun p hp => ?_⟩
    simp only [Kq, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Kq, regs, look_cons]
  obtain ⟨is, hi, hiw⟩ := hQ.parts.inline
  have hno : ∀ x ∈ ns1 ns, stepName x = false := fun x hx => by
    have : ∀ y ∈ inNames, stepName y = false := by decide
    refine this x (hin x ?_)
    simp only [ns1, regs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
    tauto
  have hinl := idents_ok (F := F) h hP hQ.map hs.around hF hno hQ.stack (hs.fresh1 (by decide))
    (hs.fresh1 (by decide)) is hiw
  rw [← hi] at hinl
  refine ⟨"linearization_expected_eval" :: regs, Kq M.qCfg M.prog (QAbs.fin M.prog), ?_⟩
  simp only [qProloguePC, toACodeL_append, toACodeL_prePC, toACodeL_flush]
  have hst := start_ok (F := F) h hs hy hQ.powers
  simp only [toACodeL_append] at hst
  refine Acc.append (Acc.append (Acc.append (Acc.append hst (Acc.append hinl (vmRegs_ok h hs)))
    (Acc.cons hl (Acc.nil (SLe.refl _ _)))) (Acc.weaken (epi_ok _) (gs_le h (Nat.zero_le _) hd)))
    (finish_ok h hP hQ.map hA hin hF hQ.parts)

/-! ### What the block leaves alone -/

/-- **A quiet statement keeps the value of `r` and a clean flag state** (`quiet_toACode`). -/
theorem Acc1.keep_r {C : Ctx} {ns : List String} {D D' : DSet} {v : U256} {x : PCode}
    (hq : Quiet x) (hr : "r" ∈ ns) (h : Acc1 C none (lb ns [] D) x.toACode (lb ns [] D')) :
    Acc1 C none ⟨ns, [("r", v)], D, true, []⟩ x.toACode ⟨ns, [("r", v)], D', true, []⟩ := by
  -- Strategy: the triple gives the result; its end state is clean by `check_clean` and knows `r`
  -- by `check_frame`.
  obtain ⟨q1, q2⟩ := quiet_toACode hq
  intro S hS
  have hc : S.clean = true := hS.fl.clean rfl
  obtain ⟨R, h1, h2, h3⟩ := h S ⟨hS.ns, fun _ _ h => by simp at h, hS.D, .of_bot rfl rfl⟩
  refine ⟨R, h1, h2, ?_⟩
  have hcl := (check_clean C _ none S R q1 hc h1).1
  have hfr := check_frame C _ none S R h1
  cases hn : R.nx with
  | none => trivial
  | some T =>
    rw [hn] at h3
    have hT : SLe C.L (lb ns [] D') T := h3
    refine ⟨hT.ns, fun y w hy => ?_, hT.D, .inl (hcl T hn)⟩
    have hy' : "r" = y ∧ v = w := by
      by_cases e : "r" = y
      · subst e; simpa [look_cons] using hy
      · simp [look, e] at hy
    obtain ⟨rfl, rfl⟩ := hy'
    rw [(hfr T hn).2 "r" q2 (by rw [hS.ns]; exact hr)]
    exact hS.K _ _ (by simp [look_cons])

/-! ### The section -/

/-- **S7: the check accepts the quotient block**, from the cut after the Lagrange section to the one
    with the selector sums.

    In words: for every layout `C.L` of a main block with the map `m`, and every record `M` whose
    quotient's part satisfies `QuotFacts`, every access of the block is to a word that the layout
    has and that was written before, every counted loop ends, and after the block the payload, the
    words of `data` and the selector sums are meaningful, `r` still holds the modulus, and no failed
    call is untested.

    Hypotheses: `h`, `hm`, the layout and the map of a main block; `hQ`, the facts of the plan
    (`QuotFacts.of_plan`); `hF`, the helpers that the generated lines call are in the helper table.

    What it does not say: which values the block computes.

    Used by `sectionsOk_plan` (`Midfall/Proofs/Coverage/Main.lean`). -/
theorem quot_ok {C : Ctx} {m : MainMap} (h : IsMain C.L m) (hm : m.ok = true) (M : MainPlan)
    (hQ : QuotFacts C.L m M) (hF : ∀ f ∈ M.qHelpers, C.F.lookup f.sig.1 = some f.sig.2) :
    Acc C none (cutS C.L (tNames M.transcript) false true)
      [(quotientBlockPC M.qCfg M.prog M.quotient).toACode]
      (cutS C.L (tNames M.transcript) true true) := by
  obtain ⟨L, F⟩ := C
  have hf := fit_main h hQ
  have hs := start_main h hm hf
  have hP := hs.pre hf
  obtain ⟨xs, K, hb⟩ := block_parts (F := F) hf hs hQ hF
  have hD : DLe L (persD L true) (Dend L M (tNames M.transcript)) := by
    refine persD_write h hm (fun r i hr => ?_) _ _ _ (.inl ⟨rfl, ?_⟩)
    · rcases persD_elim true hr with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨-, rfl, hi⟩ | hi
      · exact hasQ_data hf hP 0 i (by rw [hf.dat] at hi; exact hi)
      · exact hasQ_vk hf _ 0 i (by rw [hf.vk] at hi; exact hi)
      · exact hasQ_sel hf _ 0 i (by rw [hf.sel] at hi; exact hi)
      · exact dh_far hf (persD_far hi) hi
    · rw [hf.dat]; exact hQ.parts.quotEval.1
  have hq := quiet_block hQ.parts
  exact Acc.cons (Acc1.keep_r (D' := persD L true) hq hs.hr (Acc1.block_to
    (U := lb (tNames M.transcript) [] (persD L true)) xs hb rfl rfl rfl rfl
    (fun p hp => by simp at hp) hD)) (Acc.nil (SLe.refl _ _))

end Midfall.Proofs.Coverage
