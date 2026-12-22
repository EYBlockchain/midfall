import Midfall.Proofs.Coverage.Sections.Quotient.Quiet
import Midfall.Proofs.Coverage.Sections.Quotient.Start
import Midfall.Proofs.Coverage.Sections.Quotient.Perm
import Midfall.Proofs.Coverage.Sections.Quotient.Lookup

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Finish: the native bodies, and the end of the block

## Purpose
The two parts of the quotient block that remain: the hypothesis `NatAcc` of the interpreter's
theorem, that the check accepts the generated body of every native instruction; and what follows the
loop: the trash arguments, the buckets' last powers, the stored value. Layer: coverage (SPEC §3).

## Main definitions
* `inNames`: every name that can be in scope where generated code stands.

## Main statements
* `nat_ok`: **the native bodies are accepted** (`NatAcc`).
* `tails_ok`, `expected_ok`: the buckets' last powers; the stored value.
* `finish_ok`: **what follows the loop is accepted.**
* `quiet_block`: the whole block leaves `r` and the flags alone.

## Proof strategy
Each native body starts and ends in a state `GS … 0` whose names are the registers' and those
around the block (`NB`). None of them is a name that generated code declares: decided on the list
`inNames`.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Ir/Blocks/Quotient/Tail.lean`; template `QuotientNumeratorBlock.yul` lines 1193-1228.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-- **Every name that can be in scope where generated code stands**: the registers, the opcode and
    the identity's number, and the names around the block. -/
def inNames : List String := "q_native_idx" :: "q_op" :: (regs ++ outNames)

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {ns : List String} {D : DSet}
  {m : MainMap} {hs : List PFn} {q : QParts}

/-! ### The native bodies -/

/-- The names around a native body. -/
theorem nat_names (hs : Start L cfg prog ns D) (n : NK) :
    ∀ x ∈ natNs n ++ (regs ++ ns), x ∈ inNames := by
  intro x hx
  simp only [inNames, List.mem_cons, List.mem_append] at hx ⊢
  rcases hx with hx | hx | hx
  · cases n <;> simp [natNs] at hx <;> tauto
  · exact .inr (.inr (.inl hx))
  · exact .inr (.inr (.inr (hs.names x hx)))

/-- The known values around a native body are those of names in scope, given once. -/
theorem nat_around (hs : Start L cfg prog ns D) (n : NK) (off : Nat) :
    Around .horner (NB L cfg prog (S0q L cfg ns D) n off).ns
      (NB L cfg prog (S0q L cfg ns D) n off).K := by
  refine ⟨?_, fun _ => ?_, fun p hp => ?_⟩
  · exact List.mem_append_right _ (List.mem_append_right _ hs.hr)
  · exact List.mem_append_right _ (List.mem_append_left _ (by decide))
  · cases n <;>
      simp only [NB, natK, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hp <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [NB, natNs, natK, regs, look_cons]

/-- **The native bodies are accepted**: the hypothesis `NatAcc` of the interpreter's theorem. -/
theorem nat_ok (h : Fit L cfg prog) (hwf : Qvm.wf cfg prog = true) (hs' : Start L cfg prog ns D)
    (hm : MapFits cfg prog m) (hst : 0 < cfg.nstack)
    (hF : ∀ f ∈ hs, F.lookup f.name = some (PFn.sig f).2) (hq : PartsWf cfg prog m hs q) :
    NatAcc L cfg prog (S0q L cfg ns D) F (fun k => (q.native k).map .flush) := by
  -- Strategy: one case per kind of body; the scope's names are in `inNames`, hence are none of the
  -- body's.
  intro j hj n hn
  dsimp only
  rw [toACodeL_flush]
  have hP := hs'.pre h
  have hin := nat_names hs' n
  have hA := nat_around hs' n (absAt prog (j + 1)).off
  have hfr : ∀ x, x ∉ inNames → x ∉ natNs n ++ (regs ++ ns) := fun x hx hc => hx (hin x hc)
  have hno : ∀ x ∈ natNs n ++ (regs ++ ns), stepName x = false := fun x hx => by
    have : ∀ y ∈ inNames, stepName y = false := by decide
    exact this x (hin x hx)
  cases n with
  | perm =>
    rcases hq.perm with e | ⟨P, p, rfl, hG, hN, hp, e'⟩
    · rw [e]; exact Acc.nil (SLe.refl _ _)
    · rw [e']
      have E := Env.of_fit h hP hm
      rw [← hG] at E hA
      exact perm_ok E hA (fun x hx => hfr x ((by decide : ∀ x ∈ permNames, x ∉ inNames) x hx)) hN hp
        (hG ▸ Folding.has_horner _)
  | lookup =>
    obtain ⟨P, ls, rfl, hG, hN, hl, e', hc⟩ := hq.lookup
    rw [e']
    have E := Env.of_fit h hP hm
    rw [← hG] at E hA
    exact lookup_ok E hA hno (fun x hx => hfr x
      ((by decide : ∀ x ∈ lookupNames, x ∉ inNames) x hx)) hN hl
      (fun _ _ => hG ▸ Folding.has_horner _) fun h5 => by rw [hG]; exact hF _ (hc h5)
  | ident k =>
    have hk : k < cfg.nident := by
      simp only [Qvm.wf, Bool.and_eq_true] at hwf
      have := ((wfFrom_iff cfg _ prog).mp hwf.2).1 j hj
      rw [hn] at this
      simp only [wfStep, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    obtain ⟨i, e, hi⟩ := hq.ident k hk
    rw [e]
    exact ident_ok h hP hm hA hF hno hst (hfr _ (by decide)) (hfr _ (by decide)) hi

/-! ### After the loop -/

/-- **The buckets' last powers are accepted**, and keep the state. -/
theorem tails_ok {S0 : SState} {K : List (String × U256)} {ns : List String} (h : Fit L cfg prog)
    (hP : QPre L cfg S0) (hm : MapFits cfg prog m) (hS : Around .horner ns K)
    (hx : "q_sel_ptr" ∉ ns) :
    ∀ ts : List SelTail, (∀ t ∈ ts, t.sel < cfg.nsel ∧ 1 ≤ t.pow ∧ t.pow < cfg.npow) →
      Acc (qC L F) none (GS L (room cfg prog) (Xq L cfg prog S0) ns K 0)
        (toACodeL (qTailsPC cfg (qlen prog) ts)) (GS L (room cfg prog) (Xq L cfg prog S0) ns K 0)
  | [], _ => Acc.nil (SLe.refl _ _)
  | t :: ts, ht => by
      obtain ⟨h1, h2, h3⟩ := ht t List.mem_cons_self
      have hS' := hS.known hx (BitVec.ofNat 256 (m.sel + 32 * t.sel))
      have hl : look (("q_sel_ptr", BitVec.ofNat 256 (m.sel + 32 * t.sel)) :: K) "q_sel_ptr" =
          some (BitVec.ofNat 256 (m.sel + 32 * t.sel)) := by simp [look_cons]
      refine Acc.cons (Acc1.block_gs (Env.of_fit h hP hm) hS (xs := ["q_sel_ptr"])
        (Nat.zero_le _) (Nat.le_refl 0) (fun p hp => (hS'.keys p (List.mem_cons_of_mem _ hp)).2)
        (Acc.cons (Acc1.letE_known rfl ?_ hx (h.varFree (by decide)))
          (Acc.cons (sel_store h hm h1 List.mem_cons_self hl ?_) (Acc.nil (SLe.refl _ _)))))
        (tails_ok h hP hm hS hx ts fun u hu => ht u (List.mem_cons_of_mem _ hu))
      · simp only [selPE, PExpr.toAExpr, stat_add, hm.sel]
      · have a := sel_ok (S0 := S0) (d := 0) h hm h1 (List.mem_cons_self (l := ns)) hl
        have b := spow_ok (S0 := S0) (d := 0) (ns := "q_sel_ptr" :: ns)
          (K := ("q_sel_ptr", BitVec.ofNat 256 (m.sel + 32 * t.sel)) :: K) h hP hm h2 h3
        rw [hm.spow] at b
        exact ok_op3 a b (ok_var hS'.hr)

/-- `pop(x)` for a name in scope keeps the state. -/
theorem popName_ok {C : Ctx} {fs : Option (List String)} {S : SState} {x : String} (hx : x ∈ S.ns) :
    Acc1 C fs S (.pop (.var x)) S :=
  Acc1.of_check ⟨⟨some S, none⟩, by simp only [ACode.check, ok_var hx, ite_true], rfl,
    SLe.refl _ _⟩

/-- **The stored value is accepted**: minus the accumulator goes to its word of `data`. -/
theorem expected_ok {S0 : SState} {K : List (String × U256)} {ns : List String} {qe : Nat}
    (h : Fit L cfg prog)
    (hP : QPre L cfg S0) (hm : MapFits cfg prog m) (hS : Around .horner ns K)
    (hx : "linearization_expected_eval" ∉ ns) (hq : DataAt (room cfg prog) qe) :
    Acc (qC L F) none (GS L (room cfg prog) (Xq L cfg prog S0) ns K 0)
      (toACodeL (qExpectedPC cfg (qlen prog) qe))
      (lb ("linearization_expected_eval" :: ns) K ((Dh L cfg prog S0 0).write L "data"
        (dataIx (cfg.dataAddr (qlen prog)) qe) 1)) := by
  have hS' := hS.cons "linearization_expected_eval"
  refine Acc.cons (Acc1.letE_new hS ?_ hx (h.varFree (by decide)))
    (Acc.cons (Acc1.store_to rfl ?_ ?_ ?_ h.isRom.1 (DLe.refl _ _))
      (Acc.cons (popName_ok (hS'.hy rfl)) (Acc.nil (SLe.refl _ _))))
  · have := numer_ok (ns := ns) (K := K) (d := 0) (Env.of_fit h hP hm)
    rw [hm.numer] at this
    exact ok_op3 rfl (ok_op2 (ok_var hS.hr) this) (ok_var hS.hr)
  · rw [Layout.addr, h.dat]; exact congrArg (fun n => some (BitVec.ofNat 256 n)) hq.2.symm
  · exact ok_var List.mem_cons_self
  · rw [h.dat]; exact hq.1

/-- **What follows the loop is accepted**, in the scope of the registers. -/
theorem finish_ok {S0 : SState} {K : List (String × U256)} {ns : List String} (h : Fit L cfg prog)
    (hP : QPre L cfg S0) (hm : MapFits cfg prog m) (hS : Around .horner ns K)
    (hin : ∀ x ∈ ns, x ∈ inNames) (hF : ∀ f ∈ hs, F.lookup f.name = some (PFn.sig f).2)
    (hq : PartsWf cfg prog m hs q) :
    Acc (qC L F) none (GS L (room cfg prog) (Xq L cfg prog S0) ns K 0)
      (toACodeL (qSuffixPC cfg (qlen prog) (q.trash.map .flush) q.tails q.quotEval))
      (lb ("linearization_expected_eval" :: ns) K ((Dh L cfg prog S0 0).write L "data"
        (dataIx (cfg.dataAddr (qlen prog)) q.quotEval) 1)) := by
  have hfr : ∀ x, x ∉ inNames → x ∉ ns := fun x hx hc => hx (hin x hc)
  have hno : ∀ x ∈ ns, stepName x = false := fun x hx => by
    have : ∀ y ∈ inNames, stepName y = false := by decide
    exact this x (hin x hx)
  have he := expected_ok (F := F) h hP hm hS (hfr _ (by decide)) hq.quotEval
  rw [qSuffixPC, toACodeL_prePC, toACodeL_append, toACodeL_flush]
  refine Acc.append (T1 := GS L (room cfg prog) (Xq L cfg prog S0) ns K 0) ?_ ?_
  · rcases hq.trash with e | ⟨tau, ts, e, htau, ht⟩
    · rw [e]; exact Acc.nil (SLe.refl _ _)
    · rw [e]
      exact Acc.cons (trash_ok (Env.of_fit h hP hm) hS (Helps.of_horner hF) hno (Nat.zero_le _)
        (fun x hx => hfr x ((by decide : ∀ x ∈ trashNames, x ∉ inNames) x hx)) htau ht
        fun _ _ => Folding.has_horner _) (Acc.nil (SLe.refl _ _))
  · unfold qFinishPC
    split
    · exact he
    · rw [toACodeL_prePC, toACodeL_append]
      exact Acc.append (tails_ok h hP hm hS (hfr _ (by decide)) _ hq.tails) he

/-! ### Quiet -/

/-- **The whole block leaves `r` and the flags alone.** -/
theorem quiet_block (hq : PartsWf cfg prog m hs q) : Quiet (quotientBlockPC cfg prog q) := by
  -- Strategy: the generated parts first, one record after the other; then the fixed lines of the
  -- block, by computation.
  have fl : ∀ {b : List PCode}, QuietL b → QuietL (b.map .flush) := fun {b} h =>
    quietL_map.mpr fun c hc => by simpa only [Quiet] using quietL_iff.mp h c hc
  have hi : QuietL q.inline := by
    obtain ⟨is, e, hi⟩ := hq.inline
    rw [e]; exact quietL_flatMap.mpr fun i hi' => quiet_ident m (hi i hi')
  have hn : ∀ n, (∀ k, n = .ident k → k < cfg.nident) → QuietL (q.native n) := by
    intro n hk
    cases n with
    | perm =>
      rcases hq.perm with e | ⟨P, p, -, -, -, -, e⟩ <;> rw [e]
      · trivial
      · exact quiet_perm P p
    | lookup =>
      obtain ⟨P, ls, -, -, -, hl, e, -⟩ := hq.lookup
      rw [e]; exact quiet_lookup P hl
    | ident k =>
      obtain ⟨i, e, hi⟩ := hq.ident k (hk k rfl)
      rw [e]; exact quiet_ident m hi
  have ht : QuietL q.trash := by
    rcases hq.trash with e | ⟨tau, ts, e, -, ht⟩ <;> rw [e]
    · trivial
    · exact ⟨quiet_trash m _ ht, trivial⟩
  have hb : QuietL (qBucketsPC cfg (qlen prog)) := by
    unfold qBucketsPC; split <;> simp [QuietL, Quiet]
  have hp : QuietL (qPowersPC cfg (qlen prog)) := by
    unfold qPowersPC; split <;> simp [QuietL, Quiet]
  have hf : QuietL (qFinishPC cfg (qlen prog) q.tails q.quotEval) := by
    unfold qFinishPC; split <;> simp [qTailsPC, qExpectedPC, QuietL, Quiet]
  have hl := quiet_loop cfg prog (nb := fun k => (q.native k).map .flush) fun n hk => fl (hn n hk)
  simp only [quotientBlockPC, Quiet, quietL_append, QuietL, qProloguePC, qSuffixPC, quietL_prePC,
    hb, hp, hf, hl, fl hi, fl ht, true_and, and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [qRegsPC, qVmRegsPC, qEpiloguePC, QuietL, Quiet]

end

end Midfall.Proofs.Coverage.Qvm
