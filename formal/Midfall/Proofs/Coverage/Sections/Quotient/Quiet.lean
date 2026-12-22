import Midfall.Proofs.Coverage.Sections.Quotient.Wf
import Midfall.Proofs.Coverage.Flags
import Midfall.Proofs.Coverage.Frame
import Midfall.Ir.Blocks.Quotient.Block

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Quiet: the quotient block leaves `r` and the flags

## Purpose
The triples of the interpreter and of the generated parts do not say that the value of `r` is still
known, nor that no failed call is untested. The cut after the block needs both. They follow from the
text alone: no line of the block declares or assigns `r`, and none makes a call that can fail. This
file says so, piece by piece. Layer: coverage (SPEC §3).

## Main definitions
* `Quiet`, `QuietL`: no line declares or assigns `r`, or makes a flag call.

## Main statements
* `quiet_toACode`: what `Quiet` gives: `noFlag`, and `r` is not in `assigns`.
* `quiet_loop`: **the interpreter's loop is quiet** when its native bodies are.
* `quiet_perm`, `quiet_lookup`, `quiet_ident`, `quiet_trash`: the generated parts.

## Proof strategy
`Quiet` is defined on the decorated code by recursion, with a loop's and a switch's bodies for every
index, so `simp` with the builders' definitions decides it. The emitter's names are not literals:
that they are not `r` comes from `StepsWf` (every one is a `stepName`).

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Proofs/Coverage/Frame.lean` (`checkL_frame`), `Flags.lean` (`Acc.clean`), which use the two
facts.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open Midfall.Ir Midfall.Ir.Qvm

/-! ### Quiet code -/

mutual
/-- **A statement that leaves `r` and the flags alone**: it does not declare or assign `r`, it is no
    flag call, and so are the statements inside it, for every iteration and every case. The
    statements that the quotient block does not have count as not quiet. -/
def Quiet : PCode → Prop
  | .letE x _ | .assign x _ => x ≠ "r"
  | .store .. | .pop _ | .revert0 => True
  | .block b | .ifNZ _ b _ => QuietL b
  | .forN _ i _ p b _ => QuietL i ∧ (∀ j, QuietL (p j)) ∧ ∀ j, QuietL (b j)
  | .call _ rs _ _ inst => "r" ∉ rs ∧ noFlagL inst = true
  | .switch _ _ _ arm _ => ∀ j, QuietL (arm j)
  | .pre _ c | .post _ _ c | .brkRhs c | .flush c | .after c _ => Quiet c
  | _ => False
/-- `Quiet` of every statement of a list. -/
def QuietL : List PCode → Prop
  | [] => True
  | c :: cs => Quiet c ∧ QuietL cs
end

mutual
/-- **What quiet code gives**: it has no flag call and does not assign `r`. -/
theorem quiet_toACode : ∀ {c : PCode}, Quiet c → c.toACode.noFlag = true ∧ "r" ∉ c.toACode.assigns
  | .letE x _, h | .assign x _, h => by
      simp only [Quiet] at h; exact ⟨rfl, by simpa [PCode.toACode, ACode.assigns] using Ne.symm h⟩
  | .store .., _ | .pop _, _ | .revert0, _ => by
      simp [PCode.toACode, ACode.noFlag, ACode.assigns]
  | .block b, h | .ifNZ _ b _, h => by
      simp only [Quiet] at h; exact quietL_toACodeL h
  | .forN n i _ p b _, h => by
      simp only [Quiet] at h
      have h1 := quietL_toACodeL h.1
      have h2 := fun j => quietL_toACodeL (h.2.1 j)
      have h3 := fun j => quietL_toACodeL (h.2.2 j)
      simp [PCode.toACode, ACode.noFlag, ACode.assigns, h1, h2, h3]
  | .call _ rs _ _ inst, h => by simp only [Quiet] at h; exact ⟨h.2, h.1⟩
  | .switch _ _ _ arm _, h => by
      simp only [Quiet] at h
      have h1 := fun j => quietL_toACodeL (h j)
      simp [PCode.toACode, ACode.noFlag, ACode.assigns, h1]
  | .pre _ c, h | .post _ _ c, h | .brkRhs c, h | .flush c, h | .after c _, h => by
      simp only [Quiet] at h; exact quiet_toACode (c := c) h
/-- The same for a list. -/
theorem quietL_toACodeL : ∀ {cs : List PCode}, QuietL cs →
    noFlagL (toACodeL cs) = true ∧ "r" ∉ assignsL (toACodeL cs)
  | [], _ => by simp [toACodeL, noFlagL, assignsL]
  | c :: cs, h => by
      simp only [QuietL] at h
      have h1 := quiet_toACode h.1
      have h2 := quietL_toACodeL h.2
      simp [toACodeL, noFlagL, assignsL, h1, h2]
end

/-- A list is quiet when its statements are. -/
theorem quietL_iff : ∀ {cs : List PCode}, QuietL cs ↔ ∀ c ∈ cs, Quiet c
  | [] => by simp [QuietL]
  | c :: cs => by simp [QuietL, quietL_iff (cs := cs)]

/-- `QuietL` of a concatenation. -/
@[simp] theorem quietL_append {a b : List PCode} : QuietL (a ++ b) ↔ QuietL a ∧ QuietL b := by
  simp only [quietL_iff, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- `QuietL` of a list made by a function. -/
@[simp] theorem quietL_map {α : Type} {f : α → PCode} {l : List α} :
    QuietL (l.map f) ↔ ∀ a ∈ l, Quiet (f a) := by simp [quietL_iff]

/-- `QuietL` of groups. -/
@[simp] theorem quietL_flatMap {α : Type} {f : α → List PCode} {l : List α} :
    QuietL (l.flatMap f) ↔ ∀ a ∈ l, QuietL (f a) := by
  simp only [quietL_iff, List.mem_flatMap]
  exact ⟨fun h a ha c hc => h c ⟨a, ha, hc⟩, fun h c ⟨a, ha, hc⟩ => h a ha c hc⟩

/-- Comment lines do not matter. -/
@[simp] theorem quietL_prePC {t : List Trivia} {b : List PCode} :
    QuietL (prePC t b) ↔ QuietL b := by
  cases b <;> simp [prePC, QuietL, Quiet]

/-! ### The interpreter -/

section
variable (cfg : QCfg) (len : Nat) (ro : Rom)

/-- The spill. -/
@[simp] theorem quiet_spill (d : Nat) : Quiet (spillPC d) := by simp [spillPC, Quiet, QuietL]

/-- A counted loop is quiet when its counter is not `r` and its body is quiet. -/
@[simp] theorem quiet_cloop {n : Nat} {i : String} {e : PExpr} {b : Nat → List PCode} :
    Quiet (cloopPC n i e b) ↔ i ≠ "r" ∧ ∀ j, QuietL (b j) := by
  simp [cloopPC, Quiet, QuietL]

/-- The read of a record is quiet when no field is called `r`. -/
@[simp] theorem quiet_recRead {k : Nat} {fs : List (String × Fld)} {e : PExpr} :
    QuietL (recReadPC cfg ro k fs e) ↔ ∀ f ∈ fs, f.1 ≠ "r" := by
  simp [recReadPC, Quiet, QuietL]

/-- The arm of `modarith7`. -/
theorem quiet_ma7 (o d : Nat) (m : MA7) : QuietL (modarith7PC cfg len ro o d m) := by
  simp [modarith7PC, ma7PrePC, ma7GroupsPC, ma7PostPC, linGroupPC, rowGroupPC, pairGroupPC,
    memGroupPC, prodGroupPC, term3PC, rowHeadPC, prodReadPC, accAddPC, accToPC, advPC, QuietL,
    Quiet]

/-- **Every arm is quiet** when the native bodies are. -/
theorem quiet_arm {nb : NK → List PCode} (hnb : ∀ n, (∀ k, n = .ident k → k < cfg.nident) →
    QuietL (nb n)) (a : QAbs) (i : QInstr) (o : Nat) : QuietL (qArmPC cfg len ro nb a i o) := by
  have h1 := hnb .perm (by simp)
  have h2 := hnb .lookup (by simp)
  have h3 : ∀ j, QuietL (if j < cfg.nident then nb (.ident j) else [.revert0]) := by
    intro j; split
    · next h => exact hnb _ fun k e => by cases e; exact h
    · simp [QuietL, Quiet]
  unfold qArmPC
  split <;> first
    | exact quiet_ma7 ..
    | simp [pushMemU16PC, popPC, negPC, pushConstU8PC, constU8PC, memU16PC, ptrPC, foldSelectorPC,
        nativePermPC, nativeLookupPC, nativeIdentPC, natResetPC, addConstMemPC, addProdPC, runPC,
        runItemPC, lin7PC, lin7PrePC, lin7LoopPC, term3PC, accAddPC, accToPC, advPC, QuietL, Quiet,
        h1, h2, h3]

/-- **The interpreter's loop is quiet** when the native bodies are. -/
theorem quiet_loop (prog : List QInstr) {nb : NK → List PCode}
    (hnb : ∀ n, (∀ k, n = .ident k → k < cfg.nident) → QuietL (nb n)) :
    Quiet (qLoopPC cfg prog nb) := by
  simp only [qLoopPC, Quiet, QuietL, true_and, forall_const]
  intro j
  simp [iterPC, fetchPC, advPC, QuietL, Quiet, quiet_arm _ _ _ hnb]

end

/-! ### The generated parts -/

section
variable {R : Room} {hs : List PFn} (m : MainMap)

/-- The two bodies of `q_pow5` have no flag call. -/
theorem pow5_noFlag (F : Folding) : noFlagL (toACodeL (F.pow5PF m).body) = true := by
  cases F <;> rfl

/-- A step is quiet when its name is not `r`; `h` is the definition of `q_pow5`. -/
theorem quiet_step {D : Nat} {h : PFn} (hh : noFlagL (toACodeL h.body) = true) {s : QStep} :
    Quiet (s.toPCode D h) ↔ s.dst ≠ "r" := by
  cases s with
  | limb7 w x a0 a1 a2 a3 a4 a5 a6 =>
    simp only [QStep.toPCode, QStep.dst, Quiet, List.mem_singleton]
    exact ⟨fun h e => h.1 e.symm, fun h => ⟨fun e => h e.symm, by cases w <;> rfl⟩⟩
  | pow5 x a =>
    simp only [QStep.toPCode, QStep.dst, Quiet, List.mem_singleton]
    exact ⟨fun h e => h.1 e.symm, fun h => ⟨fun e => h e.symm, hh⟩⟩
  | _ => simp [QStep.toPCode, QStep.dst, Quiet]

/-- A name of the emitter is not `r`. -/
theorem ne_r {x : String} (h : stepName x = true) : x ≠ "r" := by
  rintro rfl; exact absurd h (by decide)

/-- Accepted steps are quiet. -/
theorem quiet_steps {b : List String} {ss : List QStep} (h : StepsWf R hs b ss) (D : Nat)
    (F : Folding) : QuietL (ss.map (QStep.toPCode D (F.pow5PF m))) :=
  quietL_map.mpr fun _ hs => (quiet_step (pow5_noFlag m F)).mpr
    (ne_r (h.names _ (List.mem_map_of_mem hs)))

/-- The fold into the accumulator. -/
@[simp] theorem quiet_mainFold (v : PExpr) : QuietL (mainFoldPC m v) := by
  simp [mainFoldPC, advancePC, QuietL, Quiet]

/-- The fold of an identity, for both ways to add up. -/
@[simp] theorem quiet_familyFold (F : Folding) (s : FoldSite) (v : String) :
    QuietL (familyFoldPC m F s v) := by
  cases F
  · exact quiet_mainFold m _
  · simp [familyFoldPC, QuietL, Quiet]

/-- The fold of a native body. -/
@[simp] theorem quiet_fold (P : NativePlan) (s : FoldSite) (v : String) : QuietL (foldPC P s v) :=
  quiet_familyFold _ _ _ _

/-- **An identity is quiet.** -/
theorem quiet_ident {cfg : QCfg} {prog : List QInstr} {i : QIdent}
    (h : IdentWf cfg prog hs i) : QuietL (identPC m i) := by
  have := quiet_steps m h.steps m.dataBase .horner
  simp only [Folding.pow5PF] at this
  unfold identPC identEvalPC
  cases i.target <;> simp only [QuietL, Quiet, quietL_append, this, quiet_mainFold, true_and]
  simp only [selFoldPC, advancePC, QuietL, Quiet, quietL_append]
  split <;> simp [QuietL, Quiet]

/-- **The trash block is quiet.** -/
theorem quiet_trash (F : Folding) {tau : Nat} {ts : List QTrash} (h : ∀ t ∈ ts, TrashWf R hs t) :
    Quiet (trashPC m F tau ts) := by
  simp only [trashPC, Quiet, QuietL, quietL_map]
  refine ⟨by decide, fun t ht => ?_⟩
  simp [trashTermPC, Quiet, QuietL, -quietL_map, quiet_steps m (h t ht).steps]

/-- A table's copy is quiet when its counter's names are not `r`. -/
theorem quiet_copyRuns {d k0 : Nat} {dst pfx : String} (h1 : pfx ++ "_i" ≠ "r")
    (h2 : pfx ++ "_dst_off" ≠ "r") (h3 : pfx ++ "_src_off" ≠ "r") : ∀ (fuel k : Nat)
    (es : List CopyEntry), QuietL (copyRunsPC d dst k0 pfx fuel k es)
  | 0, _, _ => by simp [copyRunsPC, QuietL]
  | _ + 1, _, [] => by simp [copyRunsPC, QuietL]
  | fuel + 1, k, e :: es => by
      have ih := quiet_copyRuns (d := d) (k0 := k0) (dst := dst) h1 h2 h3 fuel
      unfold copyRunsPC
      split
      · next a b _ _ =>
        have hc : ∀ (k' n a s : Nat), Quiet (copyRunPC d dst k0 k' pfx a s n) := by
          intro k' n a s; simp [QuietL, Quiet, copyRunPC, h1, h2, h3]
        dsimp only
        generalize (if a < b then runLength (b - a) a (e :: es) else 1) = n
        split <;> simp only [QuietL, Quiet, ih, hc, and_self]
      · simp [QuietL, Quiet, ih]

/-- **The permutation body is quiet.** -/
theorem quiet_perm (P : NativePlan) (p : PermPlan) : QuietL (permBodyPC P p) := by
  unfold permBodyPC
  split
  · exact trivial
  · have t : QuietL (permTablesPC P p) := by
      simp only [permTablesPC, quietL_append]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
        exact quiet_copyRuns (by decide) (by decide) (by decide) _ _ _
    have c : QuietL (permContPC P p) := by
      unfold permContPC; split
      · exact trivial
      · simp [QuietL, Quiet]
    simp [QuietL, Quiet, t, c, permHeadPC, permBoundaryPC, permSetsPC, permColPC]

/-- The lines of a well-formed list of names are quiet; so are those after the first `k`. -/
theorem quiet_names {N : String → EvalWord → Prop} {b : List String} {n : Names}
    (h : NamesWf R N b n) (P : NativePlan) (k : Nat) :
    QuietL (P.steps (n.lines.drop k)) :=
  quietL_map.mpr fun _ hs => (quiet_step (pow5_noFlag _ P.fold)).mpr
    (ne_r (h.wf.names _ (List.mem_map_of_mem (List.mem_of_mem_drop hs))))

section
variable {N : String → EvalWord → Prop} (H : NamesFit R N) (P : NativePlan)
include H

/-- The lines of a compressed list. -/
theorem lk_compress {es : List NExpr} (he : ∀ e ∈ es, e.All fun k i rot w => N (colVar k i rot) w)
    {n : Names} (hn : NamesWf R N ["q_lookup_theta"] n) :
    Gave R N ["q_lookup_theta"] n (compress P.pow5 "q_lookup_theta" es none n) :=
  compress_wf H (by decide) _ (by simp) es hn (by simp) fun e h => eval_words _ (he e h)

/-- The inputs of a chunk, one by one. -/
theorem quiet_inputList : ∀ (es : List (List NExpr)) (i : Nat) (n : Names),
    (∀ f ∈ es, ∀ e ∈ f, e.All fun k i rot w => N (colVar k i rot) w) →
    NamesWf R N ["q_lookup_theta"] n → QuietL (inputListPC P i es n)
  | [], _, _, _, _ => trivial
  | f :: es, i, n, he, hn => by
      have g := (lk_compress H P (he f List.mem_cons_self) hn).next
      simp only [inputListPC, quietL_append, QuietL, Quiet, true_and]
      exact ⟨quiet_names g P _, quiet_inputList es _ _
        (fun f' h => he f' (List.mem_cons_of_mem _ h)) g⟩

/-- The table of a chunk's inputs. -/
theorem quiet_inputs {es : List (List NExpr)}
    (he : ∀ f ∈ es, ∀ e ∈ f, e.All fun k i rot w => N (colVar k i rot) w) :
    QuietL (inputsPC P es) := by
  unfold inputsPC
  split
  · have h1 : ∀ e ∈ (es.headD []).dropLast, e.All fun k i rot w => N (colVar k i rot) w := by
      intro e h
      cases es with
      | nil => simp at h
      | cons f es => exact he f List.mem_cons_self e (List.dropLast_subset _ h)
    have g := lk_compress H P h1 (NamesWf.empty _)
    have g' := (fresh_wf H (by decide) g.next (.mul · (.nm _) "q_lookup_theta") (fun _ => rfl)
      (fun _ y hy => by
        simp only [QStep.reads, QArg.reads, List.mem_append, List.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact g.live
        · exact .inl (by simp)) (by simp) (by simp [QStep.helper])).next
    simp only [sharedPrefixPC, quietL_append, Names.code]
    exact ⟨quiet_names g' P 0, by simp [QuietL, Quiet]⟩
  · exact quiet_inputList H P es 0 {} he (NamesWf.empty _)

/-- One chunk. -/
theorem quiet_chunk {M : Nat} (j : Nat) {es : List (List NExpr)} {w : EvalWord}
    (he : ∀ f ∈ es, ∀ e ∈ f, e.All fun k i rot w => N (colVar k i rot) w) :
    Quiet (lkChunkPC P M es w j) := by
  simp only [lkChunkPC, Quiet, quietL_append, quiet_fold, and_true]
  split
  · simp [QuietL, Quiet]
  · next f =>
    have g := (lk_compress H P (he f List.mem_cons_self) (NamesWf.empty _)).next
    simp only [quietL_append, Names.code]
    exact ⟨quiet_names g P 0, by simp [QuietL, Quiet]⟩
  · simp only [quietL_append]
    refine ⟨⟨quiet_inputs H P he, ?_⟩, by simp [QuietL, Quiet]⟩
    simp [productsPC, QuietL, Quiet]

/-- The accumulator's step. -/
theorem quiet_acc {l : LookupPlan}
    (hs : l.selector.All fun k i rot w => N (colVar k i rot) w)
    (ht : ∀ e ∈ l.table, e.All fun k i rot w => N (colVar k i rot) w) : Quiet (lkAccPC P l) := by
  have g1 := (emit_wf H (b := ["q_lookup_theta"]) (by decide) _ (NamesWf.empty _)
    (eval_words P.pow5 hs)).next
  have g2 := (lk_compress H P ht g1).next
  simp only [lkAccPC, Quiet, quietL_append, quiet_fold, and_true, Names.code]
  refine ⟨⟨?_, quiet_names g2 P 0⟩, by simp [QuietL, Quiet]⟩
  cases l.hs <;> simp [QuietL, Quiet]

end

/-- **The lookup body is quiet.** -/
theorem quiet_lookup (P : NativePlan) {ls : List LookupPlan} (h : LookupsWf R ls) :
    QuietL (lookupBodyPC P ls) := by
  obtain ⟨N, H, he⟩ := h.exprs
  unfold lookupBodyPC
  split
  · exact trivial
  · simp only [QuietL, Quiet, quietL_append, quietL_map, and_true, lookupPC]
    refine ⟨by simp [lookupHeadPC, QuietL, Quiet], fun l hl => ⟨⟨?_, fun c hc => ?_⟩, ?_⟩⟩
    · simp [lkBoundaryPC, QuietL, Quiet]
    · refine quiet_chunk H P _ fun f hf e hme => he l hl e ?_
      have hc' := (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hc)).1
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatten.mpr ⟨f, List.mem_flatten.mpr ⟨_, hc', hf⟩, hme⟩))
    · exact quiet_acc H P (he l hl _ List.mem_cons_self) fun e h =>
        he l hl e (List.mem_cons_of_mem _ (List.mem_append_left _ h))

end

end Midfall.Proofs.Coverage.Qvm
