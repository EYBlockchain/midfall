import Midfall.Proofs.Coverage.Sections.Quotient.Frame
import Midfall.Proofs.Coverage.Helpers
import Midfall.Gen.Plan.Quotient.Gate

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Steps: the identities computed by steps are accepted

## Purpose
The gates, the lookups' expressions and the trash arguments are lists of steps (`QStep`): one line
`let x := …` each. This file proves that the check accepts such a list, and the trash block, for
both ways to add the identities up. Layer: coverage (SPEC §3).

## Main definitions
* `stepName`: the names the emitter gives, `varN` and the columns' names.
* `StepsWf`: **what a list of steps must satisfy**: every line declares a new name of this kind,
  reads names that are declared, loads data words, and calls helpers of a given list.
* `TrashWf`: the same for a trash argument.
* `Helps F m G hs`: the table of functions has the helpers `hs`, as the fold `G` defines them.

## Main statements
* `Acc1.call_new`: a call of a helper that touches no memory.
* `steps_ok`: the steps are accepted.
* `trash_ok`: **the trash block is accepted**, and keeps the state.

## Proof strategy
Induction on the list. The names in scope outside are none of the emitter's (`stepName`), so a new
name is fresh as soon as it is new among the steps' own names.

## Assumptions
As in `Frame.lean`. That the planner's trash arguments satisfy `TrashWf`: `Plan.lean`.

## Not covered
The gates: `Gates.lean`.
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Ir/Blocks/Quotient/Steps.lean`; Rust `src/lowering/quotient_numerator/yul_emit.rs`
818-1160, `src/lowering/quotient.rs` 1762-1806; PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-! ### Calls of helpers without memory -/

/-- **`let x := f(args)`** for a helper `f` with one result, whose body the check accepts from a
    state in which nothing is known of the parameters, and which keeps the slots `D`. The new name
    is in scope, and nothing is known of its value. -/
theorem Acc1.call_new {C : Ctx} {G : Folding} {fs : Option (List String)} {ns : List String}
    {K : List (String × U256)} {D : DSet} {x z f : String} {sig : FnSig} {args : List AExpr}
    {inst : List ACode} {xs : List String} (hS : Around G ns K) (hF : C.F.lookup f = some sig)
    (hz : sig.rets = [z]) (ha : ∀ a ∈ args, a.ok C.L (lb ns K D) = true)
    (hl : args.length = sig.params.length) (hnd : (sig.params ++ [z]).Nodup)
    (hfree : ∀ y ∈ sig.params ++ [z], C.L.varFree y = true) (hx : x ∉ ns)
    (hxf : C.L.varFree x = true) (hbody : sig.body = emitL inst)
    (hb : Acc C (some (sig.params ++ [z])) (lb (sig.params ++ [z]) [] D) inst
      (lb (xs ++ (sig.params ++ [z])) [] D)) :
    Acc1 C fs (lb ns K D) (.call true [x] f args inst) (lb (x :: ns) K D) := by
  -- Strategy: unfold the check of the call; the body is accepted from the state the call starts
  -- in, which knows more than nothing (`hb` is upward closed); its exit gives the slots.
  refine Acc1.of_check ?_
  obtain ⟨R, hR, hlv, hnx⟩ := hb (fnStart sig (args.map (AExpr.stat K)) D false
    (paramFlags (lb ns K D) sig.params args)) ⟨by simp [fnStart, hz],
      fun y v h => by simp at h, DLe.refl _ _, .of_bot rfl rfl⟩
  have hall : args.all (AExpr.ok C.L (lb ns K D)) = true := List.all_eq_true.mpr ha
  have hfr : (sig.params ++ [z] ++ [x]).all C.L.varFree = true := by
    rw [List.all_eq_true]; intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hfree y hy
    · rw [List.mem_singleton.mp hy]; exact hxf
  have hns : (fnStart sig (args.map (AExpr.stat K)) D false
      (paramFlags (lb ns K D) sig.params args)).ns = sig.params ++ [z] := by simp [fnStart, hz]
  cases hT : R.nx with
  | none =>
    refine ⟨⟨none, none⟩, ?_, rfl, trivial⟩
    simp only [ACode.check, hF, hall, hz, hl, hnd, hfr, hbody, stmtsBeq_refl, decide_true,
      Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, hR, atE, bindE, exitBlock, hT,
      hlv, joinO]
  | some T =>
    rw [hT] at hnx
    have hle : SLe C.L (lb (xs ++ (sig.params ++ [z])) [] D) T := hnx
    have hex := exitTo_cons (xs := xs) (ns := sig.params ++ [z]) hle.1
    let Sr : SState :=
      { ns := sig.params ++ [z], K := scopeK (sig.params ++ [z]) T.K, D := T.D, clean := T.clean,
        flags := scopeF (sig.params ++ [z]) T.flags }
    refine
      ⟨⟨some
        { ns := x :: ns, K := known [(x, look Sr.K z)] ++ K.filter (fun p => decide (p.1 ∉ [x])),
          D := T.D, clean := callClean inst (lb ns K D) Sr,
          flags := callFlags inst (lb ns K D) Sr [x] [z] }, none⟩, ?_, rfl,
      rfl, fun y v hy => ?_, hle.D, .of_bot rfl rfl⟩
    · simp only [ACode.check, hF, hall, hz, hl, hnd, hfr, hbody, stmtsBeq_refl, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, hR, hns, atE, bindE,
        exitBlock, hT, hlv, hex, Except.map, joinO]
      simp [hx, Sr]
    · have hyx : y ≠ x := fun e => hx (e ▸ (hS.keys _ (look_mem hy)).1)
      refine (Lowering.look_append_none (look_known_not_mem [x] [_] (by simpa using hyx))).trans ?_
      exact look_filter_keep _ _ _ _ hy (by simpa using hyx)

/-! ### The conditions on the steps -/

/-- **A name the emitter gives**: `var12`, or the name of a column or challenge, `a_3_next_1`. No
    other name of the contract starts like one. -/
def stepName (x : String) : Bool :=
  match x.toList with
  | 'v' :: 'a' :: 'r' :: _ => true
  | c :: '_' :: _ => decide (c ∈ ['a', 'f', 'i', 'c'])
  | _ => false

/-- The key's address variable is none of them. -/
theorem stepName_vk {x : String} (h : stepName x = true) : x ≠ "vk" := by
  rintro rfl; revert h; decide

section
variable (R : Room) (hs : List PFn)

/-- **What a list of steps must satisfy**, when the names `b` are declared before it (by the steps
    before, or by the code around them): each step declares a new name, one of the emitter's, reads
    declared names, loads a data word, and calls a helper of the list `hs`. -/
def StepsWf : List String → List QStep → Prop
  | _, [] => True
  | b, s :: ss => stepName s.dst = true ∧ s.dst ∉ b ∧ (∀ x ∈ s.reads, x ∈ b) ∧
      (∀ x p f, s = .load x p f → DataAt R p) ∧ (∀ f, s.helper = some f → f ∈ hs) ∧
      StepsWf (s.dst :: b) ss

/-- **What a trash argument must satisfy**: its steps can read the trash challenge; the two values
    it uses are names of the steps; the evaluation is a data word. -/
structure TrashWf (t : QTrash) : Prop where
  /-- The steps. -/
  steps : StepsWf R hs ["q_trash_tau"] t.steps
  /-- The batched constraints. -/
  comp : t.comp ∈ t.steps.map QStep.dst
  /-- The selector. -/
  sel : t.sel ∈ t.steps.map QStep.dst
  /-- The evaluation. -/
  eval : DataAt R t.evalP

end

section
variable {L : Layout} {m : MainMap} {R : Room} {X : DSet} {G : Folding} {F : Fns}
  {fs : Option (List String)} {ns : List String} {K : List (String × U256)} {d : Nat}
  {hs : List PFn}

/-- The steps' names are the emitter's. -/
theorem StepsWf.names : ∀ {ss : List QStep} {b : List String}, StepsWf R hs b ss →
    ∀ x ∈ ss.map QStep.dst, stepName x = true
  | [], _, _, _, h => by simp at h
  | s :: ss, _, ⟨a1, _, _, _, _, a6⟩, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact a1
      · exact a6.names x h

/-! ### The calls of the three helpers -/

/-- **The table of functions has the helpers of the list `hs`**, each with the definition that the
    contract with the fold `G` has: the direct quotient's `q_pow5` reads the modulus from memory. -/
structure Helps (F : Fns) (m : MainMap) (G : Folding) (hs : List PFn) : Prop where
  /-- `q_pow5`. -/
  pow5 : qPow5PF ∈ hs → F.lookup "q_pow5" = some (PFn.sig (G.pow5PF m)).2
  /-- `q_limb7` and `q_limb7_wide`. -/
  limb7 : ∀ w, qLimb7PF w ∈ hs → F.lookup (qLimb7PF w).name = some (PFn.sig (qLimb7PF w)).2

/-- In the interpreter's contract the helpers are those of the list. -/
theorem Helps.of_horner (h : ∀ f ∈ hs, F.lookup f.name = some (PFn.sig f).2) :
    Helps F m .horner hs := ⟨fun hf => h _ hf, fun _ hf => h _ hf⟩

/-- Fewer helpers. -/
theorem Helps.sub (H : Helps F m G hs) {hs' : List PFn} (h : ∀ f ∈ hs', f ∈ hs) :
    Helps F m G hs' := ⟨fun hf => H.pow5 (h _ hf), fun w hf => H.limb7 w (h _ hf)⟩

/-- Every name of the helpers may be declared. -/
theorem free_all (E : Env L m R X G) {l : List String} (hl : "vk" ∉ l) :
    ∀ y ∈ l, L.varFree y = true := fun _ hy => E.free fun e => hl (e ▸ hy)

/-- **`let x := q_pow5(a)` is accepted**, for both definitions of `q_pow5`. That of the direct
    quotient reads the word of the modulus, which the environment says is written. -/
theorem pow5_ok (E : Env L m R X G) (hS : Around G ns K)
    (hF : F.lookup "q_pow5" = some (PFn.sig (G.pow5PF m)).2) {x a : String} (ha : a ∈ ns)
    (hx : x ∉ ns) (hv : x ≠ "vk") (hd : d ≤ R.nst) :
    Acc1 (qC L F) fs (GS L R X ns K d) ((QStep.pow5 x a).toPCode m.dataBase (G.pow5PF m)).toACode
      (GS L R X (x :: ns) K d) := by
  -- Strategy: the rule of a call; the body is three lines, of which only the first differs.
  have v : L.varFree "q_r" = true ∧ L.varFree "x2" = true ∧ L.varFree "z" = true :=
    ⟨E.free (by decide), E.free (by decide), E.free (by decide)⟩
  have ha' : ∀ b ∈ [AExpr.var a], b.ok L (GS L R X ns K d) = true := by
    simpa [AExpr.ok] using ha
  have hlast : Acc (qC L F) (some ["x", "z"]) (lb ["q_r", "x", "z"] [] (Dg L R X d))
      (toACodeL [.letE "x2" (pmulmod (pv "x") (pv "x") (pv "q_r")),
        .assign "z" (pmulmod (pv "x") (pmulmod (pv "x2") (pv "x2") (pv "q_r")) (pv "q_r"))])
      (lb ["x2", "q_r", "x", "z"] [] (Dg L R X d)) := by
    refine Acc.of_check ?_
    simp [checkL, ACode.check, toACodeL, PCode.toACode, PExpr.toAExpr, AExpr.ok, v, kset,
      AExpr.stat, bindE, atE, joinO]
    exact ⟨rfl, fun _ _ h => by simp at h, DLe.refl _ _, .of_bot rfl rfl⟩
  have hfr := free_all E (l := ["x", "z"]) (by decide)
  have hnd : (["x", "z"] : List String).Nodup := by decide
  have hq : "q_r" ∉ ["x", "z"] := by decide
  cases G with
  | horner =>
    refine Acc1.call_new (z := "z") (xs := ["x2", "q_r"]) hS hF rfl ha' rfl hnd hfr hx
      (E.free hv) rfl (Acc.cons ?_ hlast)
    exact Acc1.letE_low rfl hq v.1 (K' := []) fun _ _ h => by simp at h
  | weighted n =>
    have W := E.weights n rfl
    refine Acc1.call_new (z := "z") (xs := ["x2", "q_r"]) hS hF rfl ha' rfl hnd hfr hx
      (E.free hv) rfl (Acc.cons ?_ hlast)
    exact Acc1.letE_low (load_at rfl (stat_lit _) (by rw [Layout.addr, W.msm.1])
      (Nat.lt_of_lt_of_le (by decide) W.msm.2) (W.has_modulus E hd)) hq v.1
      (K' := []) fun _ _ h => by simp at h

/-- The six sums of `q_limb7`, `z := addmod(u, mulmod(c, v, q_r), q_r)`, are accepted in a scope `N`
    that has their names. -/
theorem sums_ok {C : Ctx} {fs : Option (List String)} {N : List String} {D : DSet}
    (hr : "q_r" ∈ N) (hz : "z" ∈ N) (hv : C.L.varFree "z" = true) :
    ∀ l : List ((String × String) × Nat), (∀ t ∈ l, t.1.1 ∈ N ∧ t.1.2 ∈ N) →
      Acc C fs (lb N [] D) (toACodeL (l.map fun t => .assign "z" (paddmod (pv t.1.1)
        (pmulmod (pm t.2) (pv t.1.2) (pv "q_r")) (pv "q_r")))) (lb N [] D)
  | [], _ => Acc.nil (SLe.refl _ _)
  | t :: l, h => by
      have ht := h t List.mem_cons_self
      exact Acc.cons (Acc1.assign_low (by simp [PExpr.toAExpr, AExpr.ok, ht, hr]) hz hv
        (fun _ _ h => by simp at h))
        (sums_ok hr hz hv l fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- **`let x := q_limb7(…)` is accepted**, and `q_limb7_wide`. -/
theorem limb7_ok (E : Env L m R X G) (hS : Around G ns K) {w : Bool}
    (hF : F.lookup (qLimb7PF w).name = some (PFn.sig (qLimb7PF w)).2) {x a0 : String}
    {a1 a2 a3 a4 a5 a6 : QArg}
    (ha : ∀ y ∈ (QStep.limb7 w x a0 a1 a2 a3 a4 a5 a6).reads, y ∈ ns) (hx : x ∉ ns)
    (hxv : x ≠ "vk") (h5 : PFn) (D : DSet) :
    Acc1 (qC L F) fs (lb ns K D)
      ((QStep.limb7 w x a0 a1 a2 a3 a4 a5 a6).toPCode m.dataBase h5).toACode
      (lb (x :: ns) K D) := by
  -- Strategy: the rule of a call with a result; each argument is a bound name or a number.
  have v : L.varFree "q_r" = true ∧ L.varFree "z" = true :=
    ⟨E.free (by decide), E.free (by decide)⟩
  have hr := hS.hr
  have hps : (PFn.sig (qLimb7PF w)).2.params = ["x0", "x1", "x2", "x3", "x4", "x5", "x6"] := rfl
  refine Acc1.call_new (sig := (PFn.sig (qLimb7PF w)).2) (z := "z") (xs := ["q_r"]) hS hF rfl ?_
    rfl (by rw [hps]; decide) (free_all E (by rw [hps]; decide)) hx (E.free hxv) rfl ?_
  · simp only [QStep.reads, List.mem_cons, List.flatMap_cons, List.flatMap_nil, List.mem_append,
      List.not_mem_nil, or_false] at ha
    have hp : ∀ q : QArg, (∀ y ∈ q.reads, y ∈ ns) → q.px.toAExpr.ok L (lb ns K D) = true := by
      intro q hq
      cases q <;> simp_all [QArg.px, QArg.reads, PExpr.toAExpr, AExpr.ok]
    intro a hma
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hma
    rcases hma with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [PExpr.toAExpr, AExpr.ok] using ha a0 (.inl rfl)
    all_goals exact hp _ fun y hy => ha y (by simp [hy])
  · rw [hps]
    refine Acc.cons (Acc1.letE_low (K' := []) rfl (show _ ∉ [_, _, _, _, _, _, _, _] by decide)
      v.1 (fun _ _ h => by simp at h)) ?_
    refine sums_ok (N := ["q_r", "x0", "x1", "x2", "x3", "x4", "x5", "x6", "z"]) (by decide)
      (by decide) v.2 _ fun t ht => ?_
    have := (List.of_mem_zip ht).1
    revert this; generalize t.1 = u; revert u; decide

/-! ### The steps -/

/-- An operand whose names are in scope is accepted. -/
theorem arg_ok (hS : Around G ns K) {q : QArg} (hq : ∀ y ∈ q.reads, y ∈ ns) (D : DSet) :
    q.px.toAExpr.ok L (lb ns K D) = true := by
  have hr := hS.hr
  cases q <;> simp_all [QArg.px, QArg.reads, PExpr.toAExpr, AExpr.ok]

/-- **One step is accepted**: its name is in scope after it. -/
theorem qstep_ok (E : Env L m R X G) (hS : Around G ns K) (H : Helps F m G hs) {s : QStep}
    (hx : s.dst ∉ ns) (hv : s.dst ≠ "vk") (hrd : ∀ x ∈ s.reads, x ∈ ns)
    (hld : ∀ x p f, s = .load x p f → DataAt R p) (hhp : ∀ f, s.helper = some f → f ∈ hs)
    (hd : d ≤ R.nst) :
    Acc1 (qC L F) fs (GS L R X ns K d) (s.toPCode m.dataBase (G.pow5PF m)).toACode
      (GS L R X (s.dst :: ns) K d) := by
  have hr := hS.hr
  cases s with
  | pow5 x a => exact pow5_ok E hS (H.pow5 (hhp _ rfl)) (hrd a (by simp [QStep.reads])) hx hv hd
  | limb7 w x a0 a1 a2 a3 a4 a5 a6 =>
    exact limb7_ok E hS (H.limb7 w (hhp _ rfl)) hrd hx hv _ _
  | load x p f => exact Acc1.letE_new hS (data_ok E (hld x p f rfl) hd) hx (E.free hv)
  | const x c f => exact Acc1.letE_new hS rfl hx (E.free hv)
  | mul x a b =>
    refine Acc1.letE_new hS ?_ hx (E.free hv)
    have h1 := arg_ok (L := L) hS (q := a) (fun y hy => hrd y (by simp [QStep.reads, hy]))
      (Dg L R X d)
    have h2 := hrd b (by simp [QStep.reads])
    simp_all [PExpr.toAExpr, AExpr.ok]
  | fold x acc t e =>
    refine Acc1.letE_new hS ?_ hx (E.free hv)
    cases acc <;> simp_all [QStep.reads, PExpr.toAExpr, AExpr.ok]
  | _ =>
    refine Acc1.letE_new hS ?_ hx (E.free hv)
    simp_all [QStep.reads, PExpr.toAExpr, AExpr.ok]

/-- **A list of steps is accepted**: from a scope with the names `b` that the steps may read, over
    names `ns` that are none of the emitter's, all the steps' names are in scope at the end. -/
theorem steps_ok (E : Env L m R X G) (H : Helps F m G hs) (hno : ∀ x ∈ ns, stepName x = false)
    (hd : d ≤ R.nst) : ∀ (ss : List QStep) (b : List String),
    Around G (b ++ ns) K → StepsWf R hs b ss →
    Acc (qC L F) fs (GS L R X (b ++ ns) K d)
      (toACodeL (ss.map (QStep.toPCode m.dataBase (G.pow5PF m))))
      (GS L R X ((ss.map QStep.dst).reverse ++ (b ++ ns)) K d)
  | [], _, _, _ => Acc.nil (SLe.refl _ _)
  | s :: ss, b, hS, ⟨h1, h2, h3, h4, h5, h6⟩ => by
      have hx : s.dst ∉ b ++ ns := by
        rw [List.mem_append, not_or]
        exact ⟨h2, fun hc => by rw [hno _ hc] at h1; cases h1⟩
      rw [List.map_cons, List.map_cons, List.reverse_cons, List.append_assoc]
      exact Acc.cons (qstep_ok E hS H hx (stepName_vk h1)
        (fun x hr => List.mem_append_left _ (h3 x hr)) h4 h5 hd)
        (steps_ok E H hno hd ss (s.dst :: b) (hS.cons _) h6)

/-! ### The trash arguments -/

/-- The names of the trash block. -/
def trashNames : List String :=
  ["q_trash_tau", "q_trash_one_minus_selector", "q_trash_scaled", "q_trash_eval"]

/-- **The block of one trash argument is accepted**, and keeps the state; `ns` is the scope around
    the trash block. -/
theorem trashTerm_ok (E : Env L m R X G) (hS : Around G ns K) (H : Helps F m G hs)
    (hno : ∀ x ∈ ns, stepName x = false) (hd : d ≤ R.nst) (hfr : ∀ x ∈ trashNames, x ∉ ns)
    {t : QTrash} (ht : TrashWf R hs t) (hn : Folding.Has G (t.first + 1)) :
    Acc1 (qC L F) fs (GS L R X ("q_trash_tau" :: ns) K d) (trashTermPC m G t).toACode
      (GS L R X ("q_trash_tau" :: ns) K d) := by
  -- Strategy: the steps, then three declarations whose names are not the emitter's, then the
  -- fold.
  have S1 : Around G ("q_trash_tau" :: ns) K := hS.cons _
  set b := (t.steps.map QStep.dst).reverse ++ ("q_trash_tau" :: ns) with hb
  have S2 : Around G b K := S1.append _
  have hnew : ∀ x ∈ trashNames, x ≠ "q_trash_tau" → x ∉ b := by
    intro x hx hne hc
    rcases List.mem_append.mp hc with hc | hc
    · have h1 := ht.steps.names x (List.mem_reverse.mp hc)
      have h2 : ∀ y ∈ trashNames, stepName y = false := by decide
      rw [h2 x hx] at h1; cases h1
    · rcases List.mem_cons.mp hc with hc | hc
      · exact hne hc
      · exact hfr x hx hc
  have n1 := hnew "q_trash_one_minus_selector" (by decide) (by decide)
  have n2 := hnew "q_trash_scaled" (by decide) (by decide)
  have n3 := hnew "q_trash_eval" (by decide) (by decide)
  have hcomp : t.comp ∈ b := List.mem_append_left _ (List.mem_reverse.mpr ht.comp)
  have hsel : t.sel ∈ b := List.mem_append_left _ (List.mem_reverse.mpr ht.sel)
  have S3 := S2.cons "q_trash_one_minus_selector"
  have S4 := S3.cons "q_trash_scaled"
  have S5 := S4.cons "q_trash_eval"
  have hst : Acc (qC L F) fs (GS L R X ("q_trash_tau" :: ns) K d)
      (toACodeL (t.steps.map (QStep.toPCode m.dataBase (G.pow5PF m)))) (GS L R X b K d) :=
    steps_ok E H hno hd t.steps ["q_trash_tau"] S1 ht.steps
  refine Acc1.block_gs E S1 (xs := "q_trash_eval" :: "q_trash_scaled" ::
    "q_trash_one_minus_selector" :: (t.steps.map QStep.dst).reverse) hd (Nat.le_refl d)
    (fun p hp => (S1.keys p hp).2) ?_
  rw [toACodeL_append, toACodeL_append]
  refine Acc.append (Acc.append hst
    (Acc.cons (Acc1.letE_new S2 ?_ n1 (E.free (by decide)))
      (Acc.cons (Acc1.letE_new S3 ?_ (fun hc => (List.mem_cons.mp hc).elim (by decide) n2)
          (E.free (by decide)))
        (Acc.cons (Acc1.letE_new S4 ?_ (fun hc => (List.mem_cons.mp hc).elim (by decide) fun hc =>
          (List.mem_cons.mp hc).elim (by decide) n3) (E.free (by decide)))
          (Acc.nil (SLe.refl _ _))))))
    (familyFold_ok E S5 (s := ⟨t.first, none⟩) hn (fun _ h => by cases h) List.mem_cons_self hd)
  · simp only [PExpr.toAExpr, AExpr.ok, decide_eq_true hsel, decide_eq_true S2.hr, Bool.and_self]
  · have := data_ok (ns := "q_trash_one_minus_selector" :: b) (K := K) (d := d) E
      ht.eval hd
    simp only [PExpr.toAExpr, AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    exact ⟨⟨by simp, this⟩, S3.hr⟩
  · have h1 := List.mem_cons_of_mem "q_trash_scaled"
      (List.mem_cons_of_mem "q_trash_one_minus_selector" hcomp)
    simp only [PExpr.toAExpr, AExpr.ok, decide_eq_true h1, decide_eq_true S4.hr,
      decide_eq_true (List.mem_cons_self (a := "q_trash_scaled")), Bool.and_self]

/-- **The trash block is accepted**, and keeps the state, for both ways to add up. With the weighted
    sum, the arguments' numbers must be among the table's (`hn`). -/
theorem trash_ok (E : Env L m R X G) (hS : Around G ns K) (H : Helps F m G hs)
    (hno : ∀ x ∈ ns, stepName x = false) (hd : d ≤ R.nst) (hfr : ∀ x ∈ trashNames, x ∉ ns)
    {tau : Nat} (htau : DataAt R tau) {ts : List QTrash} (ht : ∀ t ∈ ts, TrashWf R hs t)
    (hn : ∀ t ∈ ts, Folding.Has G (t.first + 1)) :
    Acc1 (qC L F) fs (GS L R X ns K d) (trashPC m G tau ts).toACode (GS L R X ns K d) := by
  have n0 := hfr "q_trash_tau" (by decide)
  refine Acc1.block_gs E hS (xs := ["q_trash_tau"]) hd (Nat.le_refl d)
    (fun p hp => (hS.keys p hp).2) ?_
  refine Acc.cons (Acc1.letE_new hS (data_ok E htau hd) n0 (E.free (by decide))) ?_
  clear n0
  induction ts with
  | nil => exact Acc.nil (SLe.refl _ _)
  | cons t ts ih =>
    exact Acc.cons (trashTerm_ok E hS H hno hd hfr (ht t List.mem_cons_self)
      (hn t List.mem_cons_self)) (ih (fun u hu => ht u (List.mem_cons_of_mem _ hu))
        fun u hu => hn u (List.mem_cons_of_mem _ hu))

end

end Midfall.Proofs.Coverage.Qvm
