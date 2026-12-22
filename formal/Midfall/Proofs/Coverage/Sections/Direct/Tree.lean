import Midfall.Proofs.Coverage.Sections.Direct.Helpers

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Tree: the lines of a gate polynomial

## Purpose
A gate polynomial is printed line by line: small expressions in one line, larger ones with the
values of their parts in the variables `e`, `t1`, `t2`, … . This file proves that the check accepts
the lines of every expression whose words can be read. Layer: coverage (SPEC §3, §11).

## Main definitions
* `EOk C D S g e`: **every word that the lines of `e` read is there**, and the helpers that they
  call are in the table of functions.
* `regs d`: the variables number `0` to `d - 1`, the newest first.
* `Gives C D S k l`: the lines `l`, for variable `k`, are accepted for every number `d ≥ k` of
  declared variables, and leave at least `k + 1` declared.

## Main statements
* `EOk.strip`: an expression without its factors 1 reads no more.
* `constPX_ok`, `px_ok`: a constant and an expression in one line are accepted.
* `call_ok'`: a line with a call of a helper is accepted.
* `gen_ok`: **the lines of an expression are accepted.**

## Proof strategy
The variables that are declared are always the first `d` ones: the lines for variable `k` start with
`k ≤ d`, and a line for `k` declares it exactly when `d = k`. So `let` is used exactly for new
names. No variable has a known value, and the lines write no memory, so every line starts and ends
with the same bound but for the names. The induction follows the generator (`gen.induct`); an
expression that is not small is a negation, a sum or a product.

## Assumptions
None beyond `Fits`.

## Not covered
That `EOk` holds of the gates of a circuit: `Sections/Direct/Gates.lean`.

## References
`Midfall/Gen/Plan/Direct/Tree.lean`; PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Ir.Qvm Midfall.Proofs.Lowering
open Midfall.Proofs.Quotient.Direct

/-! ### What an expression reads -/

section
variable {p : ℕ}

/-- **Every word that the lines of an expression of gate `g` read is there**, in the slots `S`: its
    evaluations; its constants, those in the key's table; for a call of a helper the coefficients,
    the words of the vector or the table, and the helper itself in the table of functions. -/
def EOk (C : Ctx) (D : Placed p) (S : DSet) (g : Nat) : DExpr (Fr p) → Prop
  | .const c => DProgram.pooled c = true → RomAt C.L S (D.poolAddr c) c.val
  | .one => True
  | .read s => Readable C.L S (D.addr s) ("data", D.dataAt s)
  | .neg a => EOk C D S g a
  | .add a b | .mul a b => EOk C D S g a ∧ EOk C D S g b
  | .sum cs v => (RunKind.linear, cs) ∈ D.P.runs ∧
      (∀ i < cs.length, Readable C.L S (D.vecAddr v + 32 * i) (D.limbAt v i)) ∧
      C.F.lookup (sumName D cs.length) = some (sumPF D cs.length).sig.2
  | .pairs cs x y => (RunKind.byDegree, cs) ∈ D.P.runs ∧
      (∀ i < cs.length, Readable C.L S (D.tableAddr (g, x, y) + 32 * i)
        ("msm", D.tableAt (g, x, y) i)) ∧
      C.F.lookup (degreeName D cs.length) = some (degreePF D cs.length).sig.2

variable {C : Ctx} {D : Placed p} {S : DSet} {g : Nat}

/-- **Without factors 1** an expression reads no more. -/
theorem EOk.strip : ∀ {e : DExpr (Fr p)}, EOk C D S g e → EOk C D S g e.strip
  | .const _, h | .one, h | .read _, h | .sum .., h | .pairs .., h => h
  | .neg a, h => EOk.strip (e := a) h
  | .add a b, h => ⟨h.1.strip, h.2.strip⟩
  | .mul a b, h => by
      simp only [DExpr.strip]
      split
      · exact h.2.strip
      · split
        · exact h.1.strip
        · exact ⟨h.1.strip, h.2.strip⟩

/-- The address of a coefficient list is not 0, and a word. -/
theorem runAddr_bounds (h : Fits C.L D) {c : RunKind × List (Fr p)} (hc : c ∈ D.P.runs) :
    0 < D.runAddr c ∧ D.runAddr c < 2 ^ 256 := by
  have e := offsetOf_end (size := fun c : RunKind × List (Fr p) => c.2.length) hc
  have w := h.words
  have b := C.L.bounded "vk"
  have v := h.main.vk
  have o := h.order
  have hl : D.P.tableWords.length = (D.P.runs.map fun c => c.2.length).sum + D.P.pool.length := by
    simp [DProgram.tableWords, List.length_flatMap]
  rw [v] at b
  rw [v] at w
  simp only [Placed.runAddr, Placed.constAddr]
  simp only at b w e
  omega

/-! ### One line -/

/-- **A constant** is accepted if it is small or its word is in the key's table. -/
theorem constPX_ok {ns : List String} {K : List (String × U256)} {c : Fr p}
    (h : DProgram.pooled c = true → RomAt C.L S (D.poolAddr c) c.val) :
    (constPX D c).toAExpr.ok C.L (lb ns K S) = true := by
  simp only [constPX]
  split
  · next hp => exact RomAt.ok (h hp) rfl rfl
  · rfl

/-- **An expression in one line** is accepted if `r` is in scope and, when it has a call, the name
    that stands for the call's value. -/
theorem px_ok {ns : List String} {K : List (String × U256)} (hr : "r" ∈ ns) :
    ∀ {e : DExpr (Fr p)}, EOk C D S g e → (callOf D g e ≠ [] → hole ∈ ns) →
      (px D e).toAExpr.ok C.L (lb ns K S) = true
  | .const c, h, _ => constPX_ok h
  | .one, _, _ => rfl
  | .read s, h, _ => Readable.ok h rfl rfl
  | .neg a, h, hc => ok_op2 (ok_var hr) (px_ok hr (e := a) h hc)
  | .add a b, h, hc | .mul a b, h, hc =>
      ok_op3 (px_ok hr h.1 fun h' => hc (by simp [callOf, h']))
        (px_ok hr h.2 fun h' => hc (by simp [callOf, h'])) (ok_var hr)
  | .sum .., _, hc | .pairs .., _, hc => ok_var (hc (by simp [callOf]))

/-- **A line with a call of a helper is accepted**: `[let] x := e`, where `h` is a call in an
    expression whose words can be read. -/
theorem call_ok' {fs : Option (List String)} (hL : Fits C.L D)
    (hr : Readable C.L S (D.msmAddr 1) ("msm", 1))
    (hrun : ∀ c ∈ D.P.runs, ∀ i (h : i < c.2.length),
      RomAt C.L S (D.runAddr c + 32 * i) (c.2[i]).val)
    {ns : List String} {decl : Bool} {x : String} {ex : AExpr} (hh : hole ∉ ns)
    (hx : x ≠ "vk") (hd : x ∈ ns ↔ decl = false)
    (hok : ex.ok C.L (lb (hole :: ns) [] S) = true) {h : HelperCall} :
    ∀ {e : DExpr (Fr p)}, EOk C D S g e → h ∈ callOf D g e →
      Acc1 C fs (lb ns [] S)
        (.withCall decl x hole ex h.fn (h.args.map PExpr.toAExpr) (toACodeL h.inst))
        (lb (if decl then x :: ns else ns) [] S)
  | .const _, _, hm | .one, _, hm | .read _, _, hm => by simp [callOf] at hm
  | .neg a, he, hm => call_ok' hL hr hrun hh hx hd hok (e := a) he hm
  | .add a b, he, hm | .mul a b, he, hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact call_ok' hL hr hrun hh hx hd hok he.1 hm
      · exact call_ok' hL hr hrun hh hx hd hok he.2 hm
  | .sum cs v, ⟨h1, h2, h3⟩, hm => by
      obtain rfl := List.mem_singleton.mp hm
      have b := runAddr_bounds hL h1
      exact Acc1.withCall h3 (by simp [PExpr.toAExpr, AExpr.ok]) rfl rfl
        (show ["coeffs", "exprs", "s"].Nodup by decide)
        (fun y (hy : y ∈ ["coeffs", "exprs", "s"]) => hL.free (by rintro rfl; revert hy; decide))
        (sumBody_erase D cs _) (fun _ _ h => look_append_some h)
        (sumBody_ok (fun _ h => hL.free h) b.1 b.2 hr (hrun _ h1) h2) hh
        (hL.free (by decide)) hok (hL.free hx) hd rfl
  | .pairs cs x y, ⟨h1, h2, h3⟩, hm => by
      obtain rfl := List.mem_singleton.mp hm
      have b := runAddr_bounds hL h1
      exact Acc1.withCall h3 (by simp [PExpr.toAExpr, AExpr.ok]) rfl rfl
        (show ["coeffs", "t", "s"].Nodup by decide)
        (fun y (hy : y ∈ ["coeffs", "t", "s"]) => hL.free (by rintro rfl; revert hy; decide))
        (degreeBody_erase D cs _) (fun _ _ h => look_append_some h)
        (degreeBody_ok (fun _ h => hL.free h) b.1 b.2 hr (hrun _ h1) h2) hh
        (hL.free (by decide)) hok (hL.free hx) hd rfl

/-! ### The variables -/

/-- Different numbers give different variables. -/
theorem reg_inj {i j : Nat} (h : reg i = reg j) : i = j := by
  simp only [reg] at h
  split at h <;> split at h
  · omega
  · exact absurd h.symm (idxName_ne (by decide) _)
  · exact absurd h (idxName_ne (by decide) _)
  · exact idxName_inj h

/-- A name that is neither `e` nor `t` with a number is none of the variables. -/
theorem reg_ne {s : String} (h : s ≠ "e") (h' : idxFree "t" s = true) (k : Nat) : reg k ≠ s := by
  simp only [reg]
  split
  · exact Ne.symm h
  · exact idxName_ne h' k

/-- **The variables number `0` to `d - 1`**, the newest first. -/
def regs : Nat → List String
  | 0 => []
  | d + 1 => reg d :: regs d

/-- Variable `k` is one of the first `d` exactly if `k < d`. -/
theorem mem_regs {k : Nat} : ∀ {d : Nat}, reg k ∈ regs d ↔ k < d
  | 0 => by simp [regs]
  | d + 1 => by
      rw [regs, List.mem_cons, mem_regs (d := d)]
      exact ⟨fun h => h.elim (fun e => by have := reg_inj e; omega) (by omega), fun h => by
        by_cases e : k = d
        · exact .inl (by rw [e])
        · exact .inr (by omega)⟩

/-- A name that is no variable is not among the first `d`. -/
theorem not_mem_regs {s : String} (h : s ≠ "e") (h' : idxFree "t" s = true) : ∀ d, s ∉ regs d
  | 0 => by simp [regs]
  | d + 1 => by
      rw [regs, List.mem_cons, not_or]
      exact ⟨fun e => reg_ne h h' d e.symm, not_mem_regs h h' d⟩

/-! ### Lines -/

/-- The bound for the lines of an identity: the first `d` variables and `r` are declared. -/
abbrev atReg (S : DSet) (d : Nat) : SState := lb (regs d ++ ["r"]) [] S

/-- **The lines `l` for variable `k` are accepted** for every number `d ≥ k` of declared variables;
    no variable is lost, and variable `k` is declared afterwards. -/
def Gives (C : Ctx) (S : DSet) (k : Nat) (l : Lines) : Prop :=
  ∀ d, k ≤ d → Acc C (some ["r"]) (atReg S d) (toACodeL (l d).1) (atReg S (l d).2) ∧
    max d (k + 1) ≤ (l d).2

/-- Two groups of lines after each other: the second one may use variable `k` of the first. -/
theorem Gives.then {k k' : Nat} {a b : Lines} (ha : Gives C S k a) (hb : ∀ d, k + 1 ≤ d →
    Acc C (some ["r"]) (atReg S d) (toACodeL (b d).1) (atReg S (b d).2) ∧
      max d (k' + 1) ≤ (b d).2) :
    Gives C S k (a.then b) := by
  intro d hd
  obtain ⟨a1, a2⟩ := ha d hd
  obtain ⟨b1, b2⟩ := hb (a d).2 (by omega)
  refine ⟨?_, by simp only [Lines.then]; omega⟩
  simp only [Lines.then, toACodeL_append]
  exact a1.append b1

/-- **One line for variable `k`** is accepted: `ex` is accepted, with the name of the call's value
    in scope if there is a call, and the call is accepted. -/
theorem line_ok (hL : Fits C.L D) {k : Nat} {ex : PExpr} {s : String} {calls : List HelperCall}
    {d : Nat} (hk : k ≤ d)
    (hok : ex.toAExpr.ok C.L (lb ((if calls = [] then [] else [hole]) ++ (regs d ++ ["r"])) [] S) =
      true)
    (hcall : ∀ h ∈ calls, ∀ decl : Bool, (reg k ∈ regs d ++ ["r"] ↔ decl = false) →
      ex.toAExpr.ok C.L (lb (hole :: (regs d ++ ["r"])) [] S) = true →
      Acc1 C (some ["r"]) (atReg S d) (.withCall decl (reg k) hole ex.toAExpr h.fn
        (h.args.map PExpr.toAExpr) (toACodeL h.inst))
        (lb (if decl then reg k :: (regs d ++ ["r"]) else regs d ++ ["r"]) [] S)) :
    Acc C (some ["r"]) (atReg S d) (toACodeL (lineOf k ex s calls d).1)
      (atReg S (lineOf k ex s calls d).2) ∧ max d (k + 1) ≤ (lineOf k ex s calls d).2 := by
  -- Strategy: if `d = k` the line declares variable `k`, which is new; else it is an assignment to
  -- one of the first `d` variables. In each case the line is a plain one or one with a call.
  have hv : C.L.varFree (reg k) = true := hL.free (reg_ne (by decide) (by decide) k)
  have hr : reg k ≠ "r" := reg_ne (by decide) (by decide) k
  have hm : reg k ∈ regs d ++ ["r"] ↔ k < d := by simp [mem_regs, hr]
  refine ⟨?_, Nat.le_refl _⟩
  rcases Nat.eq_or_lt_of_le hk with e | hlt
  · subst e
    have e2 : max k (k + 1) = k + 1 := by omega
    have hn : reg k ∉ regs k ++ ["r"] := fun h => by have := hm.mp h; omega
    cases calls with
    | nil =>
        simp only [lineOf, Nat.le_refl, decide_true, ite_true, toACodeL, PCode.toACode, e2]
        exact Acc.cons (Acc1.letE_low (by simpa using hok) hn hv (KLe.kset_fresh _ rfl))
          (Acc.nil (SLe.refl _ _))
    | cons h hs =>
        simp only [lineOf, Nat.le_refl, decide_true, toACodeL, PCode.toACode, e2]
        exact Acc.cons (hcall h (by simp) true (by simp [hn]) (by simpa using hok))
          (Acc.nil (SLe.refl _ _))
  · have e2 : max d (k + 1) = d := by omega
    have e3 : decide (d ≤ k) = false := decide_eq_false (by omega)
    cases calls with
    | nil =>
        simp only [lineOf, e3, toACodeL, PCode.toACode, e2, Bool.false_eq_true, ite_false]
        exact Acc.cons (Acc1.assign_low (by simpa using hok) (hm.mpr hlt) hv
          (KLe.kset_fresh _ rfl)) (Acc.nil (SLe.refl _ _))
    | cons h hs =>
        simp only [lineOf, e3, toACodeL, PCode.toACode, e2]
        exact Acc.cons (hcall h (by simp) false (by simp [hm, hlt]) (by simpa using hok))
          (Acc.nil (SLe.refl _ _))

/-! ### The pass -/

/-- **A difference** whose second part is not small. -/
theorem difference_ok (hL : Fits C.L D) {la lb' : Nat → Lines} (h1 : ∀ k, Gives C S k (la k))
    (h2 : ∀ k, Gives C S k (lb' k)) (k : Nat) : Gives C S k (difference la lb' k) := by
  intro d hd
  obtain ⟨x1, x2⟩ := h1 k d hd
  obtain ⟨y1, y2⟩ := h2 (k + 1) (la k d).2 (by omega)
  have var : ∀ i < (lb' (k + 1) (la k d).2).2, (AExpr.var (reg i)).ok C.L
      (lb (regs (lb' (k + 1) (la k d).2).2 ++ ["r"]) [] S) = true := fun i hi =>
    ok_var (List.mem_append_left _ (mem_regs.mpr hi))
  have z := line_ok (S := S) hL (k := k)
    (ex := paddmod (pv (reg k)) (.op2 .sub (pv "r") (pv (reg (k + 1)))) (pv "r"))
    (s := s!"{reg k} = {reg k} - {reg (k + 1)}") (calls := [])
    (d := (lb' (k + 1) (la k d).2).2) (by omega)
    (ok_op3 (var _ (by omega)) (ok_op2 (ok_var (by simp)) (var _ (by omega))) (ok_var (by simp)))
    (by simp)
  refine ⟨?_, le_trans (by omega) z.2⟩
  simp only [difference, Lines.then, toACodeL_append]
  exact (x1.append y1).append z.1

section
variable (hL : Fits C.L D) (hr : Readable C.L S (D.msmAddr 1) ("msm", 1))
  (hrun : ∀ c ∈ D.P.runs, ∀ i (h : i < c.2.length), RomAt C.L S (D.runAddr c + 32 * i) (c.2[i]).val)
include hL hr hrun

/-- **A line with an expression `e` that is written in one line**: `f` puts it into the line's
    expression, together with variables that are declared. -/
theorem lineE_ok {e : DExpr (Fr p)} (he : EOk C D S g e) {k d : Nat} (hk : k ≤ d) {s : String}
    {ex : PExpr} (hex : ∀ ns, (∀ y ∈ regs d ++ ["r"], y ∈ ns) →
      (px D e).toAExpr.ok C.L (lb ns [] S) = true → ex.toAExpr.ok C.L (lb ns [] S) = true) :
    Acc C (some ["r"]) (atReg S d) (toACodeL (lineOf k ex s (callOf D g e) d).1)
      (atReg S (lineOf k ex s (callOf D g e) d).2) ∧
      max d (k + 1) ≤ (lineOf k ex s (callOf D g e) d).2 := by
  refine line_ok hL hk (hex _ (fun y hy => List.mem_append_right _ hy) (px_ok (by simp) he ?_))
    fun h hh decl hd hok => call_ok' hL hr hrun ?_ (reg_ne (by decide) (by decide) k) hd hok he hh
  · intro hc; simp [hc]
  · simp only [List.mem_append, not_or]
    exact ⟨not_mem_regs (by decide) (by decide) d, by decide⟩

/-- **A sum or a product of two expressions**, one of which is not small. The lines of the second
    one are used only if it is not small. -/
theorem binary_ok {o : Op3} {sgn : String} {a b : DExpr (Fr p)} {la lb' : Nat → Lines}
    (ha : EOk C D S g a) (hb : EOk C D S g b) (h1 : ∀ k, Gives C S k (la k))
    (h2 : b.small = false → ∀ k, Gives C S k (lb' k)) (k : Nat) :
    Gives C S k (binary D g o sgn a b la lb' k) := by
  have var : ∀ {ns : List String} {d i : Nat}, (∀ y ∈ regs d ++ ["r"], y ∈ ns) → i < d →
      (AExpr.var (reg i)).ok C.L (lb ns [] S) = true := fun hs hi =>
    ok_var (hs _ (List.mem_append_left _ (mem_regs.mpr hi)))
  have var' : ∀ {ns : List String} {d : Nat}, (∀ y ∈ regs d ++ ["r"], y ∈ ns) →
      (AExpr.var "r").ok C.L (lb ns [] S) = true := fun hs => ok_var (hs _ (by simp))
  unfold binary
  cases hbs : b.small with
  | true =>
      simp only [ite_true]
      exact (h1 k).then (k' := k) fun d hd => lineE_ok hL hr hrun hb (by omega) fun ns hs hp =>
        ok_op3 (var hs (by omega)) hp (var' hs)
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      split
      · exact (h2 hbs k).then (k' := k) fun d hd => lineE_ok hL hr hrun ha (by omega)
          fun ns hs hp => ok_op3 hp (var hs (by omega)) (var' hs)
      · intro d hd
        obtain ⟨x1, x2⟩ := h1 k d hd
        obtain ⟨y1, y2⟩ := h2 hbs (k + 1) (la k d).2 (by omega)
        have z := line_ok (S := S) hL (k := k)
          (ex := .op3 o (pv (reg k)) (pv (reg (k + 1))) (pv "r"))
          (s := s!"{reg k} = {reg k} {sgn} {reg (k + 1)}") (calls := [])
          (d := (lb' (k + 1) (la k d).2).2) (by omega)
          (ok_op3 (var (fun _ h => by simpa using h) (by omega))
            (var (fun _ h => by simpa using h) (by omega)) (var' fun _ h => by simpa using h))
          (by simp)
        refine ⟨?_, le_trans (by omega) z.2⟩
        simp only [Lines.then, toACodeL_append]
        exact (x1.append y1).append z.1

/-- An expression that is written in one line. -/
theorem gen_small {e : DExpr (Fr p)} (hs : e.small = true) (he : EOk C D S g e) {k : Nat} :
    Gives C S k (gen D g e k) := by
  intro d hd
  rw [gen.eq_def, hs]
  simp only [ite_true]
  exact lineE_ok hL hr hrun he hd fun _ _ h => h

/-- **The lines of an expression are accepted**, for every variable `k` that is declared or the next
    one. -/
theorem gen_ok : ∀ (e : DExpr (Fr p)), EOk C D S g e → ∀ k, Gives C S k (gen D g e k)
  | .const c, he, k => gen_small hL hr hrun rfl he
  | .one, he, k => gen_small hL hr hrun rfl he
  | .read s, he, k => gen_small hL hr hrun rfl he
  | .sum cs v, he, k => gen_small hL hr hrun rfl he
  | .pairs cs x y, he, k => gen_small hL hr hrun rfl he
  | .neg a, he, k => by
      cases hs : (DExpr.neg a).small with
      | true => exact gen_small hL hr hrun hs he
      | false =>
          rw [gen, hs]
          simp only [Bool.false_eq_true, ite_false]
          exact (gen_ok a he k).then (k' := k) fun d hd => line_ok hL (calls := []) (by omega)
            (ok_op2 (ok_var (by simp)) (ok_var (by simp [mem_regs]; omega))) (by simp)
  | .mul a b, he, k => by
      cases hs : (DExpr.mul a b).small with
      | true => exact gen_small hL hr hrun hs he
      | false =>
          rw [gen, hs]
          simp only [Bool.false_eq_true, ite_false]
          exact binary_ok hL hr hrun he.1 he.2 (gen_ok a he.1) (fun _ => gen_ok b he.2) k
  | .add a b, he, k => by
      cases hs : (DExpr.add a b).small with
      | true => exact gen_small hL hr hrun hs he
      | false =>
          rw [gen.eq_def, hs]
          simp only [Bool.false_eq_true, ite_false]
          have ha := gen_ok a he.1
          have hb := gen_ok b he.2
          split
          · next h => cases h
          · next a' b' h =>
              cases h
              split
              · next hn => exact binary_ok hL hr hrun he.1 he.2 ha (by simp [hn]) k
              · exact difference_ok hL ha (gen_ok b' he.2) k
          · next h => cases h; exact binary_ok hL hr hrun he.1 he.2 ha (fun _ => hb) k
          · next h => cases h
          · next h1 h2 h3 h4 => exact absurd rfl (h3 a b)
termination_by e => sizeOf e

end

end

end Midfall.Proofs.Coverage.Direct
