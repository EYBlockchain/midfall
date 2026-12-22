import Midfall.Gen.Plan.Direct.Parts
import Midfall.Proofs.Coverage.Flags
import Midfall.Proofs.Coverage.Frame
import Midfall.Proofs.Coverage.Sections.Lin
import Midfall.Proofs.Coverage.Sections.QuietQuotient

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Quiet: the direct quotient makes no call and keeps `r`

## Purpose
The section of the direct quotient makes no call of a precompile, in none of its functions, and it
does not assign `r`. So the count of the calls goes through it, no flag of a call changes, and the
value of `r` is known after it as before. Layer: coverage (SPEC §3, §11).

## Main definitions
* `Keeps cs`: no line of `cs` declares or assigns `r`. (`ACode.Quiet` is in `Sections/Quiet.lean`.)

## Main statements
* `quiet_noFlag`: code without a precompile call has no flag call.
* `binary_quiet`, `gen_quiet`, `sumBody_quiet`, `degreeBody_quiet`, `productBody_quiet`: the parts.
* `section_quiet`: **the section makes no precompile call.**
* `block_sites`: the count of the calls goes through the section.
* `section_keeps`: **the section neither declares nor assigns `r`.**

## Proof strategy
The properties are recursive functions of the code, so `simp` with the definitions of the printed
parts computes them. The lines of an expression need an induction that follows the generator: every
line is a `let`, an assignment or one of these with a call of a helper. For the functions of the
other identities it is `families_quiet` (`Sections/QuietQuotient.lean`).

## Assumptions
None.

## Not covered
That such a statement keeps the value of `r`: `Acc1.keep_r_of` in `Sections/Lin.lean`.

## References
`Midfall/Gen/Plan/Direct/Section.lean`; `Midfall/Proofs/Coverage/Frame.lean`; PLAN §3, decision 107;
ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics.EVM (U256)
open Midfall.Ir.Qvm hiding copyRunPC
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Proofs.Lowering

/-! ### No precompile call, no flag call -/

mutual
/-- **Code without a precompile call has no flag call**: a flag call is one of the two kinds of
    precompile calls. -/
theorem quiet_noFlag : ∀ {c : ACode}, c.Quiet → c.noFlag = true
  | .callRevert .., h | .callFlag .., h => by simp [ACode.Quiet] at h
  | .block _, h | .ifNZ _ _, h | .call .., h | .withCall .., h => by
      simp only [ACode.Quiet] at h; simpa only [ACode.noFlag] using quietL_noFlag h
  | .forN _ _ _ _ _, h => by
      simp only [ACode.Quiet] at h
      simp [ACode.noFlag, quietL_noFlag h.1, fun i => quietL_noFlag (h.2.1 i),
        fun i => quietL_noFlag (h.2.2 i)]
  | .switch _ _ _ _, h => by
      simp only [ACode.Quiet] at h
      simp [ACode.noFlag, fun i => quietL_noFlag (h i)]
  | .letE .., _ | .let0 _, _ | .assign .., _ | .store .., _ | .copyCd .., _ | .copyM .., _
  | .revert0, _ | .leave, _ | .ret .., _ | .codeCopy .., _ | .pop .., _ => rfl
/-- The same for a list. -/
theorem quietL_noFlag : ∀ {cs : List ACode}, QuietL cs → noFlagL cs = true
  | [], _ => rfl
  | c :: cs, h => by
      simp only [QuietL] at h
      simp only [noFlagL, quiet_noFlag h.1, quietL_noFlag h.2, Bool.and_self]
end

/-! ### The functions -/

section
variable {p : ℕ} (D : Placed p)

/-- The lines of a sum make no call. -/
theorem dot_quiet (ts : List (PExpr × PExpr)) : Quiet (dotPC ts) := by
  simp only [dotPC]
  quiet

/-- `sum_exprs` calls nothing but itself, in a line that never runs. -/
theorem sumBody_quiet (cs : List (Fr p)) (at' : Nat → RegionName × Nat) :
    Quiet (sumBody D cs at') := by
  have := dot_quiet
  simp only [sumBody, barrierPC, loadR]
  quiet
  trivial

/-- `sum_exprs_by_degree` calls nothing but itself, in a line that never runs. -/
theorem degreeBody_quiet (cs : List (Fr p)) (at' : Nat → Nat) : Quiet (degreeBody D cs at') := by
  have := dot_quiet
  simp only [degreeBody, barrierPC, loadR]
  quiet
  trivial

/-- `pair_wise_prod_by_degree` calls nothing but itself, in a line that never runs. -/
theorem productBody_quiet (nx ny : Nat) (ts : Nat → Nat) (xs ys : Nat → RegionName × Nat) :
    Quiet (productBody D nx ny ts xs ys) := by
  have := dot_quiet
  simp only [productBody, barrierPC, loadR]
  quiet
  trivial

/-- The helpers that an expression calls make no precompile call. -/
theorem callOf_quiet (g : Nat) : ∀ {e : DExpr (Fr p)}, ∀ h ∈ callOf D g e, Quiet h.inst
  | .const _, _, hm | .one, _, hm | .read _, _, hm => by simp [callOf] at hm
  | .neg a, h, hm => callOf_quiet g (e := a) h hm
  | .add a b, h, hm | .mul a b, h, hm =>
      (List.mem_append.mp hm).elim (callOf_quiet g h) (callOf_quiet g h)
  | .sum .., h, hm => by obtain rfl := List.mem_singleton.mp hm; exact sumBody_quiet D _ _
  | .pairs .., h, hm => by obtain rfl := List.mem_singleton.mp hm; exact degreeBody_quiet D _ _

/-- One line of an expression. -/
theorem lineOf_quiet {calls : List HelperCall} (h : ∀ c ∈ calls, Quiet c.inst) (k d : Nat)
    (e : PExpr) (s : String) : Quiet (lineOf k e s calls d).1 := by
  cases calls with
  | nil => simp only [lineOf]; split <;> quiet
  | cons c cs =>
      have := h c (by simp)
      simp only [lineOf]
      quiet

/-- A sum or a product of two expressions. -/
theorem binary_quiet {g : Nat} {o : Op3} {sgn : String} {a b : DExpr (Fr p)} {la lb : Nat → Lines}
    (h1 : ∀ k d, Quiet (la k d).1) (h2 : ∀ k d, Quiet (lb k d).1) (k d : Nat) :
    Quiet (binary D g o sgn a b la lb k d).1 := by
  have line : ∀ (e : DExpr (Fr p)) k d x s, Quiet (lineOf k x s (callOf D g e) d).1 :=
    fun e k d x s => lineOf_quiet (fun c hc => callOf_quiet D g c hc) k d x s
  unfold binary
  dsimp only
  split
  · exact (quiet_append _ _).mpr ⟨h1 _ _, line _ _ _ _ _⟩
  · split
    · exact (quiet_append _ _).mpr ⟨h2 _ _, line _ _ _ _ _⟩
    · exact (quiet_append _ _).mpr ⟨(quiet_append _ _).mpr ⟨h1 _ _, h2 _ _⟩,
        lineOf_quiet (by simp) _ _ _ _⟩

/-- **The lines of an expression make no precompile call.** -/
theorem gen_quiet (g : Nat) : ∀ (e : DExpr (Fr p)) (k d : Nat), Quiet (gen D g e k d).1
  | e, k, d => by
      -- Strategy: along the generator; each case is a list of lines of parts and one more line.
      rw [gen.eq_def]
      split
      · exact lineOf_quiet (fun c hc => callOf_quiet D g c hc) _ _ _ _
      · split
        · exact (quiet_append _ _).mpr ⟨gen_quiet g _ _ _, lineOf_quiet (by simp) _ _ _ _⟩
        · split
          · exact binary_quiet D (gen_quiet g _) (fun _ _ => quiet_nil) _ _
          · exact (quiet_append _ _).mpr ⟨(quiet_append _ _).mpr ⟨gen_quiet g _ _ _,
              gen_quiet g _ _ _⟩, lineOf_quiet (by simp) _ _ _ _⟩
        · exact binary_quiet D (gen_quiet g _) (gen_quiet g _) _ _
        · exact binary_quiet D (gen_quiet g _) (gen_quiet g _) _ _
        · exact quiet_nil
termination_by e => sizeOf e

/-- The function of an identity makes no precompile call. -/
theorem identity_quiet (j : Nat) (g : GateFn (Fr p)) : Quiet (identityPF D j g).body := by
  have := gen_quiet D g.gate g.expr.strip 0 0
  simp only [identityPF, identityBody, leavePC, foldPC']
  quiet

/-! ### The section -/

/-- A shifted vector is computed without a call. -/
theorem shift_quiet (v : Limbs (Fr p)) : (shiftPC D v).toACode.Quiet := by
  simp only [shiftPC, wordLoop]
  quiet

/-- A table is a call of `pair_wise_prod_by_degree`. -/
theorem table_quiet (t : Nat × Limbs (Fr p) × Limbs (Fr p)) : (tablePC D t).toACode.Quiet := by
  have := productBody_quiet D
  simp only [tablePC]
  quiet

/-- A call of a function whose body makes no precompile call. -/
theorem callPC_quiet {f : PFn} (h : Quiet f.body) : (callPC f).toACode.Quiet := by
  simp only [callPC]
  quiet

/-- What a gate needs is computed without a precompile call. -/
theorem before_quiet (g : Nat) : Quiet (beforeGate D g) := by
  simp only [beforeGate, quiet_append, quiet_map]
  exact ⟨fun v _ => shift_quiet D v, fun t _ => table_quiet D t⟩

/-- The sums are zeroed without a call. -/
theorem zero_quiet : (zeroPC D).toACode.Quiet := by
  simp only [zeroPC, wordLoop]
  split <;> quiet

/-- A vector is copied without a call. -/
theorem copy_quiet (v : Limbs (Fr p)) : Quiet (copyPC D v) := by
  simp only [copyPC, quiet_map]
  intro n _
  simp only [copyRunPC]
  split <;> quiet

/-- The calls of the gates' identities make no precompile call. -/
theorem gates_quiet : ∀ (l : List (GateFn (Fr p) × Nat)) (last : Option Nat),
    Quiet (gatesPC D last l)
  | [], _ => quiet_nil
  | (g, j) :: l, last => by
      have h1 := callPC_quiet (identity_quiet D j g)
      have h2 := before_quiet D g.gate
      have h3 := gates_quiet l (some g.gate)
      simp only [gatesPC, quiet_append, quiet_ite, quiet_prePC, quiet_cons, quiet_nil, and_true]
      exact ⟨⟨fun _ => h1, fun _ => ⟨h2, h1⟩⟩, h3⟩

/-- **The section makes no precompile call**, if the functions of the other identities make none. -/
theorem section_quiet {fams : List PFn} (h : ∀ f ∈ fams, Quiet f.body) :
    (sectionPC D fams).toACode.Quiet := by
  have h1 := gates_quiet D D.P.gates.zipIdx none
  have h2 := zero_quiet D
  have h3 := fun v (_ : v ∈ D.copied) => copy_quiet D v
  have h4 := fun f hf => callPC_quiet (h f hf)
  simp only [sectionPC, copiesPC, loadR, powersPC, resultPC]
  quiet
  exact ⟨h3, h4⟩

/-! ### The count of the calls -/

/-- **The count of the precompile calls goes through the section of the direct quotient.** -/
theorem block_sites (perm : PermPlan) (ls : List LookupPlan) (ts : List QTrash) (n : Nat) :
    sitesL [(directBlock D perm ls ts).section.code.toACode] n = some n :=
  QuietL.sites (cs := [(directBlock D perm ls ts).section.code.toACode])
    ⟨section_quiet D (families_quiet D perm ls ts), trivial⟩ n

/-! ### The name `r` -/

/-- **No line declares or assigns `r`.** (The names of a function that a line calls do not count:
    they are not the caller's.) -/
def Keeps (cs : List PCode) : Prop := ∀ c ∈ cs, "r" ∉ c.toACode.assigns

/-- The property of the lines is the one of the code. -/
theorem keeps_iff : ∀ {cs : List PCode}, Keeps cs ↔ "r" ∉ assignsL (toACodeL cs)
  | [] => by simp [Keeps, toACodeL, assignsL]
  | c :: cs => by
      have := keeps_iff (cs := cs)
      simp only [Keeps] at this
      simp [Keeps, toACodeL, assignsL, this]

/-- Two lists after each other. -/
theorem keeps_append {a b : List PCode} : Keeps (a ++ b) ↔ Keeps a ∧ Keeps b := by
  simp [Keeps, or_imp, forall_and]

/-- Comment lines do not matter. -/
theorem keeps_prePC {t : List Trivia} {a : List PCode} : Keeps (prePC t a) ↔ Keeps a := by
  cases a <;> simp [prePC, Keeps, PCode.toACode]

/-- A call without results assigns nothing. -/
theorem callPC_keeps (f : PFn) : "r" ∉ (callPC f).toACode.assigns := by
  simp [callPC, PCode.toACode, ACode.assigns]

/-- What a gate needs is computed in loops with a counter of their own, and in calls. -/
theorem before_keeps (g : Nat) : Keeps (beforeGate D g) := by
  refine keeps_append.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
    simp [shiftPC, wordLoop, PCode.toACode, ACode.assigns, toACodeL, assignsL]
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    simp [tablePC, PCode.toACode, ACode.assigns]

/-- The calls of the gates' identities assign nothing. -/
theorem gates_keeps : ∀ (l : List (GateFn (Fr p) × Nat)) (last : Option Nat),
    Keeps (gatesPC D last l)
  | [], _ => by simp [gatesPC, Keeps]
  | (g, j) :: l, last => by
      have h1 : Keeps [callPC (identityPF D j g)] := by simpa [Keeps] using callPC_keeps _
      rw [gatesPC, keeps_append]
      refine ⟨?_, gates_keeps l _⟩
      split
      · exact h1
      · exact keeps_prePC.mpr (keeps_append.mpr ⟨before_keeps D _, h1⟩)

/-- **The section neither declares nor assigns `r`.** -/
theorem section_keeps (fams : List PFn) : "r" ∉ (sectionPC D fams).toACode.assigns := by
  have h1 : Keeps (copiesPC D) := by
    refine keeps_prePC.mpr fun c hc => ?_
    obtain ⟨v, -, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hc
    simp only [copyRunPC]
    split <;> simp [PCode.toACode, ACode.assigns]
  have h2 : Keeps (fams.map callPC) := fun c hc => by
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hc
    exact callPC_keeps f
  have h3 : "r" ∉ (zeroPC D).toACode.assigns := by
    simp only [zeroPC, wordLoop]
    split <;> simp [PCode.toACode, ACode.assigns, toACodeL, assignsL]
  have h4 : "r" ∉ (powersPC D).toACode.assigns := by
    simp [powersPC, PCode.toACode, ACode.assigns, toACodeL, assignsL]
  have h5 : "r" ∉ (resultPC D).toACode.assigns := by simp [resultPC, PCode.toACode, ACode.assigns]
  rw [sectionPC]
  simp only [PCode.toACode, ACode.assigns]
  rw [← keeps_iff]
  refine keeps_append.mpr ⟨keeps_append.mpr ⟨keeps_append.mpr ⟨?_, h1⟩, ?_⟩,
    keeps_prePC.mpr (keeps_append.mpr ⟨keeps_append.mpr ⟨gates_keeps D _ _, h2⟩, ?_⟩)⟩
  · simp [Keeps, h3, PCode.toACode, ACode.assigns]
  · simp [Keeps, h4, loadR, PCode.toACode, ACode.assigns]
  · simpa [Keeps] using h5

end

end Midfall.Proofs.Coverage.Direct
