import Midfall.Gen.Plan.Direct.Section
import Midfall.Proofs.Algebra.Stages.Direct.Store
import Midfall.Proofs.Algebra.Stages.Quotient.Prologue
import Midfall.Proofs.Quotient.Direct.Neighbours

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Prepare: the vectors and tables are written

## Purpose
Before the gates are evaluated, the section copies vectors whose limbs are not neighbours, adds a
constant to all limbs of a vector, and makes tables of products. Each of these pieces writes one
area. This file proves that the area then has its values, and that nothing else has changed. Layer:
algebra (SPEC §10).

## Main definitions
* `Makes a cs`: **the lines `cs` write the area `a`** and nothing else.
* `Plain`: the evaluations, the modulus and all copied vectors are in memory.
* `AddrOk`: an address is 0 or one of the region `data`.

## Main statements
* `makes_all`: a list of such pieces writes all their areas.
* `copy_makes`: the copy of a vector. `copies_sem`: **all copies.**
* `shift_makes`: a shifted vector. `table_makes`: a table of products.

## Proof strategy
An area has its values limb by limb. The copy goes through the runs of neighbours: a run is copied
by one instruction, and `runLens_step` says that the words it reads are those of its limbs. The
other two are a loop with the invariant "the first `k` words are written", and the theorem on the
helper (`productBody_sem`). What a piece reads is in areas that it does not write.

## Assumptions
The program is `Clean`; the addresses fit (`Room`).

## Not covered
That every area is written before it is read: `Stages/Direct/Gates.lean`.

## References
`Midfall/Gen/Plan/Direct/Section.lean` (`copyPC`, `shiftPC`, `tablePC`); PLAN §3, decision 107;
ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen.Direct Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Proofs.Quotient.Direct
open Midfall.Assumptions (r)

section
variable (C : Ctx) (env : ExecEnv) (ω : Oracle) (D : Placed r) (ρ : Read → Scal)

/-- **The lines `cs` write the area `a`**: from variables with `I` and a store with `Pre` they end
    normally with the same variables; the area has its values; no other slot has changed. -/
def Makes (I : Vars → Prop) (Pre : Store → Prop) (a : Area Scal) (cs : List PCode) : Prop :=
  ∀ V σ, I V → Pre σ →
    RunsTo (semL C env ω (toACodeL cs)) (AreaW D a) (fun V' σ' => V' = V ∧ Made D ρ a σ') V σ

/-- **The evaluations, the modulus and all copied vectors are in memory.** -/
structure Plain (σ : Store) : Prop extends Base D ρ σ where
  /-- The copies. -/
  copied : ∀ v ∈ D.copied, Made D ρ (.vec v) σ

/-- **An address is 0 or one of the region `data`**, which starts after the first two words of
    memory. (An evaluation that the proof does not have gets the address 0; no gate reads it.) -/
structure AddrOk : Prop where
  /-- Where the region starts. -/
  base : 32 < D.A.dataBase
  /-- The addresses. -/
  addr : ∀ s, D.addr s = 0 ∨ D.A.dataBase ≤ D.addr s

end

section
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {D : Placed r} {ρ : Read → Scal}
  {I : Vars → Prop} {Pre : Store → Prop}

/-! ### Lists of pieces -/

/-- **A list of pieces writes all their areas**, keeps every area that was written before, and
    changes nothing else.

    `hk`: no piece changes what the pieces read. -/
theorem makes_all {A : Type} (area : A → Area Scal) (c : A → List PCode) : ∀ (l : List A),
    (∀ x ∈ l, area x ∈ D.areas ∧ Makes C env ω D ρ I Pre (area x) (c x) ∧
      ∀ σ σ' : Store, (∀ s, ¬ AreaW D (area x) s → σ' s = σ s) → Pre σ → Pre σ') →
    ∀ V σ, I V → Pre σ → ∃ σ', semL C env ω (toACodeL (l.flatMap c)) V σ = .next V σ' ∧ Pre σ' ∧
      (∀ x ∈ l, Made D ρ (area x) σ') ∧ (∀ b ∈ D.areas, Made D ρ b σ → Made D ρ b σ') ∧
      ∀ s, (∀ x ∈ l, ¬ AreaW D (area x) s) → σ' s = σ s
  | [], _, V, σ, _, hp => ⟨σ, by simp [toACodeL, semL], hp, by simp, fun _ _ h => h, fun _ _ => rfl⟩
  | x :: l, h, V, σ, hV, hp => by
      obtain ⟨ha, hm, hk⟩ := h x (List.mem_cons_self ..)
      obtain ⟨_, σ₁, e₁, ⟨hV₁, m₁⟩, f₁⟩ := hm V σ hV hp
      rw [hV₁] at e₁
      obtain ⟨σ₂, e₂, p₂, m₂, k₂, f₂⟩ := makes_all area c l
        (fun y hy => h y (List.mem_cons_of_mem _ hy)) V σ₁ hV (hk σ σ₁ f₁ hp)
      refine ⟨σ₂, ?_, p₂, ?_, fun b hb hB => k₂ b hb ?_, fun s hs => ?_⟩
      · rw [List.flatMap_cons, toACodeL_append, semL_append_next _ e₁, e₂]
      · simp only [List.forall_mem_cons]
        exact ⟨k₂ _ ha m₁, m₂⟩
      · by_cases hab : area x = b
        · exact hab ▸ m₁
        · exact hB.other ha hb hab f₁
      · rw [f₂ s fun y hy => hs y (List.mem_cons_of_mem _ hy), f₁ s (hs x (List.mem_cons_self ..))]

/-- Writing an area that is not a copy keeps `Plain`. -/
theorem Plain.area {a : Area Scal} (ha : a ∈ D.areas) (hn : ∀ v ∈ D.copied, a ≠ .vec v)
    {σ σ' : Store} (hf : ∀ s, ¬ AreaW D a s → σ' s = σ s) (h : Plain D ρ σ) : Plain D ρ σ' :=
  ⟨h.toBase.area hf, fun v hv => (h.copied v hv).other ha (copied_spec hv).2.2 (hn v hv) hf⟩

/-- A listed vector without a shift has its words. -/
theorem Plain.limbs {σ : Store} (h : Plain D ρ σ) {v : Limbs Scal} (hv : v ∈ D.P.vectors)
    (hs : v.shift = none) : LimbsOk D ρ v σ :=
  limbs_ok h.toBase ((plain_area hv hs).imp_right (h.copied v))

/-- **The words of a vector are not in an area** that is not its own. -/
theorem limb_not_area {a : Area Scal} (ha : a ∈ D.areas) {v : Limbs Scal} (hv : v ∈ D.P.vectors)
    (hs : v.shift = none) (hn : a ≠ .vec v) {i : Nat} (hi : i < v.len) :
    ¬ AreaW D a (.mem (D.limbAt v i).1 (D.limbAt v i).2) := by
  rcases plain_area hv hs with h | h
  · simp only [Placed.limbAt, h, ite_true]
    exact areaW_other (by decide) _
  · obtain ⟨h1, -, h2⟩ := copied_spec h
    simp only [Placed.limbAt, h1, Bool.false_eq_true, ite_false]
    rintro ⟨j, hj, e⟩
    have := area_apart D ha h2 hn
    have hi' : i < (Area.vec v).size := hi
    simp only [Slot.mem.injEq, true_and] at e
    omega

/-! ### Copies -/

/-- Limbs with neighbouring addresses are in neighbouring words. -/
theorem data_step (hA : AddrOk D) {v : Limbs Scal} {i n : Nat}
    (h : ∀ j < n, D.addr (v.read (i + j)) = D.addr (v.read i) + 32 * j) {j : Nat} (hj : j < n) :
    D.dataAt (v.read (i + j)) = D.dataAt (v.read i) + j := by
  -- Strategy: if there are two limbs, the first address is not 0, because 32 is no address.
  cases j with
  | zero => rfl
  | succ j =>
      have h1 := h 1 (by omega)
      have hb := hA.base
      have h2 := hA.addr (v.read i)
      have h3 := hA.addr (v.read (i + 1))
      simp only [Placed.dataAt, dataIx, h (j + 1) hj]
      omega

/-- **The copy of a run of limbs.** -/
theorem copyRun_sem (hA : AddrOk D) {v : Limbs Scal} {i n : Nat} (hn : 0 < n)
    (h : ∀ j < n, D.addr (v.read (i + j)) = D.addr (v.read i) + 32 * j) (V : Vars) (σ : Store) :
    ∃ σ', (copyRunPC D v i n).toACode.sem C env ω V σ = .next V σ' ∧
      (∀ j < n, σ' (.mem .msm (D.areaAt (.vec v) + (i + j))) =
        σ (.mem .data (D.dataAt (v.read (i + j))))) ∧
      ∀ s, (∀ j < n, s ≠ .mem .msm (D.areaAt (.vec v) + (i + j))) → σ' s = σ s := by
  by_cases h1 : n = 1
  · subst h1
    refine ⟨σ.set (.mem .msm (D.areaAt (.vec v) + i)) (σ (.mem .data (D.dataAt (v.read i)))),
      by simp [copyRunPC, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval], fun j hj => ?_,
      fun s hs => ?_⟩
    · obtain rfl : j = 0 := by omega
      simp [Store.set]
    · simp [Store.set, show s ≠ .mem .msm (D.areaAt (.vec v) + i) from hs 0 (by omega)]
  · refine ⟨Store.setM σ .msm (D.areaAt (.vec v) + i) .data (D.dataAt (v.read i)) n,
      by simp [copyRunPC, h1, PCode.toACode, ACode.sem], fun j hj => ?_, fun s hs => ?_⟩
    · rw [data_step hA h hj]
      simp only [Store.setM]
      rw [ite_eq_left ⟨trivial, by omega, by omega⟩]
      congr 2; omega
    · cases s with
      | mem q k =>
          simp only [Store.setM]
          rw [ite_eq_right]
          rintro ⟨rfl, h2, h3⟩
          exact hs (k - (D.areaAt (.vec v) + i)) (by omega) (by congr 1; omega)
      | _ => rfl

/-- **The copy of a vector writes its area.** -/
theorem copy_makes (hA : AddrOk D) {v : Limbs Scal} (hv : v ∈ D.copied) :
    Makes C env ω D ρ (fun _ => True) (Base D ρ) (.vec v) (copyPC D v) := by
  -- Strategy: induction on the runs that are still to be copied; the runs before them have made
  -- the first `ms.sum` limbs.
  intro V σ₀ _ hb₀
  have hs := (copied_spec hv).2.1
  let l := (List.range v.len).map fun i => D.addr (v.read i)
  have hl : (runLens l).sum = v.len := by rw [runLens_sum]; simp [l]
  have key : ∀ (ns ms : List Nat), runLens l = ms ++ ns → ∀ σ,
      (∀ i < ms.sum, σ (.mem .msm (D.areaAt (.vec v) + i)) = wd (v.den ρ i)) →
      (∀ s, ¬ AreaW D (.vec v) s → σ s = σ₀ s) →
      ∃ σ', semL C env ω (toACodeL ((ns.zipIdx ms.length).map fun n =>
        copyRunPC D v ((runLens l).take n.2).sum n.1)) V σ = .next V σ' ∧
        (∀ i < v.len, σ' (.mem .msm (D.areaAt (.vec v) + i)) = wd (v.den ρ i)) ∧
        ∀ s, ¬ AreaW D (.vec v) s → σ' s = σ₀ s := by
    intro ns
    induction ns with
    | nil =>
        intro ms h σ hm hf
        rw [List.append_nil] at h
        rw [← h, hl] at hm
        exact ⟨σ, by simp [toACodeL, semL], hm, hf⟩
    | cons n ns ih =>
        intro ms h σ hm hf
        have hlen : ms.sum + n ≤ v.len := by
          rw [← hl, h, List.sum_append, List.sum_cons]; omega
        have hw : ((runLens l).take ms.length).sum = ms.sum := by rw [h]; simp
        have h0 : n ≠ 0 := runLens_pos l n (by rw [h]; simp)
        have hstep : ∀ j < n, D.addr (v.read (ms.sum + j)) = D.addr (v.read ms.sum) + 32 * j := by
          intro j hj
          obtain ⟨a, h1, h2⟩ := runLens_step l h j hj
          have h3 : l[ms.sum]? = some (D.addr (v.read ms.sum)) := by
            simp [l, List.getElem?_map, List.getElem?_range (show ms.sum < v.len by omega)]
          have h4 : l[ms.sum + j]? = some (D.addr (v.read (ms.sum + j))) := by
            simp [l, List.getElem?_map, List.getElem?_range (show ms.sum + j < v.len by omega)]
          rw [h3] at h1; rw [h4] at h2
          rw [Option.some.inj h2, Option.some.inj h1]
        obtain ⟨σ₁, e₁, m₁, f₁⟩ := copyRun_sem (C := C) (env := env) (ω := ω) hA
          (Nat.pos_of_ne_zero h0) hstep V σ
        have hf₁ : ∀ s, ¬ AreaW D (.vec v) s → σ₁ s = σ₀ s := fun s hs' =>
          (f₁ s fun j hj he => hs' ⟨ms.sum + j, by simp only [Area.size]; omega, he⟩).trans
            (hf s hs')
        have hm₁ : ∀ i < (ms ++ [n]).sum,
            σ₁ (.mem .msm (D.areaAt (.vec v) + i)) = wd (v.den ρ i) := by
          intro i hi
          rw [List.sum_append, List.sum_singleton] at hi
          by_cases hi' : i < ms.sum
          · rw [f₁ _ fun j _ he => by simp only [Slot.mem.injEq, true_and] at he; omega, hm i hi']
          · have h1 := m₁ (i - ms.sum) (by omega)
            rw [show ms.sum + (i - ms.sum) = i by omega] at h1
            rw [h1, hf _ (areaW_other (by decide) _), hb₀.reads, Limbs.den, hs, Option.getD_none,
              add_zero]
        obtain ⟨σ₂, e₂, m₂, f₂⟩ := ih (ms ++ [n]) (by rw [h]; simp) σ₁ hm₁ hf₁
        refine ⟨σ₂, ?_, m₂, f₂⟩
        simp only [List.zipIdx_cons, List.map_cons, toACodeL, hw]
        rw [semL_cons_next _ e₁]
        simpa using e₂
  obtain ⟨σ', e, h1, h2⟩ :=
    key (runLens l) [] rfl σ₀ (fun i hi => absurd hi (Nat.not_lt_zero i)) fun _ _ => rfl
  exact ⟨V, σ', e, ⟨rfl, h1⟩, h2⟩

/-- **All vectors that need a copy are copied**, and nothing else changes. -/
theorem copies_sem (hA : AddrOk D) (V : Vars) {σ : Store} (hb : Base D ρ σ) :
    ∃ σ', semL C env ω (toACodeL (copiesPC D)) V σ = .next V σ' ∧ Plain D ρ σ' ∧
      ∀ s, (∀ i, s ≠ .mem .msm i) → σ' s = σ s := by
  obtain ⟨σ', e, h1, h2, -, h4⟩ := makes_all (C := C) (env := env) (ω := ω) (D := D) (ρ := ρ)
    (I := fun _ => True) (Pre := Base D ρ) (fun v => .vec v) (copyPC D) D.copied
    (fun v hv => ⟨(copied_spec hv).2.2, copy_makes hA hv, fun _ _ hf h => h.area hf⟩) V σ trivial hb
  refine ⟨σ', by rw [copiesPC, Qvm.toACodeL_prePC, e], ⟨h1, h2⟩, fun s hs => h4 s ?_⟩
  rintro v - ⟨i, -, rfl⟩
  exact hs _ rfl

/-! ### Shifted vectors -/

/-- A constant's word. -/
theorem constPX_eval (c : Scal) (V : Vars) (σ : Store) :
    (constPX D c).toAExpr.eval env V σ = wd c := by unfold constPX; split <;> rfl

/-- **The loop for a shifted vector writes its area.** -/
theorem shift_makes (hP : Clean D.P) {v : Limbs Scal} (hv : v ∈ D.P.shifted) :
    Makes C env ω D ρ (fun V => look V "q_r" = some rW) (Plain D ρ) (.vec v) [shiftPC D v] := by
  -- Strategy: the invariant: the first `k` words are written, all other slots are as before. The
  -- vector without the shift is in no word of the area.
  intro V σ hr hp
  refine ⟨V, ?_⟩
  obtain ⟨hs, hb⟩ := hP.shifted_base hv
  have ha := shift_area hv
  have hn : ∀ w : Limbs Scal, w.shift = none → Area.vec v ≠ .vec w := by
    rintro w hw h
    cases h
    rw [hw] at hs; exact absurd hs (by simp)
  simp only [toACodeL, shiftPC, wordLoop, PCode.toACode, semL_single]
  refine forN_keep (fun k V' σ' => (∃ w, V' = ("q_i", w) :: V) ∧
      (∀ i < k, σ' (.mem .msm (D.areaAt (.vec v) + i)) = wd (v.den ρ i)) ∧
      ∀ s, ¬ AreaW D (.vec v) s → σ' s = σ s)
    (by simp only [semL, ACode.sem]; rfl) ⟨⟨_, rfl⟩, by simp, fun _ _ => rfl⟩
    (fun k hk V' σ' ⟨⟨w, hV⟩, h1, h2⟩ => ?_) fun W τ ⟨⟨w, hW⟩, h⟩ =>
      ⟨by simp [hW, restoreV], ⟨trivial, h.1⟩, h.2⟩
  subst hV
  have hw := (hp.area ha (fun u hu => hn u (copied_spec hu).2.1) h2).limbs hb rfl k hk
  refine ⟨("q_i", Op2.add.eval w 32) :: V,
    σ'.set (.mem .msm (D.areaAt (.vec v) + k)) (wd (v.den ρ k)), ?_, ⟨_, rfl⟩, fun i hi => ?_,
    fun s hs' => ?_⟩
  · have hc := constPX_eval (env := env) (D := D) (v.shift.getD 0) (("q_i", w) :: V) σ'
    have hd : v.base.den ρ k + v.shift.getD 0 = v.den ρ k := by
      simp [Limbs.den, Limbs.base, Limbs.read]
    simp [iterStep, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset, restoreV, hr, hw,
      hc, wd_add, hd]
  · by_cases h : i = k
    · simp [Store.set, h]
    · simpa [Store.set, h] using h1 i (by omega)
  · have : s ≠ .mem .msm (D.areaAt (.vec v) + k) := fun h => hs' ⟨k, hk, h⟩
    simpa [Store.set, this] using h2 s hs'

/-! ### Tables -/

/-- **The call for a table of products writes its area.** -/
theorem table_makes (hF : HelpersIn C.F D) (hR : Room D) {g : Nat} {x y : Limbs Scal}
    (ht : (g, x, y) ∈ D.P.tables) (hx : x.shift = none ∧ x ∈ D.P.vectors)
    (hy : y.shift = none ∧ y ∈ D.P.vectors) :
    Makes C env ω D ρ (fun _ => True) (Plain D ρ) (.tab (g, x, y)) [tablePC D (g, x, y)] := by
  -- Strategy: the theorem on the helper's body; the vectors' words are in no word of the table.
  intro V σ _ hp
  have ha := table_area ht
  obtain ⟨b, hs⟩ := productPF_sig (D := D) (x.len, y.len)
  have hf := hF.product _ (productSize_mem ht)
  rw [hs] at hf
  have hd : ∀ v : Limbs Scal, v.shift = none ∧ v ∈ D.P.vectors →
      ∀ k < x.len + y.len - 1, ∀ i < v.len, D.limbAt v i ≠ (.msm, D.tableAt (g, x, y) k) := by
    intro v hv k hk i hi e
    refine limb_not_area ha hv.2 hv.1 (by simp) hi ⟨k, hk, ?_⟩
    rw [e]; rfl
  obtain ⟨σ', e, h1, h2⟩ := productBody_sem (C := C) (env := env) (ω := ω) (D := D)
    (ts := D.tableAt (g, x, y)) (a₁ := BitVec.ofNat 256 (D.tableAddr (g, x, y)))
    (a₂ := BitVec.ofNat 256 (D.vecAddr x)) (a₃ := BitVec.ofNat 256 (D.vecAddr y)) hp.modulus
    (hp.limbs hx.2 hx.1) (hp.limbs hy.2 hy.1)
    (fun j k h => by simp only [Placed.tableAt] at h; omega) (hd _ hx) (hd _ hy)
    (areaAddr_ne hR ha)
  refine ⟨V, σ', ?_, ⟨rfl, fun k hk => (h1 k hk).trans (by rw [entry_tableDen]; rfl)⟩, fun s hs =>
    h2 s fun k hk h => hs ⟨k, hk, h⟩⟩
  simp only [toACodeL, tablePC, PCode.toACode, semL_single, ACode.sem, hf]
  have he : fnEnv ⟨["t", "xs", "ys"], [], b⟩ (List.map (AExpr.eval env V σ)
      ([pn (tableName (g, x, y)) (D.tableAddr (g, x, y)), vecPX D x, vecPX D y].map
        PExpr.toAExpr)) = [("t", BitVec.ofNat 256 (D.tableAddr (g, x, y))),
        ("xs", BitVec.ofNat 256 (D.vecAddr x)), ("ys", BitVec.ofNat 256 (D.vecAddr y))] := by
    simp [fnEnv, vecPX, PExpr.toAExpr, AExpr.eval]
  rw [he, e]
  simp [vsetMany]

end

end Midfall.Proofs.Algebra.Stages.Direct
