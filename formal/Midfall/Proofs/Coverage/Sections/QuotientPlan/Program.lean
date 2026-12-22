import Midfall.Proofs.Coverage.Sections.QuotientPlan.Choice

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Program: the second program is the first one, moved

## Purpose
Puts the files before together: when the first compilation succeeds and the addresses stay below
`0x10000`, the second compilation succeeds and gives the moved program with the same forms. Layer:
coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `quotientProgram_up`: **`quotientProgram` at moved addresses.**
* `gatesInRange_iff`; `gateExprs_total`; `gateIds_fits`; `toQL_up`.

## Proof strategy
The planner's test on the gates' addresses gives the range that `compile_up` and `allCandidates_up`
need: the addresses of the emitter's polynomials are those of the compiler's (`gateIds_poly`,
`lowerN_of_lower`).

## Assumptions
`hr`: the moved addresses are below `0x10000`. It is needed: the planner refuses them otherwise.

## Not covered
That the first compilation succeeds: `Condition.lean`.

## References
`Midfall/Gen/Plan/Quotient/Parts.lean` (`quotientProgram`, `gatesInRange`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2
open Midfall.Proofs.Quotient

section
variable {p : ℕ} {d : Nat} {cs : ConstraintSystem (Fr p)} {L L' : QLayout} {deg : Nat}
  {W W' : QWords}

/-! ### The range test -/

/-- The planner's test on the gates' addresses, as a statement. -/
theorem gatesInRange_iff {es : List NExpr} :
    gatesInRange es = .ok () ↔ ∀ a ∈ es.flatMap NExpr.addrs, InRange a := by
  unfold gatesInRange
  constructor
  · intro h a ha
    split at h
    · next hf =>
      have := List.find?_eq_none.1 hf a ha
      simpa [InRange] using this
    · cases h
  · intro h
    have : (es.flatMap NExpr.addrs).find? (fun a => decide ¬ (0x100 ≤ a ∧ a < 0x10000)) = none :=
      List.find?_eq_none.2 fun a ha => by simpa [InRange] using h a ha
    rw [this]

/-- The addresses of a moved expression are its addresses, moved. -/
theorem addrs_up (e : NExpr) : (e.up d).addrs = e.addrs.map (· + d) := by
  induction e with
  | const | selector => rfl
  | col k i rot w => cases w <;> rfl
  | neg a ih | scaled a c ih => exact ih
  | sum a b iha ihb | prod a b iha ihb =>
    simp only [NExpr.up, NExpr.addrs, iha, ihb, List.map_append]

/-- The gates' polynomials for the emitter with the moved table are the moved polynomials. -/
theorem gateExprs_up (h : MovedQ d W.toQLayout W'.toQLayout) :
    gateExprs cs W' = (gateExprs cs W).map (List.map (NExpr.up d)) :=
  mapM_up _ (fun e => by rw [lowerN_up h]; cases lowerN cs W.toQLayout e <;> rfl) _

/-! ### Every gate can be lowered for the emitter -/

/-- The compiler and the emitter lower the same polynomials. -/
theorem lowerN_of_lower {e : Expression (Fr p)} {x : QExpr (Fr p)} (hx : lower cs L e = .ok x) :
    ∃ y, lowerN cs L e = .ok y := by
  induction e generalizing x with
  | constant c => exact ⟨_, rfl⟩
  | selector s => cases hx
  | fixed q =>
    simp only [lower] at hx
    simp only [lowerN, queryN, evalWord]
    split at hx
    · next hq =>
      rw [ite_eq_left hq]
      split
      · exact ⟨_, rfl⟩
      · next hs =>
        rw [ite_eq_right hs] at hx
        cases ha : L.fixed q.columnIndex q.rotation.int with
        | none => rw [ha] at hx; cases hx
        | some a => exact ⟨_, rfl⟩
    · cases hx
  | advice q =>
    simp only [lower] at hx
    simp only [lowerN, queryN, evalWord]
    split at hx
    · next hq =>
      rw [ite_eq_left hq]
      cases ha : L.advice q.columnIndex q.rotation.int with
      | none => rw [ha] at hx; cases hx
      | some a => exact ⟨_, rfl⟩
    · cases hx
  | «instance» q =>
    simp only [lower] at hx
    simp only [lowerN, queryN, evalWord]
    split at hx
    · next hq =>
      rw [ite_eq_left hq]
      split
      · next hs =>
        rw [ite_eq_left hs] at hx
        cases ha : L.committed q.columnIndex q.rotation.int with
        | none => rw [ha] at hx; cases hx
        | some a => exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · cases hx
  | challenge c =>
    simp only [lower] at hx
    simp only [lowerN, queryN, evalWord]
    cases ha : L.challenge c.index with
    | none => rw [ha] at hx; cases hx
    | some a => exact ⟨_, rfl⟩
  | negated a ih | scaled a c ih =>
    obtain ⟨x', hx', -⟩ := bind_ok hx
    obtain ⟨y, hy⟩ := ih hx'
    simp only [lowerN, hy]; exact ⟨_, rfl⟩
  | sum a b iha ihb | product a b iha ihb =>
    obtain ⟨x1, hx1, hx⟩ := bind_ok hx
    obtain ⟨x2, hx2, -⟩ := bind_ok hx
    obtain ⟨y1, hy1⟩ := iha hx1
    obtain ⟨y2, hy2⟩ := ihb hx2
    simp only [lowerN, hy1, hy2]; exact ⟨_, rfl⟩

/-- Every polynomial of a gate has a form for the compiler, when all gates have. -/
theorem gateIds_poly {gs : List (GateId p)} (h : gateIds cs L = .ok gs) :
    ∀ G ∈ cs.gates.toList, ∀ e ∈ G.polys.toList, ∃ x, lower cs L e = .ok x := by
  obtain ⟨gss, h1, -⟩ := bind_ok h
  intro G hG e he
  obtain ⟨l, -, h2⟩ := mem_source (mapM_ok h1) G hG
  obtain ⟨t, -, h2⟩ := bind_ok h2
  obtain ⟨g, -, h3⟩ := mem_source (mapM_ok h2) e he
  obtain ⟨x, h4, -⟩ := bind_ok h3
  refine ⟨x, ?_⟩
  cases hl : lower cs L e with
  | error e => rw [hl] at h4; cases h4
  | ok y => rw [hl] at h4; cases h4; rfl

/-- The gates' polynomials can be read for the emitter when they can be read for the compiler: both
    look up the same evaluations. -/
theorem gateExprs_total {gs : List (GateId p)} (h : gateIds cs W.toQLayout = .ok gs) :
    ∃ es, gateExprs cs W = .ok es :=
  mapM_total fun e he => by
    obtain ⟨G, hG, he⟩ := List.mem_flatMap.1 he
    obtain ⟨x, hx⟩ := gateIds_poly h G hG e he
    obtain ⟨y, hy⟩ := lowerN_of_lower hx
    exact ⟨y, by rw [hy]; rfl⟩

/-- **What the gates' code reads fits when the emitter's words do.** -/
theorem gateIds_fits {gs : List (GateId p)} {es : List NExpr}
    (hg : gateIds cs W.toQLayout = .ok gs) (he : gateExprs cs W = .ok es)
    (h : ∀ e ∈ es, NFits d e) : ∀ g ∈ gs, g.expr.AllMem (Fits d) := by
  intro g hg'
  obtain ⟨G, hG, e, he', -, hx⟩ := gateIds_from hg g hg'
  obtain ⟨y, hy, hl⟩ := mem_source (mapM_ok he) e (List.mem_flatMap.2 ⟨G, hG, he'⟩)
  refine lower_fits hx (y := y) ?_ (h y hy)
  cases hl' : lowerN cs W.toQLayout e with
  | error e => rw [hl'] at hl; cases hl
  | ok z => rw [hl'] at hl; cases hl; rfl

/-! ### The program at the moved addresses -/

/-- **The second compilation gives the first program, moved**: the same instructions, constants,
    gaps, tails and forms, with every address `d` bytes higher; when the gates' addresses have two
    bytes also after the move (`hr`). -/
theorem quotientProgram_up (h : MovedQ d W.toQLayout W'.toQLayout) {P : Program p}
    {fs : List (Form × NExpr)} (hP : quotientProgram cs deg W = .ok (P, fs))
    (hr : ∀ es, gateExprs cs W = .ok es → ∀ a ∈ es.flatMap NExpr.addrs, a + d < 0x10000) :
    quotientProgram cs deg W' = .ok (P.up d, fs.map fun x => (x.1, x.2.up d)) := by
  obtain ⟨es, he, hP⟩ := bind_ok hP
  obtain ⟨⟨⟩, hR, hP⟩ := bind_ok hP
  obtain ⟨gs, hg, hP⟩ := bind_ok hP
  obtain ⟨ns, hn, hP⟩ := bind_ok hP
  obtain ⟨P', hc, hP⟩ := bind_ok hP
  cases hP
  have hR := gatesInRange_iff.1 hR
  have hR' : ∀ a ∈ es.flatMap NExpr.addrs, InRange a ∧ InRange (a + d) := fun a ha =>
    ⟨hR a ha, by have := (hR a ha).1; omega, hr es he a ha⟩
  have hN : ∀ e ∈ es, NFits d e := fun e he => nfits_of_addrs fun a ha =>
    hR' a (List.mem_flatMap.2 ⟨e, he, ha⟩)
  have hF := gateIds_fits hg he hN
  have h1 : gatesInRange (es.map (NExpr.up d)) = .ok () := by
    refine gatesInRange_iff.2 fun a ha => ?_
    obtain ⟨e', he', ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    rw [addrs_up] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact (hR' b (List.mem_flatMap.2 ⟨e, he, hb⟩)).2
  have h2 : chooseNative (gs.map (GateId.up d)) (es.map (NExpr.up d)) = .ok ns := by
    rw [← hn]; unfold chooseNative; rw [allCandidates_up hF hN]
  have h3 := compile_up h.toMovedL deg (formsOf gs.length ns) fun gs' hg' => by
    rw [hg] at hg'; cases hg'; exact hF
  rw [hc] at h3
  unfold quotientProgram
  rw [gateExprs_up h, he, gateIds_up h.toMovedL, hg]
  simp only [Except.map, bind, Except.bind, h1, h2, List.length_map, h3]
  congr 2
  rw [List.zip_map_right]
  rfl

/-- **The interpreter has every instruction of the moved program** when it has those of the
    program. -/
theorem toQL_up {c : List CInstr} {prog : List QInstr} (h : toQL c = some prog) :
    toQL (c.map (CInstr.up d)) = some (prog.map (QInstr.up d)) := by
  have h1 : ∀ i : CInstr, (i.up d).toQ = i.toQ.map (QInstr.up d) := fun i => by cases i <;> rfl
  induction c generalizing prog with
  | nil => cases h; rfl
  | cons i c ih =>
    unfold toQL at h ih ⊢
    rw [List.mapM_cons] at h
    rw [List.map_cons, List.mapM_cons, h1]
    cases hi : i.toQ with
    | none => rw [hi] at h; cases h
    | some q =>
      cases hc : c.mapM CInstr.toQ with
      | none => rw [hi, hc] at h; cases h
      | some qs => rw [hi, hc] at h; cases h; rw [ih hc]; rfl

end

end Midfall.Proofs.Coverage.QuotientPlan
