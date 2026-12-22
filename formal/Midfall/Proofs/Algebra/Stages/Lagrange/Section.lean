import Midfall.Proofs.Algebra.Stages.Lagrange.Calm
import Midfall.Proofs.Algebra.Stages.Lagrange.Denominators
import Midfall.Proofs.Algebra.Stages.Scope

/-!
# Midfall.Proofs.Algebra.Stages.Lagrange.Section: the Lagrange block computes `lagrangeT`

## Purpose
Put the six pieces of the Lagrange block together. The result is the section's theorem in a form
that speaks of the domain only: no planner, no calldata format. `Lagrange/Refines.lean` adds the
planner. Layer: algebra (SPEC §10), part 1, group W3 of docs/STAGES.md.

## Main definitions
* `lagBody P s`: the code of the block, without the braces and the test after it.

## Main statements
* `lagrangeT_eq`: outside the domain, the values that the pieces leave are `lagrangeT`.
* `lagrange_inside`: for `x^n = 1` the section is rejected.
* `lagrange_outside`: for `x^n ≠ 1` it leaves the six values.
* `lagrange_section`: **the section computes `lagrangeT`**: both cases in one.

## Proof strategy
Each piece has its theorem (`xPow_sem`, `denominators_sem`, `values_sem`, `lBlind_sem`,
`instanceEval_sem`, `results_sem`), with the variables between the pieces written as lists
(`lagV1 … lagV5`). They are chained with `semL_append_next`. At the end the block drops its own
variables (`restoreV_own`), so the caller's variables are unchanged. If `x^n = 1` the inversion
says 0, and the later pieces run on unknown words: `calm_next` says that they still end normally and
keep `success = 0`, and then the test after the block rejects.

## Assumptions
`HonestPrecompiles`, for one call of `0x05` (`denominators_sem`).

## Not covered
That `lagrangeT` is what the Reference computes (`lagrange_values`, `Stages/Entry/Lagrange.lean`);
that the planner gives the hypotheses about the domain (`domain_of_plan`).

## References
`Midfall/Ir/Blocks/Lagrange.lean` (the code), `Stages/Early.lean` (`lagrangeT`),
`Stages/EarlyRel.lean` (`LagrIn`, `RepLagr`, `lagrangeW`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Gen (Plan ThetaSlot)

/-! ### Variables and slots -/

/-- The table's entries are the slots after `X_N_MPTR`. -/
theorem slot_tab (p : Plan) (e : ℕ) (s : ThetaSlot) (h : s.word = 26 + e) :
    slotIx p s = p.lagrange.tab e := by
  show (p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * s.word -
      p.layout.challengeMptr) / 32 =
    (p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * 26 -
      p.layout.challengeMptr) / 32 + e
  omega

/-- **What the block computes is `lagrangeT`**: unfolding the definitions. -/
theorem lagrangeT_eq {p : Plan} {G : Type} {vk : VerifyingKey (Fr r) G} {inst : Array (Fr r)}
    {rd : Reads (Fr r) G} (h : rd.x ^ 2 ^ p.lagrange.k ≠ 1) (v : ℕ → Fr r)
    (hv : v = fun e => (rd.x ^ 2 ^ p.lagrange.k - 1) * ((2 ^ p.lagrange.k : ℕ) : Fr r)⁻¹ *
      ((rd.x - rowRootT vk.domain.omega vk.domain.omegaInv p.lagrange.numNegLagranges e)⁻¹ *
        rowRootT vk.domain.omega vk.domain.omegaInv p.lagrange.numNegLagranges e)) :
    lagrangeT p vk inst rd = some
      { xn := rd.x ^ 2 ^ p.lagrange.k
        l0 := v p.lagrange.numNegLagranges
        lLast := v 0
        lBlind := ((List.range (p.lagrange.numNegLagranges - 1)).map fun j => v (1 + j)).sum
        instEval := (inst.toList.zipIdx.map fun a =>
          v (p.lagrange.numNegLagranges + a.2) * a.1).sum } := by
  subst hv
  unfold lagrangeT lagrangeValuesT
  rw [ite_eq_right h]
  rfl

/-! ### The code of the section -/

/-- The six pieces of the Lagrange block, in order, without the braces around them. -/
def lagBody (P : LagrangePlan) (s : ℕ) : List ACode :=
  toACodeL (xPowPC P) ++ (toACodeL (denominatorsPC P s) ++
    toACodeL (lagrangeValuesPC P ++ lBlindPC P ++ instanceEvalPC P ++ lagrangeResultsPC P))

/-- The section is the block and the test of `success`. -/
theorem lagrangePC_toACode (P : LagrangePlan) (s : ℕ) :
    toACodeL (lagrangePC P s) = [.block (lagBody P s), requireSuccessP] := by
  have h : toACodeL (xPowPC P ++ denominatorsPC P s ++ lagrangeValuesPC P ++ lBlindPC P ++
      instanceEvalPC P ++ lagrangeResultsPC P) = lagBody P s := by
    simp only [lagBody, toACodeL_append, List.append_assoc]
  rw [← h]
  rfl

/-- **A block that ends with `success = 0` is followed by a rejection.** -/
theorem block_reject {C : Ctx} {env : ExecEnv} {ω : Oracle} {B : List ACode} {V V' : Vars}
    {σ σ' : Store} (h : (ACode.block B).sem C env ω V σ = .next V' σ')
    (hs : look V' "success" = some 0) :
    semL C env ω [.block B, requireSuccessP] V σ = .reject := by
  rw [semL_cons_next _ h]
  simp [requireSuccessP, semL, ACode.sem, AExpr.eval, av, hs, Op1.eval, blockRes,
    YulSemantics.EVM.b2w]

/-- **A block that ends with `success = 1` is followed by nothing.** -/
theorem block_pass {C : Ctx} {env : ExecEnv} {ω : Oracle} {B : List ACode} {V V' : Vars}
    {σ σ' : Store} (h : (ACode.block B).sem C env ω V σ = .next V' σ')
    (hs : look V' "success" = some 1) :
    semL C env ω [.block B, requireSuccessP] V σ = .next V' σ' := by
  rw [semL_cons_next _ h]
  simp [requireSuccessP, semL, ACode.sem, AExpr.eval, av, hs, Op1.eval, YulSemantics.EVM.b2w]

/-- A slot that the section does not write is in none of the three ranges that its pieces write. -/
theorem lagrangeW_ranges {p : Plan} {k : Slot} (hk : ¬ lagrangeW p k) :
    ¬ cells "data" (p.lagrange.tab 0) (p.lagrange.den + 1) k ∧
      ¬ cells "inv" 0 (p.lagrange.den + 5) k ∧ ¬ cells "data" (p.lagrange.tab 0) 6 k := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    exact hk (.inl ⟨j, by omega, by show _ = Slot.mem "data" (_ + j); rfl⟩)
  · rintro ⟨j, hj, rfl⟩
    exact hk (.inr ⟨j, hj, by rw [Nat.zero_add]⟩)
  · rintro ⟨j, hj, rfl⟩
    exact hk (.inl ⟨j, by omega, by show _ = Slot.mem "data" (_ + j); rfl⟩)

/-! ### `x` inside the domain -/

/-- **Seven variables in front of the caller's**: if a list has the names that `lagV2` puts in front
    of `V`, and `success` is 0 in it, then `success` is still 0 without the first seven. -/
theorem look_drop_lagV2 (P : LagrangePlan) (x om : Fr r) (V V₀ : Vars)
    (hlen : V₀.length = V.length + 7)
    (hnames : V₀.map Prod.fst = (lagV2 P x om V).map Prod.fst) (hs : look V₀ "success" = some 0) :
    look (V₀.drop 7) "success" = some 0 := by
  match V₀, hlen, hnames, hs with
  | a :: b :: c :: d :: e :: f :: g :: W, _, hnames, hs =>
    simp only [lagV2, lagV1, List.map_cons, List.cons.injEq] at hnames
    obtain ⟨ha, hb, hc, hd, he, hf, hg, -⟩ := hnames
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
    obtain ⟨d1, d2⟩ := d; obtain ⟨e1, e2⟩ := e; obtain ⟨f1, f2⟩ := f
    obtain ⟨g1, g2⟩ := g
    simp only at ha hb hc hd he hf hg
    subst ha hb hc hd he hf hg
    simpa [look_cons] using hs

/-- **For `x` in the domain the section is rejected.**

    In words: the first piece ends normally, and the inversion says 0 (`h2`, from
    `denominators_sem`). The other pieces end normally on whatever words are there and do not touch
    `success` (`calm_next`), so the test after the block rejects. Used by `lagrange_section`. -/
theorem lagrange_inside {C : Ctx} {env : ExecEnv} {ω : Oracle} (P : LagrangePlan) (s : ℕ)
    (x om : Fr r) (V : Vars) (σ σ₂ : Store) (hs : look V "success" = some 1)
    (h1 : semL C env ω (toACodeL (xPowPC P)) V σ = .next (lagV1 P x V) σ)
    (h2 : semL C env ω (toACodeL (denominatorsPC P s)) (lagV1 P x V) σ =
      .next (vset (lagV2 P x om V) "success" 0) σ₂) :
    semL C env ω (toACodeL (lagrangePC P s)) V σ = .reject := by
  obtain ⟨D, σ₃, h3, -, D₀, V₀, rfl, hnames, hs0⟩ := calm_next (C := C) (env := env)
    (ω := ω) P (vset (lagV2 P x om V) "success" 0) σ₂
    (look_vset_same _ _ _ (by
      simp only [lagV2, lagV1, List.map_cons, List.mem_cons]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (mem_of_look hs)))))))))
  rw [vset_names] at hnames
  have hlen : V₀.length = V.length + 7 := by
    have := congrArg List.length hnames
    simpa [lagV2, lagV1] using this
  have hdrop : restoreV V (D₀ ++ V₀) = V₀.drop 7 := by
    rw [restoreV, List.length_append, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1; omega
  have hB : ACode.sem C env ω (.block (lagBody P s)) V σ = .next (V₀.drop 7) σ₃ := by
    rw [ACode.sem, lagBody, semL_append_next _ h1, semL_append_next _ h2, h3, blockRes_next, hdrop]
  rw [lagrangePC_toACode]
  exact block_reject hB (look_drop_lagV2 P x om V V₀ hlen hnames hs0)

/-! ### `x` outside the domain -/

/-- The value of entry `e` of the table, as the block computes it: `(x^n - 1)/n · root/(x - root)`,
    for the root of entry `e`. -/
def lagVal (P : LagrangePlan) (x om omi : Fr r) (e : ℕ) : Fr r :=
  (x ^ 2 ^ P.k - 1) * ((2 ^ P.k : ℕ) : Fr r)⁻¹ *
    ((x - rowRootT om omi P.numNegLagranges e)⁻¹ * rowRootT om omi P.numNegLagranges e)

/-- **For `x` outside the domain the pieces leave the six values.**

    In words: after the inversion (`h2`, `hinv`, `hlast`) the last four pieces run in order. The
    section ends normally with the caller's variables; the first six entries of the table hold
    `x^n`, `(x^n-1)⁻¹`, the value of the last usable row, the sum over the blinding rows, the value
    of row 0 and the evaluation of the public inputs; only the table has changed since the
    inversion. Used by `lagrange_section`. -/
theorem lagrange_outside {C : Ctx} {env : ExecEnv} {ω : Oracle} (P : LagrangePlan) (s : ℕ)
    (hl : 2 ≤ P.numNegLagranges) (x om omi : Fr r) (inst : List (Fr r))
    (hn : inst.length = P.numInstances) (hb : P.instanceCptr + 32 * P.numInstances < 2 ^ 256)
    (hi : ∀ j < P.numInstances,
      wordFrom env.calldata (P.instanceCptr + 32 * j) = wd (inst.getD j 0))
    (V : Vars) (σ σ₂ : Store) (hV : Flags V)
    (h1 : semL C env ω (toACodeL (xPowPC P)) V σ = .next (lagV1 P x V) σ)
    (h2 : semL C env ω (toACodeL (denominatorsPC P s)) (lagV1 P x V) σ = .next (lagV2 P x om V) σ₂)
    (h3 : σ₂ (.mem "vk" 3) = wd ((2 ^ P.k : ℕ) : Fr r)⁻¹)
    (h6 : σ₂ (.mem "vk" 6) = wd (omi ^ P.numNegLagranges))
    (hinv : TabIs P (fun e => (x - rowRootT om omi P.numNegLagranges e)⁻¹) σ₂)
    (hlast : σ₂ (.mem "data" (P.tab P.den)) = wd (x ^ 2 ^ P.k - 1)⁻¹) :
    ∃ σ', semL C env ω (toACodeL (lagrangePC P s)) V σ = .next V σ' ∧
      (∀ e < 6, σ' (.mem "data" (P.tab e)) =
        [wd (x ^ 2 ^ P.k), wd (x ^ 2 ^ P.k - 1)⁻¹, wd (lagVal P x om omi 0),
          wd ((List.range (P.numNegLagranges - 1)).map fun j => lagVal P x om omi (1 + j)).sum,
          wd (lagVal P x om omi P.numNegLagranges),
          wd (inst.zipIdx.map fun a =>
            lagVal P x om omi (P.numNegLagranges + a.2) * a.1).sum].getD e 0) ∧
      ∀ k, ¬ cells "data" (P.tab 0) P.den k → ¬ cells "data" (P.tab 0) 6 k → σ' k = σ₂ k := by
  obtain ⟨σ₃, h7, htab, hf3⟩ := values_sem (C := C) (env := env) (ω := ω) P x om omi
    ((2 ^ P.k : ℕ) : Fr r)⁻¹ _ V σ₂ hV.2 h3 h6 hinv
  have h4 := lBlind_sem (C := C) (env := env) (ω := ω) P hl x om ((2 ^ P.k : ℕ) : Fr r)⁻¹ _ V σ₃
    hV.2 htab
  have h5 := instanceEval_sem (C := C) (env := env) (ω := ω) P hl x om ((2 ^ P.k : ℕ) : Fr r)⁻¹
    ((List.range (P.numNegLagranges - 1)).map fun j => lagVal P x om omi (1 + j)).sum _ inst hn
    hb hi V σ₃ hV.2 htab
  obtain ⟨D, σ₄, h8, hres, hf4⟩ := results_sem (C := C) (env := env) (ω := ω) P hl x om
    ((2 ^ P.k : ℕ) : Fr r)⁻¹
    ((List.range (P.numNegLagranges - 1)).map fun j => lagVal P x om omi (1 + j)).sum
    (inst.zipIdx.map fun a => lagVal P x om omi (P.numNegLagranges + a.2) * a.1).sum _ _ V σ₃ htab
    ((hf3 _ (by
      rintro ⟨j, hj, h⟩
      have h := (Slot.mem.inj h).2
      simp only [LagrangePlan.tab] at h
      omega)).trans hlast)
  refine ⟨σ₄, ?_, hres, fun k hk hk' => (hf4 k hk').trans (hf3 k hk)⟩
  have hB : ACode.sem C env ω (.block (lagBody P s)) V σ = .next V σ₄ := by
    rw [ACode.sem, lagBody, semL_append_next _ h1, semL_append_next _ h2]
    simp only [toACodeL_append, List.append_assoc]
    refine (congrArg _ ((semL_append_next _ h7).trans ((semL_append_next _ h4).trans
      ((semL_append_next _ h5).trans h8)))).trans ?_
    rw [blockRes_next]
    exact congrArg (Res.next · σ₄) (restoreV_own V (D ++ [_, _, _, _, _, _, _, _, _, _, _]) V rfl |>
      fun h => by simpa [lagV5, lagV3, lagV2, lagV1] using h)
  rw [lagrangePC_toACode]
  exact block_pass hB hV.1

/-! ### The section -/

/-- **The Lagrange block computes `lagrangeT`, for a key with a correct domain.**

    In words: let `l ≥ 2`, `ω^(2^k) = 1` and `ω · ω⁻¹ = 1`. Let the public inputs be in the
    calldata, the three words of the domain in the region `vk`, and the challenge `x` at `X_MPTR`
    (`LagrIn`). If `x^n ≠ 1` the section ends normally, with the flags and the same variables, and
    leaves the six values of `lagrangeT` (`RepLagr`). If `x^n = 1` it is rejected: an input of the
    inversion is 0 and the test of `success` stops the run. It writes the table and the scratch of
    the inversion only (`lagrangeW`).

    `x = 0` is no special case: `0^n = 0`, the denominators are `-ω^i`, and every value is `n⁻¹`.

    What it does not say: that the hypotheses hold for a planned key (`domain_of_plan`,
    `lagrange_refines`), and that the table is in nobody's way (`LagrFits`; it is not needed here:
    the block reads its inputs before it writes, except `x`, which is below the table).

    Honest precompile used: `0x05` once. Helper: `batch_invert`. Used by `lagrange_refines`. -/
theorem lagrange_section {C : Ctx} {env : ExecEnv} {Pc : Precompiles}
    {product : Midfall.Yul.PairingProduct}
    (hP : HonestPrecompiles Pc product) {p : Plan} {G : Type} {vk : VerifyingKey (Fr r) G}
    (hl : 2 ≤ p.lagrange.numNegLagranges) (hω : vk.domain.omega ^ 2 ^ p.lagrange.k = 1)
    (hi : vk.domain.omega * vk.domain.omegaInv = 1) (s : ℕ)
    (hF : C.F.lookup "batch_invert" = some (PFn.sig (batchInvertPF (p.lagrange.batchAt 0))).2)
    (hb : p.layout.instanceCptr + 32 * p.ni < 2 ^ 256)
    (ha : p.lagrange.xN + 32 * (p.lagrange.den + 1) < 2 ^ 256) :
    RefinesIn (lagrangeW p) (LagrIn env p vk) (RepLagr p) (fun a => lagrangeT p vk a.1 a.2)
      (semL C env (.ordinary Pc) (toACodeL (lagrangePC p.lagrange s))) := by
  rintro ⟨inst, rd⟩ V σ hV ⟨⟨hsz, hinst⟩, hroots, hx⟩
  have h1 := xPow_sem (C := C) (env := env) (ω := .ordinary Pc) p.lagrange rd.x V σ hV.2 hx
  obtain ⟨σ₂, h2, hgood, hf2⟩ := denominators_sem (C := C) (env := env) hP p.lagrange s
    (by rw [hF]; rfl) hl ha rd.x vk.domain.omega vk.domain.omegaInv hω hi V σ hV hroots.omega
    hroots.omegaInvToL
  dsimp only
  by_cases hxn : rd.x ^ 2 ^ p.lagrange.k = 1
  · rw [show lagrangeT p vk inst rd = none by
      unfold lagrangeT lagrangeValuesT; exact ite_eq_left hxn]
    rw [ite_eq_left hxn] at h2
    exact lagrange_inside p.lagrange s rd.x vk.domain.omega V σ σ₂ hV.1 h1 h2
  · rw [ite_eq_right hxn] at h2
    obtain ⟨hinv, hlast⟩ := hgood hxn
    obtain ⟨σ₄, h3, hres, hf4⟩ := lagrange_outside p.lagrange s hl rd.x vk.domain.omega
      vk.domain.omegaInv inst.toList (by rw [Array.length_toList]; exact hsz) hb (fun j hj => by
        rw [show inst.toList.getD j 0 = inst.getD j 0 by
          simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]]
        exact hinst j hj) V σ σ₂ hV h1 h2
      ((hf2 _ (by simp [cells]) (by simp [cells])).trans hroots.nInv)
      ((hf2 _ (by simp [cells]) (by simp [cells])).trans hroots.omegaInvToL) hinv hlast
    rw [lagrangeT_eq (p := p) (vk := vk) (inst := inst) (rd := rd) hxn _ rfl]
    refine ⟨σ₄, h3, ?_, fun k hk => ?_⟩
    · have hslot := fun e (s : ThetaSlot) (h : s.word = 26 + e) (he : e < 6) =>
        (congrArg (fun i => σ₄ (.mem "data" i)) (slot_tab p e s h)).trans (hres e he)
      exact ⟨hslot 0 .xN rfl (by omega), hslot 1 .xNMinus1Inv rfl (by omega),
        hslot 2 .lLast rfl (by omega), hslot 3 .lBlind rfl (by omega), hslot 4 .l0 rfl (by omega),
        hslot 5 .instanceEval rfl (by omega)⟩
    · obtain ⟨hk1, hk2, hk3⟩ := lagrangeW_ranges hk
      rw [hf4 k (fun ⟨j, hj, h⟩ => hk1 ⟨j, by omega, h⟩) hk3, hf2 k hk1 hk2]

end Midfall.Proofs.Algebra.Stages
