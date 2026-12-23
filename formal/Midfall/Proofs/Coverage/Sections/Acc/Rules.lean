import Midfall.Proofs.Coverage.Sections.Steps

/-!
# Midfall.Proofs.Coverage.Sections.Acc.Rules: calls without flags, guarded flag calls

## Purpose
Rules that the accumulator's check needs beyond those of `Sections/Rules.lean`. Its decoders
call one another (a point, its coordinates, their parts) and none makes a flag call, so a call
keeps the caller's flag side (`Acc1.callPure`). Its two multiplications are guarded,
`if out { out := staticcall(…) }`, and the length of one is a variable (`Acc1.ifCallFlag`). Layer:
coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `Acc1.popS`: `pop`. `Acc1.ifKeep`: an `if` whose body keeps the bound.
* `Acc1.callPure`, `Acc1.callFn`: **a call of a helper that makes no flag call.**
* `Acc1.ifCallFlag`: **a guarded flag call**, from a clean bound or one in which the guard is a
  flag.

## Proof strategy
`Acc1.ifNZ` and `Acc1.call` of `Sections/Leave.lean`; the bound after a call is compared with
`callPost` field by field, with no result known.

## Assumptions
None.

## Not covered
Known results of a call: `Acc1.callPure` forgets them. For known results use `Acc1.call`.

## References
`docs/COVERAGE.md` §3; `Midfall/Proofs/Coverage/Sections/Leave.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

variable {C : Ctx} {fs : Option (List String)} {ns : List String} {K : List (String × U256)}
  {D : DSet} {cl : Bool} {F : List String}

/-- `pop(e)` changes nothing, if `e` passes. -/
theorem Acc1.popS {e : AExpr} {S : SState} (he : e.ok C.L S = true) : Acc1 C fs S (.pop e) S :=
  Acc1.of_check ⟨⟨some S, none⟩, by simp [ACode.check, he], rfl, SLe.refl _ _⟩

/-- **`if c { b }` whose body keeps the bound**, whatever is known of `c`: `xs` are the body's own
    names, dropped at its end. -/
theorem Acc1.ifKeep (xs : List String) {c : AExpr} {b : List ACode} {K1 : List (String × U256)}
    {D1 : DSet} (hc : c.ok C.L { ns := ns, K := K, D := D, clean := false, flags := [] } = true)
    (hb : Acc C fs { ns := ns, K := K, D := D, clean := false, flags := [] } b
        { ns := xs ++ ns, K := K1, D := D1, clean := false, flags := [] })
    (hK : KLe K (scopeK ns K1)) (hD : DLe C.L D D1) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := false, flags := [] } (.ifNZ c b)
      { ns := ns, K := K, D := D, clean := false, flags := [] } := by
  obtain ⟨T', he, hle⟩ := sle_exit (L := C.L) (xs := xs) (D := D1) (cl := false) (F := [])
    (F' := []) hK (by simp)
  exact Acc1.ifNZ hc (hb.strengthen (SLe.bodyS _ _ _)) he
    ((show SLe C.L { ns := ns, K := K, D := D, clean := false, flags := [] }
        { ns := ns, K := K, D := D1, clean := false, flags := [] } from
      ⟨rfl, KLe.refl _, hD, FLe.refl _⟩).trans hle) (SLe.skipS _ _ _)

/-- **A call of a helper that makes no flag call** (`hnf`), `[let] rets := f(args)`. The flag side
    of the caller's bound is kept; the slots `D'` are those the body ends with; nothing is known of
    the results.
    * `hl`, `he`: the helper is in the table, and the instance prints its body.
    * `ha`, `hn`, `hnd`, `hv`, `hvk`, `hr`, `hrn`, `hrs`: the conditions on arguments and names.
    * `hK0`: what the body's bound knows of the parameters, the caller knows of the arguments.
    * `hb`: the body's triple, from a bound that says nothing of flags; `xs` are its own names.
    * `hK'`, `hKr`, `hF'`: the known values and the flags after the call are of other names than the
      results. -/
theorem Acc1.callPure (xs : List String) (K0 : List (String × U256)) {K1 K' : List (String × U256)}
    {D' : DSet} {F' : List String} {decl : Bool} {rets : List String} {f : String}
    {args : List AExpr} {inst : List ACode} {sig : FnSig}
    (hl : C.F.lookup f = some sig) (he : SyntaxEq.stmtsBeq (emitL inst) sig.body = true)
    (hnf : noFlagL inst = true)
    (ha : args.all (AExpr.ok C.L { ns := ns, K := K, D := D, clean := cl, flags := F }) = true)
    (hn : args.length = sig.params.length)
    (hnd : (sig.params ++ sig.rets).Nodup)
    (hv : ∀ y, y ≠ "vk" → C.L.varFree y = true) (hvk : "vk" ∉ sig.params ++ sig.rets ++ rets)
    (hr : rets.length = sig.rets.length) (hrn : rets.Nodup)
    (hrs : ∀ x ∈ rets, x ∈ ns ↔ decl = false)
    (hK0 : KLe K0 (known (sig.params.zip (args.map (AExpr.stat K))) ++ sig.rets.map (·, 0)))
    (hb : Acc C (some (sig.params ++ sig.rets))
        { ns := sig.params ++ sig.rets, K := K0, D := D, clean := false, flags := [] } inst
      { ns := xs ++ (sig.params ++ sig.rets), K := K1, D := D', clean := false, flags := [] })
    (hK' : KLe K' K) (hKr : ∀ x ∈ rets, look K' x = none) (hF' : ∀ y ∈ F', y ∈ F ∧ y ∉ rets) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F } (.call decl rets f args inst)
      { ns := if decl then rets ++ ns else ns, K := K', D := D', clean := cl, flags := F' } := by
  -- Strategy: `Acc1.call` with a bound at the exit that knows nothing; then `callPost`, field by
  -- field. The known values: no result is known, so they are the caller's without the results.
  have hnone : ∀ (l : List String),
      l.map (look ([] : List (String × U256))) = l.map fun _ => none := fun l =>
    List.map_congr_left fun _ _ => rfl
  have hkn : ∀ (a b : List String), known (a.zip (b.map fun _ => none)) = [] := by
    intro a
    induction a with
    | nil => intro b; rfl
    | cons x a ih => intro b; cases b with
      | nil => rfl
      | cons y b => simpa [known] using ih b
  have hset : ∀ (a b : List String) (Ka : List (String × U256)), KLe K' Ka →
      (∀ x ∈ a, look K' x = none) → KLe K' (ksetMany Ka a (b.map fun _ => none)) := by
    intro a
    induction a with
    | nil => intro b Ka h _; cases b <;> exact h
    | cons x a ih =>
        intro b Ka h hx
        cases b with
        | nil => exact h
        | cons y b =>
            refine ih b _ (fun z v hz => ?_) fun z hz => hx z (List.mem_cons_of_mem _ hz)
            rw [look_kset]
            split
            · next e =>
              subst e
              rw [hx _ List.mem_cons_self] at hz
              cases hz
            · exact h z v hz
  refine
    (Acc1.call
      (S0 := { ns := sig.params ++ sig.rets, K := K0, D := D, clean := false, flags := [] })
    (V := { ns := sig.params ++ sig.rets, K := [], D := D', clean := false, flags := [] })
    (T' :=
        { ns := sig.params ++ sig.rets, K := scopeK (sig.params ++ sig.rets) K1, D := D',
          clean := false, flags := [] })
    hl ha hn hnd ?_ he hr hrn hrs ⟨rfl, hK0, DLe.refl _ _, FLe.of_bot rfl rfl⟩ (hb.toV _)
    (exitTo_cons rfl) ⟨rfl, fun _ _ h => (by cases h), DLe.refl _ _, FLe.refl _⟩).weaken ?_
  · exact List.all_eq_true.mpr fun y hy => hv y fun e => hvk (e ▸ hy)
  · refine ⟨rfl, ?_, DLe.refl _ _, ?_⟩
    · show KLe K' (if decl then _ else _)
      simp only [hnone]
      cases decl
      · exact hset _ _ _ hK' hKr
      · simp only [hkn, List.nil_append, ite_true]
        intro y v hy
        rw [look_filter_pred (q := fun x => decide (x ∉ rets))]
        by_cases hyr : y ∈ rets
        · rw [hKr y hyr] at hy; cases hy
        · simpa [hyr] using hK' y v hy
    · cases cl
      · refine Or.inr ⟨rfl, fun y hy => ?_⟩
        simp only [callPost, callFlags, hnf, ite_true]
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨(hF' y hy).1, by simp [(hF' y hy).2]⟩)
      · exact Or.inl (by simp [callPost, callClean, hnf])

/-- **`Acc1.callPure` for a printed helper `f`**, called at an instance that is its own body: the
    names of its scope are then known when the conditions are checked. `hl` is stated for the
    helper's name and entry, as the table has them. -/
theorem Acc1.callFn (f : PFn) (xs : List String) (K0 : List (String × U256))
    {K1 K' : List (String × U256)} {D' : DSet} {F' : List String} {decl : Bool}
    {rets : List String} {args : List AExpr} (hl : C.F.lookup f.name = some f.sig.2)
    (hnf : noFlagL (toACodeL f.body) = true)
    (ha : args.all (AExpr.ok C.L { ns := ns, K := K, D := D, clean := cl, flags := F }) = true)
    (hn : args.length = f.params.length)
    (hnd : (f.params ++ f.rets).Nodup) (hv : ∀ y, y ≠ "vk" → C.L.varFree y = true)
    (hvk : "vk" ∉ f.params ++ f.rets ++ rets) (hr : rets.length = f.rets.length)
    (hrn : rets.Nodup) (hrs : ∀ x ∈ rets, x ∈ ns ↔ decl = false)
    (hK0 : KLe K0 (known (f.params.zip (args.map (AExpr.stat K))) ++ f.rets.map (·, 0)))
    (hb : Acc C (some (f.params ++ f.rets))
        { ns := f.params ++ f.rets, K := K0, D := D, clean := false, flags := [] }
      (toACodeL f.body)
        { ns := xs ++ (f.params ++ f.rets), K := K1, D := D', clean := false, flags := [] })
    (hK' : KLe K' K) (hKr : ∀ x ∈ rets, look K' x = none) (hF' : ∀ y ∈ F', y ∈ F ∧ y ∉ rets) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F }
      (.call decl rets f.name args (toACodeL f.body))
      { ns := if decl then rets ++ ns else ns, K := K', D := D', clean := cl, flags := F' } :=
  Acc1.callPure (sig := f.sig.2) xs K0 hl (stmtsBeq_refl _) hnf ha hn hnd hv hvk hr hrn hrs hK0 hb
    hK' hKr hF'

/-- **A guarded flag call**, `if x { x := staticcall(…) }`, from a clean bound or from one in which
    `x` is a flag: in both cases no failure is untested where the call is made. Afterwards `x` is
    the only flag. The length may be a variable (`il`); it must be known to be that of the input. -/
theorem Acc1.ifCallFlag {n a : Nat} {x : String} {ei eo : AExpr} {ri ro : RegionName}
    {ii wi io wo : Nat} {il : Option AExpr} {D' : DSet} (hF : cl = true ∨ x ∈ F)
    (hx : x ∈ ns) (hf : C.L.varFree x = true) (hK : look K x = none)
    (hio : ∀ S : SState, S.ns = ns → S.K = K → S.D = D →
      ioOk C.L S ⟨a, ei, ri, ii, wi, eo, ro, io, wo, il⟩ = true)
    (hD : DLe C.L D' (D.write C.L ro io wo)) (hD0 : DLe C.L D' D)
    (hKs : KLe K (scopeK ns K)) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F }
      (.ifNZ (.var x) [.callFlag n x ⟨a, ei, ri, ii, wi, eo, ro, io, wo, il⟩])
      { ns := ns, K := K, D := D', clean := false, flags := [x] } := by
  -- Strategy: the guard makes the body's state clean, so the call is accepted; the path that skips
  -- it is clean, or keeps `x` as a flag.
  have hbody : bodyS { ns := ns, K := K, D := D, clean := cl, flags := F } (.var x) =
    { ns := ns, K := K, D := D, clean := true, flags := F } := by
    unfold bodyS
    rcases hF with rfl | h
    · split <;> rfl
    · simp [isFlagE, h]
  obtain ⟨T', he, hle⟩ := sle_exit (L := C.L) (xs := []) (D := D') (cl := false) (F := [x])
    (F' := [x]) hKs (by simpa using hx)
  refine Acc1.ifNZ (Tb := { ns := ns, K := K, D := D', clean := false, flags := [x] }) (ok_var hx)
    ?_ he hle ?_
  · rw [hbody]
    exact Acc.cons (T1 := { ns := ns, K := K, D := D', clean := false, flags := [x] })
      (Acc1.callFlag_le rfl hx hf (hio _ rfl rfl rfl) ⟨rfl, KLe.kset_fresh none hK, hD, FLe.refl _⟩)
      (Acc.nil (SLe.refl _ _))
  · refine SLe.trans ?_ (SLe.skipS _ _ _)
    refine ⟨rfl, KLe.refl _, hD0, ?_⟩
    rcases hF with rfl | h
    · exact Or.inl rfl
    · cases cl
      · exact Or.inr ⟨rfl, by simpa using h⟩
      · exact Or.inl rfl

end Midfall.Proofs.Coverage
