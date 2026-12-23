import Midfall.Proofs.Algebra.Stages.Entry.Lagrange
import Midfall.Proofs.Algebra.Stages.Quotient.PermRef
import Midfall.Proofs.Algebra.Stages.QuotientGates
import Midfall.Proofs.Algebra.Stages.QuotientQueries
import Midfall.Proofs.Algebra.Stages.QuotientV.Lookup

/-!
# Midfall.Proofs.Algebra.Stages.QuotientV.Identities: the list of identities

## Purpose
The Reference verifier evaluates all identities of the circuit at `x` in one function
(`partially_evaluate_identities`, `plonk/mod.rs:488-608`). The typed quotient stage has the same
list as `identsT`. This file proves that the two lists are equal, or that the Reference stopped in
the partial products of a lookup, which for the Rust verifier is the inversion of a denominator 0.
The Reference's function is the one with these products as a parameter, `cp`
(`partiallyEvaluateIdentitiesVia`, `Midfall/Reference/ZeroSafe.lean`), so the proof is for the Rust
verifier and for the zero-safe one at once. Layer: algebra (SPEC §10), part 2, group V4 of
docs/STAGES.md.

## Main definitions
None.

## Main statements
* `terms_loop`: a loop that collects identities gives those of its steps, in order.
* `identities_run`: the Reference's function for one proof, step after step.
* `identities_parts`: the whole list from its four families.
* `lookups_lowered`: the planner lowered every expression of the lookups, so each has a value.
* `QComp.lagr_ok`: the Lagrange values are those of the Reference.
* `partiallyVia_ok`: **the Reference's list of identities is `identsT`, or the partial products of
  a lookup fail** (for Rust: a denominator is 0; for the zero-safe verifier: never).

## Proof strategy
`identities_run` unfolds the function: for one proof the zip of the five lists of evaluations has
one element. The rest is one lemma for each family: the gates (`gate_refs`), the permutation
(`perm_ok`), the lookups (`lookupVia_run`), the trash arguments (`trash_ok`). Their hypotheses are
that every expression has a value (`evaluate_ok`), which follows from the lowering that the planner
did, and that the two sides read the same values: the Lagrange values by `QComp.lagr_ok`, all others
because both records are made from the same reads.

The first three statements are for a general prime `q`: at `r` Lean finds the field structure in two
ways, and the Reference's code would not be equal to its copy by `rfl`.

## Assumptions
None beside the setting `QComp`.

## Not covered
Which of the two outcomes occurs. That a denominator is 0 is exclusion A1 of the statements about
the Rust verifier.

## References
Rust: `proofs/src/plonk/mod.rs:488-608`. Reference: `Midfall/Reference/Exec/Verifier.lean`
(`partiallyEvaluateIdentities`), `Midfall/Reference/ZeroSafe.lean`. Typed stage:
`Midfall/Proofs/Algebra/Stages/Quotient.lean` (`identsT`).
-/

set_option autoImplicit false
namespace Midfall.Proofs.Algebra.Stages
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen (Plan)
open Midfall.Ir.Qvm (PermPlan LookupPlan QTrash)
open Midfall.Gen.Quotient (selectorCols lower lookupPlans lowerAll)
open Midfall.Proofs.Quotient

/-! ### The Reference's function, for every prime -/

section
variable {q : ℕ} [Fact (Nat.Prime q)] {cp : ChunkPartials q}

omit [Fact (Nat.Prime q)] in
/-- **A loop that collects identities without a selector**: the shape of the loops over the lookups
    and over the trash arguments in `partiallyEvaluateIdentities`. Let every step give its values
    when `Z` is false of its element, and stop with the fault `x` when `Z` is true of it. Then the
    loop gives all values in order when `Z` is false of every element, and stops with `x` otherwise.

    `Z` is "a denominator is 0" for the lookups, and never true for the trash arguments.
    `acc` is the list so far; every value is tagged `none`, because no selector multiplies it. Used
    by `identities_parts`, for both loops. -/
theorem terms_loop {α : Type} {f : α → Except Fault (Array (Fr q))} {g : α → List (Fr q)}
    {x : Fault} {Z : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, match f a with
      | .ok es => es.toList = g a ∧ ¬ Z a
      | .error e => e = x ∧ Z a) → ∀ acc : Array (Option Nat × Fr q),
    match l.foldlM (init := acc) (fun acc a => do
      let es ← f a
      pure (acc ++ (es.map fun e => ((none : Option Nat), e)))) with
    | .ok r => r.toList = acc.toList ++ ((l.flatMap g).map fun e => (none, e)) ∧ ¬ ∃ a ∈ l, Z a
    | .error e => e = x ∧ ∃ a ∈ l, Z a
  | [], _, acc => by simp [pure, Except.pure]
  | a :: l, h, acc => by
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
      rw [List.foldlM_cons]
      cases hf : f a with
      | error e => rw [hf] at h1; exact ⟨h1.1, a, List.mem_cons_self, h1.2⟩
      | ok es =>
        rw [hf] at h1
        have := terms_loop h2 (acc ++ (es.map fun e => ((none : Option Nat), e)))
        dsimp only [bind, Except.bind, pure, Except.pure] at this ⊢
        split at this
        · refine ⟨by simp [this.1, h1.1], ?_⟩
          rintro ⟨b, hb, hz⟩
          rcases List.mem_cons.1 hb with rfl | hb
          · exact h1.2 hz
          · exact this.2 ⟨b, hb, hz⟩
        · obtain ⟨rfl, b, hb, hz⟩ := this
          exact ⟨rfl, b, List.mem_cons_of_mem _ hb, hz⟩

/-- **The Reference's list of identities for one proof**, step after step.

    In words: call the Reference's function on the values `a` of one proof, and let the Lagrange
    values exist (`ht`). Then it is this sequence: gates, permutation, the cutting of the lookups,
    lookups, trash; the result is the four lists in order. Nothing is said about success: both sides
    are computations that may fail, and they fail in the same way. Used by `identities_parts`. -/
theorem identities_run {G : Type} (a : IdIn (Fr q)) (vk : VerifyingKey (Fr q) G)
    (delta x xn : Fr q) (tri : LagrangeTriple (Fr q)) (ht : lagrangeTriple vk x xn = .ok tri) :
    partiallyEvaluateIdentitiesVia cp delta vk a.fixed #[a.inst] #[a.advice] #[a.sets] #[a.lookups]
      #[a.trash] ⟨a.sigma⟩ x xn a.beta a.gamma a.theta a.tau a.chal = (do
        let gs ← refGates (Expression.verifierCallbacks a.advice a.fixed a.inst a.chal) vk.cs.gates
        let ps ← Permutation.expressions vk.cs vk.csDegree a.sets ⟨a.sigma⟩ a.advice a.fixed a.inst
          tri.l0 tri.lLast tri.lBlind a.beta a.gamma x delta
        let C ← mapExceptArray (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups
        let ls ← (a.lookups.toList.zip C.toList).foldlM (init := #[]) fun acc pair => do
          let es ← lookupExpressionsVia cp pair.1 tri.l0 tri.lLast tri.lBlind a.theta a.beta pair.2
            a.advice a.fixed a.inst a.chal
          pure (acc ++ (es.map fun e => ((none : Option Nat), e)))
        let ts ← (a.trash.toList.zip vk.cs.trashcans.toList).foldlM (init := #[]) fun acc pair => do
          let es ← Trash.expressions pair.1 pair.2 a.tau a.advice a.fixed a.inst a.chal
          pure (acc ++ (es.map fun e => ((none : Option Nat), e)))
        pure (#[] ++ (gs ++ (ps.map fun e => (none, e)) ++ ls ++ ts))) := by
  unfold partiallyEvaluateIdentitiesVia
  rw [ht]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil, bind_assoc,
    pure_bind]
  rfl

/-- **The Reference's list from its parts**: if the gates, the permutation and the cutting of the
    lookups succeed, every trash argument gives its values, and every lookup gives its values when
    `Z` is false of it and stops with the fault `f` when `Z` is true of it, then the whole list
    is the parts' in order when `Z` is false of every lookup, and otherwise the function stops
    with `f`.
    `gs` are the gates' identities with the columns of their selectors, `ps` the permutation's, `C`
    the cut lookups; `gl` and `gt` give the values of a lookup and of a trash argument. Used by
    `partiallyVia_ok`, which proves the five hypotheses for a planned key. -/
theorem identities_parts {G : Type} {a : IdIn (Fr q)} {vk : VerifyingKey (Fr q) G}
    {delta x xn : Fr q} {tri : LagrangeTriple (Fr q)} (ht : lagrangeTriple vk x xn = .ok tri)
    {gs : List (Option Nat × Fr q)} {ps : List (Fr q)}
    {C : Array (LogupChunkedArgument (Fr q))} {f : Fault}
    {gl : Logup.Evals (Fr q) × LogupChunkedArgument (Fr q) → List (Fr q)}
    {gt : Trash.Eval (Fr q) × TrashArgument (Fr q) → List (Fr q)}
    {Z : Logup.Evals (Fr q) × LogupChunkedArgument (Fr q) → Prop}
    (h1 : refGates (Expression.verifierCallbacks a.advice a.fixed a.inst a.chal) vk.cs.gates =
      .ok gs.toArray)
    (h2 : Permutation.expressions vk.cs vk.csDegree a.sets ⟨a.sigma⟩ a.advice a.fixed a.inst
      tri.l0 tri.lLast tri.lBlind a.beta a.gamma x delta = .ok ps.toArray)
    (h3 : mapExceptArray (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups = .ok C)
    (h4 : ∀ l ∈ a.lookups.toList.zip C.toList,
      match lookupExpressionsVia cp l.1 tri.l0 tri.lLast tri.lBlind a.theta a.beta l.2 a.advice
        a.fixed a.inst a.chal with
      | .ok es => es.toList = gl l ∧ ¬ Z l
      | .error e => e = f ∧ Z l)
    (h5 : ∀ t ∈ a.trash.toList.zip vk.cs.trashcans.toList,
      match Trash.expressions t.1 t.2 a.tau a.advice a.fixed a.inst a.chal with
      | .ok es => es.toList = gt t
      | .error _ => False) :
    match partiallyEvaluateIdentitiesVia cp delta vk a.fixed #[a.inst] #[a.advice] #[a.sets]
      #[a.lookups] #[a.trash] ⟨a.sigma⟩ x xn a.beta a.gamma a.theta a.tau a.chal with
    | .ok es => es.toList = gs ++ ((ps ++ (a.lookups.toList.zip C.toList).flatMap gl ++
        (a.trash.toList.zip vk.cs.trashcans.toList).flatMap gt).map fun e => (none, e)) ∧
        ¬ ∃ l ∈ a.lookups.toList.zip C.toList, Z l
    | .error e => e = f ∧ ∃ l ∈ a.lookups.toList.zip C.toList, Z l := by
  rw [identities_run a vk delta x xn tri ht, h1, h2, h3]
  have h6 := terms_loop h4 #[]
  have h5 : ∀ t ∈ a.trash.toList.zip vk.cs.trashcans.toList,
      match Trash.expressions t.1 t.2 a.tau a.advice a.fixed a.inst a.chal with
      | .ok es => es.toList = gt t ∧ ¬ False
      | .error e => e = f ∧ False := fun t ht => by
    have := h5 t ht
    split at this
    · exact ⟨this, id⟩
    · exact this.elim
  have h7 := terms_loop (Z := fun _ => False) h5 #[]
  dsimp only [bind, Except.bind] at h6 h7 ⊢
  generalize List.foldlM (m := Except Fault) _ _ (a.lookups.toList.zip C.toList) = u at h6 ⊢
  generalize List.foldlM (m := Except Fault) _ _ (a.trash.toList.zip vk.cs.trashcans.toList) = v
    at h7 ⊢
  cases u with
  | error e => exact h6
  | ok u =>
    cases v with
    | error e => obtain ⟨-, _, -, h⟩ := h7; exact h.elim
    | ok v =>
      dsimp only [pure, Except.pure] at h6 h7 ⊢
      exact ⟨by simp [h6.1, h7.1], h6.2⟩
end

/-! ### Every expression has a value -/

section
variable {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {pp : PermPlan}
  {ls : List LookupPlan} {ts : List QTrash}

/-- **Every expression of a cut lookup was lowered**: its selector, its table, its inputs.

    In words: let the quotient be planned (`QCommon`), and let `c` be a lookup of the key after the
    Reference's cutting into chunks. Then the generator translated each expression of `c`
    (`lower`), because its own plan of the lookup cuts it in the same way and would have failed
    otherwise (`lookupPlan`). With `evaluate_ok` each expression has a value: no virtual selector,
    no query or challenge without a number. Used by `partiallyVia_ok`. -/
theorem lookups_lowered (S : QCommon p vk pp ls ts) :
    ∀ l ∈ vk.cs.lookups.toList, ∀ c, l.chunkByDegree vk.csDegree = .ok c →
      ∀ e, e = c.selector ∨ e ∈ c.tableExpressions ∨
        (∃ ch ∈ c.inputExpressionChunks, ∃ es ∈ ch, e ∈ es) →
      ∃ x, lower vk.cs p.qWords.toQLayout e = .ok x := by
  have hall : ∀ {es : Array (Expression (Fr r))} {ns}, lowerAll vk.cs p.qWords es = .ok ns →
      ∀ e ∈ es, ∃ x, lower vk.cs p.qWords.toQLayout e = .ok x := fun h e he => by
    obtain ⟨n, -, h4⟩ := forall₂_mem (mapM_ok h).flip e (Array.mem_toList_iff.2 he)
    exact lift_ok h4
  have ht := S.lookups
  unfold lookupPlans at ht
  dsimp only at ht
  split at ht
  · cases ht
  next hlen =>
  intro l hm c hc e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have hi2 : i < p.qWords.lookups.length := (not_not.1 hlen).symm ▸ hi
  have hz : ((vk.cs.lookups.toList[i], p.qWords.lookups[i]), i) ∈
      (vk.cs.lookups.toList.zip p.qWords.lookups).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    exact List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2⟩
  obtain ⟨w, -, h1⟩ := forall₂_mem (mapM_ok ht).flip _ hz
  unfold Midfall.Gen.Quotient.lookupPlan at h1
  dsimp only at h1
  rw [hc] at h1
  obtain ⟨_, h0, h1⟩ := bind_ok h1
  cases h0
  obtain ⟨chunks, h2, h1⟩ := bind_ok h1
  split at h1
  · cases h1
  obtain ⟨tab, h3, h1⟩ := bind_ok h1
  obtain ⟨s, h4, -⟩ := bind_ok h1
  rcases he with rfl | he | ⟨ch, hch, es, hes, he⟩
  · exact lift_ok h4
  · exact hall h3 e he
  · obtain ⟨ns, -, h5⟩ := forall₂_mem (mapM_ok h2).flip ch (Array.mem_toList_iff.2 hch)
    obtain ⟨n, -, h6⟩ := forall₂_mem (mapM_ok h5).flip es (Array.mem_toList_iff.2 hes)
    exact hall h6 e he

end

/-! ### The list -/

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv r G₁ G₂ Gₜ} {H : Hash} {F : Features} {p : Plan}
  {vk : VerifyingKey (Fr r) G₁} {inst : Array (Fr r)}
  {rd : Reads (Fr r) G₁} {lg : Lagr (Fr r)} {tr : VerifierTrace (Fr r) G₁}
  {alg : Verifier.AlgebraRead (Fr r) G₁} {t₁ : Transcript}

/-- **The Lagrange values are those of the Reference.** In the setting of the comparison,
    `lagrangeTriple` succeeds with the three values of the block, and the block's evaluation of the
    public inputs is the Reference's. It is `lagrange_values`; the plan, the encoded key and the
    weight are fields of `QComp`. -/
theorem QComp.lagr_ok (S : QComp E H F p vk inst rd lg tr alg t₁) :
    lagrangeTriple vk rd.x (rd.x ^ vk.n) = .ok ⟨lg.lLast, lg.lBlind, lg.l0⟩ ∧
      lg.instEval = publicEvalOf vk inst rd.x := by
  obtain ⟨I, z, hp⟩ := S.plan
  obtain ⟨f, hf⟩ := S.encoded
  have hk : p.lagrange.k = vk.domain.k := by
    change p.protocol.k = _
    rw [S.key.plan]; rfl
  obtain ⟨-, h2, h3⟩ := lagrange_values hp (plan_input hp ▸ hf) S.first
    (by rw [hk]; exact S.weight) lg S.lagrange
  have hx : alg.x = rd.x := by rw [S.first.algebra]; rfl
  have hxn : alg.xn = rd.x ^ vk.n := by rw [S.first.algebra]; rfl
  rw [hx, hxn] at h2
  rw [hx] at h3
  exact ⟨h2, h3⟩

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- **The Reference's list of identities is `identsT`, or the partial products of a lookup fail.**

    In words: let the planner accept the key, and let the first half of the Reference's run agree
    with the reads and `x` not be in the domain (`QComp`). Call `partiallyEvaluateIdentitiesVia cp`
    as `linearizeVia cp` does. If `cp` fails on no chunk of a lookup (`SomeChunk`), the function
    succeeds, and its list is the typed stage's, with the column of a simple selector in the place
    of the bucket's number. If `cp` fails on one, it stops with that fault.

    At Rust's way to compute the partial products `cp` fails on a denominator 0, by the panic at the
    inversion: exclusion A1 of the headline statement (`rustPartials_like`). At the zero-safe way it
    never fails (`zeroSafePartials_like`).

    Hypotheses inside `QComp` that count here: the permutation's columns are queried (`queried`),
    without which `perm_ok` would be false; the generator `delta` of the cosets is the contract's
    (`delta`).

    Strategy: (1) the arguments of the call are the values `idInOf`; (2) the lookups can be cut;
    (3) the gates and the permutation succeed; (4) the typed list is the four parts in order; (5)
    `identities_parts`, with `lookupVia_run` and `trash_ok`.

    Used by `linearizeVia_cases` (`QuotientV/Linearize.lean`). -/
theorem partiallyVia_ok {cp : ChunkPartials r} {Fails : List (Fr r) → Prop} {f : Fault}
    (hcp : PartialsLike cp Fails f) (S : QComp E H F p vk inst rd lg tr alg t₁) :
    match partiallyEvaluateIdentitiesVia cp (delta := E.delta) (vk := vk)
        (fixedEvals := alg.fixedEvals)
      (instanceEvals := alg.instanceEvals) (adviceEvals := alg.adviceEvals)
      (permutationEvals := alg.permutationsEvaluated.map fun e => e.sets)
      (lookupEvals := alg.lookupsEvaluated.map fun row => row.map fun e => e.evaluated)
      (trashcanEvals := alg.trashcansEvaluated.map fun row => row.map fun e => e.evaluated)
      (permutationsCommon := alg.permutationsCommon) (x := alg.x) (xn := alg.xn)
      (beta := tr.beta) (gamma := tr.gamma) (theta := tr.theta)
      (trashChallenge := tr.trashChallenge) (challenges := tr.challenges) with
    | .ok es => (es.toList = (identsT vals vk.cs vk.csDegree frDelta).map fun i =>
        (i.1.key (selectorCols vk.cs), i.2)) ∧
        ¬ ∃ l ∈ (vals).lookups.toList.zip (chunkedT vk.cs vk.csDegree), SomeChunk Fails vals l.1 l.2
    | .error e => e = f ∧
        ∃ l ∈ (vals).lookups.toList.zip (chunkedT vk.cs vk.csDegree),
          SomeChunk Fails vals l.1 l.2 := by
  obtain ⟨_, _, _, T⟩ := S.planned
  obtain ⟨hL, hI⟩ := S.lagr_ok
  have hs := sized T rd lg
  -- (1) the call: the evaluations of the record are the typed ones
  have e1 : alg.instanceEvals = #[(vals).inst] := by
    rw [S.first.algebra]; simp only [algebraOf, idInOf, hI]
  have e2 : alg.adviceEvals = #[(vals).advice] := by rw [S.first.algebra]; rfl
  have e3 : (alg.permutationsEvaluated.map fun e => e.sets) = #[(vals).sets] := by
    rw [S.first.algebra]; simp only [algebraOf, idInOf, Array.map_singleton]
  have e4 : (alg.lookupsEvaluated.map fun row => row.map fun e => e.evaluated) =
      #[(vals).lookups] := by
    rw [S.first.algebra]
    simp only [algebraOf, idInOf, Array.map_singleton]
    exact congrArg (fun x => #[x]) (Array.ext_getElem? fun i => by
      simp [List.getElem?_mapIdx, Function.comp_def])
  have e5 : (alg.trashcansEvaluated.map fun row => row.map fun e => e.evaluated) =
      #[(vals).trash] := by
    rw [S.first.algebra]; simp [algebraOf, idInOf, Function.comp_def]
  have e6 : alg.fixedEvals = (vals).fixed := by rw [S.first.algebra]; rfl
  have e7 : alg.permutationsCommon = ⟨(vals).sigma⟩ := by rw [S.first.algebra]; rfl
  have e8 : alg.x = rd.x ∧ alg.xn = rd.x ^ vk.n := by rw [S.first.algebra]; exact ⟨rfl, rfl⟩
  have e9 : tr.beta = (vals).beta ∧ tr.gamma = (vals).gamma ∧ tr.theta = (vals).theta ∧
      tr.trashChallenge = (vals).tau ∧ tr.challenges = (vals).chal := by
    rw [S.first.trace]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [e1, e2, e3, e4, e5, e6, e7, e8.1, e8.2, e9.1, e9.2.1, e9.2.2.1, e9.2.2.2.1, e9.2.2.2.2,
    S.delta]
  -- (2) the lookups can be cut
  obtain ⟨C, hC⟩ : ∃ C, List.Forall₂ (fun l c => l.chunkByDegree vk.csDegree = .ok c)
      vk.cs.lookups.toList C := by
    have := S.key.chunks
    generalize vk.cs.lookups.toList = ls at this ⊢
    induction ls with
    | nil => exact ⟨[], .nil⟩
    | cons l ls ih =>
      obtain ⟨⟨c, h1⟩, h2⟩ := List.forall_mem_cons.1 this
      obtain ⟨C, h3⟩ := ih h2
      exact ⟨c :: C, .cons h1 h3⟩
  have hC' := mapExceptArray_ok hC
  have hT : chunkedT vk.cs vk.csDegree = C := by unfold chunkedT; rw [hC']; rfl
  -- (3) the gates and the permutation
  obtain ⟨gs, K⟩ := T.gates
  have hg := gate_refs (a := vals) (cb := Expression.verifierCallbacks (vals).advice (vals).fixed
    (vals).inst (vals).chal) (cs := vk.cs) fun g hg => by
      obtain ⟨h1, h2⟩ := gate_lowered K g hg
      refine ⟨h1, fun e he => ?_⟩
      obtain ⟨x, hx⟩ := h2 e he
      exact (evaluate_ok hx hs).1
  have hp := perm_ok (rd := rd) (lg := lg) T
  have hpi : permIds vals vk.cs vk.csDegree frDelta =
      permVals (permArgOf vals vk.cs vk.csDegree frDelta) := by
    unfold permIds; rw [hp]; rfl
  -- (4) the typed list is the parts in order
  have hids : (identsT vals vk.cs vk.csDegree frDelta).map (fun i =>
        (i.1.key (selectorCols vk.cs), i.2)) =
      (gateIdsT vals vk.cs).map (fun i => (i.1.key (selectorCols vk.cs), i.2)) ++
        (permVals (permArgOf vals vk.cs vk.csDegree frDelta) ++
          ((vals).lookups.toList.zip C.toArray.toList).flatMap (fun l => lookupVals vals l.1 l.2) ++
          ((vals).trash.toList.zip vk.cs.trashcans.toList).flatMap fun t =>
            (okD #[0] (Trash.expressions t.1 t.2 (vals).tau (vals).advice (vals).fixed (vals).inst
              (vals).chal)).toList).map fun e => ((none : Option Nat), e) := by
    rw [identsT, List.map_append, List.map_map, hpi, lookupIds, hT]
    rfl
  rw [hids, hT]
  -- (5) the families together
  have hrun := identities_parts (a := vals) (cp := cp) (f := f)
    (gl := fun l => lookupVals vals l.1 l.2) (Z := fun l => SomeChunk Fails vals l.1 l.2)
    (gt := fun t => (okD #[0] (Trash.expressions t.1 t.2 (vals).tau (vals).advice (vals).fixed
      (vals).inst (vals).chal)).toList) hL hg hp hC' (fun l hl => ?lk) fun t ht => ?tr
  · cases hr : partiallyEvaluateIdentitiesVia cp frDelta vk (vals).fixed #[(vals).inst]
        #[(vals).advice] #[(vals).sets] #[(vals).lookups] #[(vals).trash] ⟨(vals).sigma⟩ rd.x
        (rd.x ^ vk.n)
        (vals).beta (vals).gamma (vals).theta (vals).tau (vals).chal with
    | error e => rw [hr] at hrun; exact hrun
    | ok es => rw [hr] at hrun; exact hrun
  · obtain ⟨l₀, h1, h2⟩ := forall₂_mem hC l.2 (List.of_mem_zip hl).2
    refine lookupVia_run hcp fun e he => ?_
    obtain ⟨x, hx⟩ := lookups_lowered T l₀ h1 l.2 h2 e he
    exact (evaluate_ok hx hs).2.1
  · have h1 := trash_ok (a := vals) (ev := t.1) (t := t.2) fun e he => by
      obtain ⟨x, hx⟩ := trash_lowered T t.2 (List.of_mem_zip ht).2 e he
      exact (evaluate_ok hx hs).2.2
    rw [h1]
    rfl
end
end Midfall.Proofs.Algebra.Stages
