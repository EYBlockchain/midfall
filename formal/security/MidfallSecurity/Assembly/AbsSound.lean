import MidfallSecurity.Assembly.Bad
import MidfallSecurity.Assembly.Identities
import MidfallSecurity.Assembly.Explained
import MidfallSecurity.Opening.Abs
import MidfallSecurity.Core.Key
import Midfall.Proofs.Quotient.Chunks

/-!
# Assembly.AbsSound: glue between the layer bad sets and `Layers.BadChallenge`

This file begins the W7.S6 assembly.  It records the elementary bridges from the concrete bad
sets of `Assembly.Bad` to the `Layers.BadChallenge` predicate of `Statements.lean`, the three
trivial introductions into `Statements.Outcome`, and the row-level adapters needed to assemble
Core's `Circuit.Satisfied` from the layer results (permutation, trash, lookup).
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Vanishing
open Midfall.Security.Opening Midfall.Security.Permutation Midfall.Security.Logup

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **From a concrete bad-set membership at round `j` to `Layers.BadChallenge`** at the
    `badPending` record.  The prefix is the first `j` entries of `challengeList`, exactly as
    `Layers.BadChallenge` reads it. -/
theorem badChallenge_of_mem_badSet (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms) (ch : Challenges (Fr p))
    (j : ℕ) (v : Fr p) (hj : j < roundsC C)
    (hv : (Midfall.Security.challengeList vk ch)[j]? = some v)
    (hval : v ∈ badSet E C F vk N inst j (squeezeMsgPrefix vk F j ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take j)) :
    (Layers.ofLayers
      (badPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P))).BadChallenge
        E C F vk τ N inst ms ρ ch := by
  refine ⟨j, ?_, v, hv, ?_⟩
  · simpa only [Layers.ofLayers, badPending] using hj
  · simpa only [Layers.ofLayers, badPending] using hval

/-- A true `Satisfied` table gives the first disjunct of `Outcome`. -/
theorem outcome_of_satisfied (L : Layers p G₁ G₂ Gₜ) (E : VerifierEnv p G₁ G₂ Gₜ)
    (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (ch : Challenges (Fr p))
    (h : C.Satisfied ch.user inst (extract (P := P) C τ N ms ρ)) :
    Outcome L E C F vk τ N inst ms ρ ch :=
  Or.inl h

/-- A bad challenge gives the second disjunct of `Outcome`. -/
theorem outcome_of_badChallenge (L : Layers p G₁ G₂ Gₜ) (E : VerifierEnv p G₁ G₂ Gₜ)
    (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (ch : Challenges (Fr p))
    (h : L.BadChallenge E C F vk τ N inst ms ρ ch) :
    Outcome L E C F vk τ N inst ms ρ ch :=
  Or.inr (Or.inl h)

/-- A non-zero error polynomial vanishing at `τ` gives the third disjunct of `Outcome`. -/
theorem outcome_of_root (L : Layers p G₁ G₂ Gₜ) (E : VerifierEnv p G₁ G₂ Gₜ)
    (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (ch : Challenges (Fr p))
    (h : L.errPoly E C F vk inst N ms ρ.poly ch ≠ 0 ∧
      (L.errPoly E C F vk inst N ms ρ.poly ch).eval τ = 0) :
    Outcome L E C F vk τ N inst ms ρ ch :=
  Or.inr (Or.inr h)

/-! ## S7: from layer results to Core's `Circuit.Satisfied` -/

/-- A successful chunking preserves the lookup's selector. -/
theorem chunk_selector {F : Type} {L : LogupBatchedArgument F} {deg : ℕ}
    {cl : LogupChunkedArgument F} (h : L.chunkByDegree deg = .ok cl) :
    cl.selector = L.selector := by
  unfold LogupBatchedArgument.chunkByDegree at h
  obtain ⟨nb, -, h⟩ := Midfall.Proofs.bind_ok h
  obtain ⟨chunks, -, h⟩ := Midfall.Proofs.bind_ok h
  cases h
  rfl

/-- A successful chunking preserves the lookup's table expressions. -/
theorem chunk_table {F : Type} {L : LogupBatchedArgument F} {deg : ℕ}
    {cl : LogupChunkedArgument F} (h : L.chunkByDegree deg = .ok cl) :
    cl.tableExpressions = L.tableExpressions := by
  unfold LogupBatchedArgument.chunkByDegree at h
  obtain ⟨nb, -, h⟩ := Midfall.Proofs.bind_ok h
  obtain ⟨chunks, -, h⟩ := Midfall.Proofs.bind_ok h
  cases h
  rfl

/-- The flattened input tuples of a successful chunking are the lookup's input expressions. -/
theorem chunk_inputTuples {q : ℕ} [Fact (Nat.Prime q)]
    {L : LogupBatchedArgument (Fr q)} {deg : ℕ}
    {cl : LogupChunkedArgument (Fr q)} (h : L.chunkByDegree deg = .ok cl) :
    Midfall.Security.Logup.LookupChunks.lookupInputTuples cl = L.inputExpressions.toList := by
  exact chunkByDegree_flatten h

/-- **LogUp row relation to Core's lookup field.**  If the chunked lookup satisfies the LogUp
    relation on `C.usable` rows (read by Core's `denote`), then the original batched lookup
    satisfies Core's `Circuit.Satisfied.lookup` condition. -/
theorem core_lookup_of_lookupSatisfied
    (C : Circuit (Fr p)) (chal : Array (Fr p)) (inst : Array (Fr p)) (w : Assignment (Fr p))
    (L : LogupBatchedArgument (Fr p)) (cl : LogupChunkedArgument (Fr p))
    (hcl : L.chunkByDegree (circDeg C) = .ok cl)
    (hR : Midfall.Security.Logup.LookupSatisfied C.usable (Midfall.Security.Logup.lookupRows C chal inst w cl)) :
    ∀ i < C.usable, C.denote chal inst w i L.selector = 1 →
      ∀ ins ∈ L.inputExpressions, ∃ j < C.usable,
        ins.map (C.denote chal inst w i) = L.tableExpressions.map (C.denote chal inst w j) := by
  intro i hi hsel ins hins
  have hsel' : C.denote chal inst w i cl.selector = 1 := by
    rwa [chunk_selector hcl]
  have hinsL : ins ∈ L.inputExpressions.toList := by
    simpa [Array.mem_toList_iff] using hins
  have hinsFlat : ins ∈ Midfall.Security.Logup.LookupChunks.lookupInputTuples cl := by
    rw [chunk_inputTuples hcl]
    exact hinsL
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hinsFlat
  have hk' : k < Midfall.Security.Logup.LookupChunks.numInputTuples cl := by simpa [Midfall.Security.Logup.LookupChunks.numInputTuples] using hk
  let j : Fin (Midfall.Security.Logup.LookupChunks.numInputTuples cl) := ⟨k, hk'⟩
  obtain ⟨j', hj'lt, heq⟩ := hR i hi hsel' j
  refine ⟨j', hj'lt, ?_⟩
  have hin : (Midfall.Security.Logup.lookupRows C chal inst w cl).input i j =
      ins.toList.map (C.denote chal inst w i) := by
    have hget' : (Midfall.Security.Logup.LookupChunks.lookupInputTuples cl).get ⟨k, hk'⟩ = ins := by
      simpa using hget
    change List.map (fun e => C.denote chal inst w i e)
      ((Midfall.Security.Logup.LookupChunks.lookupInputTuples cl).get ⟨k, hk'⟩).toList =
      ins.toList.map (C.denote chal inst w i)
    rw [hget']
  have htab : (Midfall.Security.Logup.lookupRows C chal inst w cl).table j' =
      L.tableExpressions.toList.map (C.denote chal inst w j') := by
    change cl.tableExpressions.toList.map (fun e => C.denote chal inst w j' e) = _
    rw [chunk_table hcl]
  rw [hin, htab] at heq
  have hmap : (ins.map (C.denote chal inst w i)).toList =
      (L.tableExpressions.map (C.denote chal inst w j')).toList := by
    simpa [Array.toList_map] using heq
  exact Array.toList_inj.mp hmap

/-- The permutation columns of `env` are those of `env` at the circuit generator, so the
    layer-C column values `permColVal` and `permColValC` coincide. -/
theorem permColVal_eq_permColValC (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (hωenv : env.ω = C.ω) :
    permColVal env C = permColValC env C polys := by
  funext c
  simp only [permColVal, permColValC, permPolysC]
  rw [hωenv]

/-- **Permutation adapter.**  Copy constraints on the layer's cell edges give Core's copy field. -/
theorem core_copies_of_perm
    {F : Features} {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p)) (w : Assignment (Fr p))
    (env : PolyEnv (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hωenv : env.ω = C.ω)
    (hI : Interpolates env (C.tables ch.user inst w) C.n)
    (hcopy : CopySatisfied (permEdges C) (permColVal env C)) :
    ∀ c ∈ C.permCells, C.cell inst w (C.σ c) = C.cell inst w c := by
  have hcopy' : CopySatisfied (permEdges C) (permColValC env C polys) := by
    rwa [← permColVal_eq_permColValC env C polys hωenv]
  exact copies_of_copySatisfied C hK.perm ch inst w env polys hωenv hI hcopy'

/-- **Trash adapter.**  The layer-B relation on the polynomial environment is Core's trash
    field when the environment interpolates the circuit's tables. -/
theorem core_trash_of_trashHoldsOn
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p)) (w : Assignment (Fr p))
    (env : PolyEnv (Fr p)) (hω : IsPrimitiveRoot env.ω C.n)
    (hI : Interpolates env (C.tables ch.user inst w) C.n)
    (hT : ∀ T ∈ C.cs.trashcans, TrashHoldsOn env T C.n) :
    ∀ T ∈ C.cs.trashcans, ∀ i < C.n, C.denote ch.user inst w i T.selector = 1 →
      ∀ e ∈ T.constraintExpressions, C.denote ch.user inst w i e = 0 := by
  intro T hTmem i hi hsel e he
  have hn : 0 < C.n := Nat.two_pow_pos C.k
  have hselE : (denotePoly env T.selector).eval (env.ω ^ i) = 1 := by
    rw [eval_denotePoly_pow env (C.tables ch.user inst w) hω hn hI i hi T.selector,
      tables_eval_eq_denote]
    exact hsel
  have hres := hT T hTmem i hi hselE e he
  rw [eval_denotePoly_pow env (C.tables ch.user inst w) hω hn hI i hi e,
    tables_eval_eq_denote] at hres
  exact hres

/-- **Gates adapter.**  Layer B's `GatesHold` is Core's gate field. -/
theorem core_gates_of_gatesHold
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p)) (w : Assignment (Fr p))
    (hG : GatesHold C ch.user inst w) :
    ∀ g ∈ C.cs.gates, ∀ P ∈ g.polys, ∀ i < C.n, C.denote ch.user inst w i P = 0 :=
  fun g hg P hP i hi => hG g hg P hP i hi

/-- **All lookups adapter.**  The chunked LogUp relation on every lookup implies Core's lookup
    field. -/
theorem core_lookup_of_chunks
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p)) (w : Assignment (Fr p))
    (cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p))
    (hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l))
    (hLook : ∀ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.LookupSatisfied C.usable (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l))) :
    ∀ L ∈ C.cs.lookups, ∀ i < C.usable, C.denote ch.user inst w i L.selector = 1 →
      ∀ ins ∈ L.inputExpressions, ∃ j < C.usable,
        ins.map (C.denote ch.user inst w i) =
          L.tableExpressions.map (C.denote ch.user inst w j) := by
  intro L hL i hi hsel ins hins
  obtain ⟨n, hn, rfl⟩ := Array.mem_iff_getElem.1 hL
  exact core_lookup_of_lookupSatisfied C ch.user inst w (C.cs.lookups[n]'hn) (cl ⟨n, hn⟩)
    (hcl ⟨n, hn⟩) (hLook ⟨n, hn⟩) i hi hsel ins hins

/-- **S7: Core's `Circuit.Satisfied` from the layer results.** -/
theorem core_satisfied_of_layers
    {F : Features} {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p)) (w : Assignment (Fr p))
    (env : PolyEnv (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hωenv : env.ω = C.ω)
    (hI : Interpolates env (C.tables ch.user inst w) C.n)
    (hG : GatesHold C ch.user inst w)
    (hT : ∀ T ∈ C.cs.trashcans, TrashHoldsOn env T C.n)
    (hcopy : CopySatisfied (permEdges C) (permColVal env C))
    (cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p))
    (hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l))
    (hLook : ∀ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.LookupSatisfied C.usable (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l))) :
    C.Satisfied ch.user inst w where
  gates := core_gates_of_gatesHold C ch inst w hG
  copies := core_copies_of_perm C ch inst w env polys hK hωenv hI hcopy
  lookup := core_lookup_of_chunks C ch inst w cl hcl hLook
  trash := core_trash_of_trashHoldsOn C ch inst w env
    (by rw [hωenv]; simpa [Circuit.n] using hK.domain.primitive) hI hT

/-- **S7/S9: the layer results, with the named challenges outside their bad sets, give Core's
    relation.**  This packages `vanishing_layer_sound`, `perm_sound_of_vanishes` and
    `lookup_sound_of_vanishes` into `Circuit.Satisfied`. -/
theorem satisfied_of_layer_sound
    {F : Features} {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p)) (w : Assignment (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (env : PolyEnv (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hωenv : env.ω = C.ω)
    (hI : Interpolates env (C.tables ch.user inst w) C.n)
    (hlin : Midfall.Security.Vanishing.SelectorsLinear C.cs)
    (hcheck : QuotientCheck C.n (combine (flatIdentities env C polys ch) ch.y)
      (limbPolys C F polys) ch.x)
    (hr : ch.trash ∉ badTrashAll env C.cs C.n)
    (hy : ch.y ∉ badY env.ω C.n (flatIdentities env C polys ch))
    (hx : ch.x ∉ badX env.ω C.n (combine (flatIdentities env C polys ch) ch.y)
      (limbPolys C F polys))
    (hβP : ch.β ∉ permBetaBad env C)
    (hγ : ch.γ ∉ permGammaBad env C ch.β)
    (cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p))
    (hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l))
    (hθ : ch.θ ∉ ⋃ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.badTheta C.usable
        (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l)))
    (hβL : ch.β ∉ ⋃ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.badBeta C.usable C.n
        (Midfall.Security.Logup.LookupChunks.chunkOf (cl l))
        (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l)) ch.θ
        (fun i => (polys (idxLookupMC C l.1)).eval (C.ω ^ i))) :
    C.Satisfied ch.user inst w := by
  have hω : IsPrimitiveRoot env.ω C.n := by
    rw [hωenv]; simpa [Circuit.n] using hK.domain.primitive
  have hpermList : permIdentitiesC env C polys ch =
      Permutation.permIdentities C.ω C.δ C.n C.blinding (circDeg C - 2) (permSetsC C)
        ch.β ch.γ (permPolysC env C polys) := rfl
  have hflat : flatIdentities env C polys ch =
      gateIdentities env C.cs ++ permIdentitiesC env C polys ch ++
        lookupIdentitiesC env C polys ch ++
        trashIdentities env C.cs ch.trash (fun i => polys (idxTrashC C i)) := by
    simp [flatIdentities, trashIdentitiesC]
  have hcheck' : QuotientCheck C.n
      (combine (gateIdentities env C.cs ++ permIdentitiesC env C polys ch ++
        lookupIdentitiesC env C polys ch ++
        trashIdentities env C.cs ch.trash (fun i => polys (idxTrashC C i))) ch.y)
      (limbPolys C F polys) ch.x := by
    rwa [← hflat]
  have hv := vanishing_layer_sound env C ch.user inst w hω hI hlin
    (permIdentitiesC env C polys ch) (lookupIdentitiesC env C polys ch)
    ch.trash (fun i => polys (idxTrashC C i)) (limbPolys C F polys) ch.y ch.x
    hcheck' hr (by rw [← hflat]; exact hy) (by rw [← hflat]; exact hx)
  obtain ⟨hG, hT, hpermVan, hlookupVan⟩ := hv
  have hperm := perm_sound_of_vanishes C vk F ch env polys hK hωenv
    (by simpa [hωenv] using hpermVan)
  have hcopy : CopySatisfied (permEdges C) (permColVal env C) := by
    rcases hperm with h | h | h
    · exact h
    · exact absurd h hβP
    · exact absurd h hγ
  have hlook := lookup_sound_of_vanishes C vk F ch inst ms ρ env polys w hK hωenv hI cl hcl
    (by simpa [hωenv] using hlookupVan)
  have hLook : ∀ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.LookupSatisfied C.usable
        (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l)) := by
    rcases hlook with h | h | h
    · exact h
    · exact absurd h hθ
    · exact absurd h hβL
  exact core_satisfied_of_layers C ch inst w env polys hK hωenv hI hG hT hcopy cl hcl hLook

/-- **S6/S7: from an accepted abstract state (`Abs.AcceptsZS`) and the evaluation data, the
    layer hypotheses and `Circuit.Satisfied` follow** once the named challenges avoid their
    unguarded layer bad sets.  This wires `identities_abs_of_delta` into the layer theorems. -/
theorem satisfied_of_abs
    {E : VerifierEnv p G₁ G₂ Gₜ} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁}
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁) (env : PolyEnv (Fr p))
    (hK : KeyOf (P := P) C F τ N vk) (hD : DeltaOf E C)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms)
    (henv : env = extractEnv (P := P) C τ N ms ρ ch.user inst)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F)
    (hForms : FormsEnv C vk F inst ch pr env ρ.poly)
    (hxPower : ch.x ^ vk.n ≠ 1)
    (htag : ∀ g ∈ C.cs.gates.toList, ∀ P ∈ g.polys.toList, ∀ s,
      Midfall.Spec.firstSimple g = some s → s.index < vk.fixedCommitments.size)
    (hlinEval : (linPolyOf C F vk ch ρ.poly V.ids.toList).eval ch.x = V.linEval)
    (hr : ch.trash ∉ badTrashAll env C.cs C.n)
    (hy : ch.y ∉ badY env.ω C.n (flatIdentities env C ρ.poly ch))
    (hx : ch.x ∉ badX env.ω C.n (combine (flatIdentities env C ρ.poly ch) ch.y)
      (limbPolys C F ρ.poly))
    (hβP : ch.β ∉ permBetaBad env C)
    (hγ : ch.γ ∉ permGammaBad env C ch.β)
    (cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p))
    (hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l))
    (hθ : ch.θ ∉ ⋃ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.badTheta C.usable
        (Midfall.Security.Logup.lookupRows C ch.user inst (extract (P := P) C τ N ms ρ) (cl l)))
    (hβL : ch.β ∉ ⋃ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.badBeta C.usable C.n
        (Midfall.Security.Logup.LookupChunks.chunkOf (cl l))
        (Midfall.Security.Logup.lookupRows C ch.user inst (extract (P := P) C τ N ms ρ) (cl l))
        ch.θ (fun i => (ρ.poly (idxLookupMC C l.1)).eval (C.ω ^ i))) :
    C.Satisfied ch.user inst (extract (P := P) C τ N ms ρ) := by
  have hids := identities_abs_of_delta E F vk τ ch inst pr V C N ms ρ env hA hK hD hfixSize hms
    hpr henv hqLimbs hForms hxPower htag hlinEval
  obtain ⟨hlin, hcheck, -⟩ := hids
  subst henv
  have hI := interpolates_extractEnv_of_keyOf (P := P) hK ms ρ ch.user inst
  exact satisfied_of_layer_sound C ch inst (extract (P := P) C τ N ms ρ) ms ρ
    (extractEnv (P := P) C τ N ms ρ ch.user inst) ρ.poly hK rfl hI hlin hcheck hr hy hx
    hβP hγ cl hcl hθ hβL


/-! ## Concrete pending wiring: bad sets and the opening residual -/

/-- The polynomial of a point message `Q` in a list `ms`, read from the message-indexed
    coefficient polynomials, or `0` if no message carries `Q`. -/
noncomputable def pointPolyOf (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (Q : G₁) : Polynomial (Fr p) := by
  classical
  exact if h : ∃ j : Fin ms.length, ms.get j = Msg.g1 Q then polys (Classical.choose h).1 else 0

/-- A pair of opening claims with the same commitment but different assigned polynomials.
    The indices and bounds are data so that classical choice yields a usable pair directly. -/
structure ClaimCollision (claims : List (Fr p × G₁ × Fr p))
    (qpoly : ℕ → Polynomial (Fr p)) where
  k : ℕ
  k' : ℕ
  hk : k < claims.length
  hk' : k' < claims.length
  com : claims[k].2.1 = claims[k'].2.1
  polyNe : qpoly k ≠ qpoly k'

/-- The opening claims are inconsistent precisely when such a pair exists. -/
def ClaimInconsistent (claims : List (Fr p × G₁ × Fr p))
    (qpoly : ℕ → Polynomial (Fr p)) : Prop := Nonempty (ClaimCollision claims qpoly)

/-- The nonzero polynomial selected by an opening-claim collision. -/
noncomputable def claimCollisionDiff (claims : List (Fr p × G₁ × Fr p))
    (qpoly : ℕ → Polynomial (Fr p)) (h : ClaimInconsistent claims qpoly) : Polynomial (Fr p) :=
  qpoly (Classical.choice h).k - qpoly (Classical.choice h).k'

/-- **The opening residual of a run**: the residual of the opening grouping on the challenge
    list of `ch`, (`Γ.fin − v − (X − x3)·π`). -/
noncomputable def openingResidual (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (N : ℕ)
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) :
    Polynomial (Fr p) :=
  let chL := challengeList vk ch
  let chC := chOfPrefix C.cs chL
  let Γ := openingGrouped E C F vk inst ms polys chL
  let pr := Abstract.Abs.parse vk F ms
  Γ.residual (weight F E.field chC.x1) (weight F E.field chC.x4) chC.x2 chC.x3
    (fun i => pr.qEvals.getD i.1 0) (polys (idxFCom vk F))
    (pointPolyOf ms polys pr.pi)

/-- **The error polynomial of a run.**  On consistent opening claims this is exactly the opening
    residual.  If equal commitments have different assigned query polynomials, it is instead the
    difference at one such pair.  That difference is fixed before `τ`, is nonzero, and vanishes at
    `τ` because the two commitments are equal.  Thus the existing root outcome also covers the
    algebraic-commitment obstruction isolated in C32, without an extra hypothesis on T3. -/
noncomputable def openingErrPoly (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (N : ℕ)
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) :
    Polynomial (Fr p) :=
  let chC := chOfPrefix C.cs (challengeList vk ch)
  let pr := Abstract.Abs.parse vk F ms
  match Formulas.identitiesOf E.delta vk F inst chC pr.evals with
  | none => openingResidual E C F vk inst N ms polys ch
  | some ids =>
      let linE := linEvalOf chC ids
      let linC := linComOf vk chC pr ids
      match Formulas.claimsOf vk F chC.x pr linC linE with
      | none => openingResidual E C F vk inst N ms polys ch
      | some claims =>
          letI := Classical.propDecidable
          let qpoly := fun k => queryPoly C F vk chC polys ids k
          if h : ClaimInconsistent claims qpoly then claimCollisionDiff claims qpoly h
          else openingResidual E C F vk inst N ms polys ch

/-- **The record with the concrete bad sets and opening residual**; the game fields are inherited
    from `base`, so this does not invent vacuous values for T4. -/
noncomputable def soundPending (base : Pending p G₁ G₂ Gₜ) : Pending p G₁ G₂ Gₜ where
  badSet := fun E C F vk N inst j ms polys chPrefix =>
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst j ms polys
      chPrefix
  roundDegree := fun E C F N j =>
    roundDegree (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F N j
  errPoly := fun E C F vk inst N ms polys ch =>
    openingErrPoly (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst N ms
      polys ch
  Prover := base.Prover
  ksExperiment := base.ksExperiment
  rootAdvantage := base.rootAdvantage
  rounds := fun C => roundsC (p := p) C
  roundError := base.roundError

@[simp] theorem soundPending_badSet (base : Pending p G₁ G₂ Gₜ) (E : VerifierEnv p G₁ G₂ Gₜ)
    (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁) (N : ℕ)
    (inst : Array (Fr p)) (j : ℕ) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) :
    (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) base).badSet
      E C F vk N inst j ms polys chPrefix =
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst j ms polys
      chPrefix := rfl

@[simp] theorem soundPending_roundDegree (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features) (N : ℕ) (j : ℕ) :
    (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) base).roundDegree
      E C F N j =
    roundDegree (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F N j := rfl

@[simp] theorem soundPending_errPoly (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (N : ℕ)
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) :
    (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) base).errPoly
      E C F vk inst N ms polys ch =
    openingErrPoly (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst N ms
      polys ch := rfl

@[simp] theorem soundPending_rounds (base : Pending p G₁ G₂ Gₜ) (C : Circuit (Fr p)) :
    (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) base).rounds C =
    roundsC (p := p) C := rfl

/-- **`Layers.BadChallenge` for the concrete record**: a membership in `badSet` at round `j` of
    the prefix `(challengeList vk ch).take j` gives the bad-challenge disjunct. -/
theorem badChallenge_of_mem_badSet_sound (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms) (ch : Challenges (Fr p))
    (j : ℕ) (v : Fr p) (hj : j < roundsC (p := p) C)
    (hv : (Midfall.Security.challengeList vk ch)[j]? = some v)
    (hval : v ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst j
      (squeezeMsgPrefix vk F j ms) ρ.poly ((Midfall.Security.challengeList vk ch).take j)) :
    (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) base))
      |>.BadChallenge E C F vk τ N inst ms ρ ch := by
  refine ⟨j, ?_, v, hv, ?_⟩
  · simpa only [Layers.ofLayers, soundPending] using hj
  · simpa only [Layers.ofLayers, soundPending, squeezeMsgPrefix] using hval

/-- A membership in a layer bad set of a named round lifts to `badSet` at its offset.  The
    opening rounds are stated for the `x1` branch; the others are the same unfolding. -/
theorem mem_badSet_x1_iff (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) (v : Fr p)
    (hcs : vk.cs = C.cs) :
    v ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
        (uLenOf C.cs + 6) ms polys chPrefix ↔
      v ∈ x1Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst ms polys
        chPrefix := by
  have h0 : uLenOf C.cs + 6 ≠ uLenOf C.cs := by omega
  have h1 : uLenOf C.cs + 6 ≠ uLenOf C.cs + 1 := by omega
  have h2 : uLenOf C.cs + 6 ≠ uLenOf C.cs + 2 := by omega
  have h3 : uLenOf C.cs + 6 ≠ uLenOf C.cs + 3 := by omega
  have h4 : uLenOf C.cs + 6 ≠ uLenOf C.cs + 4 := by omega
  have h5 : uLenOf C.cs + 6 ≠ uLenOf C.cs + 5 := by omega
  simp only [badSet, x1Bad, hcs, if_true, h0, h1, h2, h3, h4, h5, if_false]


theorem mem_badSet_x2_iff (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) (v : Fr p)
    (hcs : vk.cs = C.cs) :
    v ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
        (uLenOf C.cs + 7) ms polys chPrefix ↔
      v ∈ x2Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst ms polys
        chPrefix := by
  have h0 : uLenOf C.cs + 7 ≠ uLenOf C.cs := by omega
  have h1 : uLenOf C.cs + 7 ≠ uLenOf C.cs + 1 := by omega
  have h2 : uLenOf C.cs + 7 ≠ uLenOf C.cs + 2 := by omega
  have h3 : uLenOf C.cs + 7 ≠ uLenOf C.cs + 3 := by omega
  have h4 : uLenOf C.cs + 7 ≠ uLenOf C.cs + 4 := by omega
  have h5 : uLenOf C.cs + 7 ≠ uLenOf C.cs + 5 := by omega
  have h6 : uLenOf C.cs + 7 ≠ uLenOf C.cs + 6 := by omega
  simp only [badSet, x2Bad, hcs, if_true, h0, h1, h2, h3, h4, h5, h6, if_false]

theorem mem_badSet_x3_iff (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) (v : Fr p)
    (hcs : vk.cs = C.cs) :
    v ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
        (uLenOf C.cs + 8) ms polys chPrefix ↔
      v ∈ x3Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst ms polys
        chPrefix := by
  have h0 : uLenOf C.cs + 8 ≠ uLenOf C.cs := by omega
  have h1 : uLenOf C.cs + 8 ≠ uLenOf C.cs + 1 := by omega
  have h2 : uLenOf C.cs + 8 ≠ uLenOf C.cs + 2 := by omega
  have h3 : uLenOf C.cs + 8 ≠ uLenOf C.cs + 3 := by omega
  have h4 : uLenOf C.cs + 8 ≠ uLenOf C.cs + 4 := by omega
  have h5 : uLenOf C.cs + 8 ≠ uLenOf C.cs + 5 := by omega
  have h6 : uLenOf C.cs + 8 ≠ uLenOf C.cs + 6 := by omega
  have h7 : uLenOf C.cs + 8 ≠ uLenOf C.cs + 7 := by omega
  simp only [badSet, x3Bad, hcs, if_true, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

theorem mem_badSet_x4_iff (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) (v : Fr p)
    (hcs : vk.cs = C.cs) :
    v ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
        (uLenOf C.cs + 9) ms polys chPrefix ↔
      v ∈ x4Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst ms polys
        chPrefix := by
  have h0 : uLenOf C.cs + 9 ≠ uLenOf C.cs := by omega
  have h1 : uLenOf C.cs + 9 ≠ uLenOf C.cs + 1 := by omega
  have h2 : uLenOf C.cs + 9 ≠ uLenOf C.cs + 2 := by omega
  have h3 : uLenOf C.cs + 9 ≠ uLenOf C.cs + 3 := by omega
  have h4 : uLenOf C.cs + 9 ≠ uLenOf C.cs + 4 := by omega
  have h5 : uLenOf C.cs + 9 ≠ uLenOf C.cs + 5 := by omega
  have h6 : uLenOf C.cs + 9 ≠ uLenOf C.cs + 6 := by omega
  have h7 : uLenOf C.cs + 9 ≠ uLenOf C.cs + 7 := by omega
  have h8 : uLenOf C.cs + 9 ≠ uLenOf C.cs + 8 := by omega
  simp only [badSet, x4Bad, hcs, if_true, h0, h1, h2, h3, h4, h5, h6, h7, h8, if_false]


/-! ### Named-round branch equalities for `badSet` -/

theorem badSet_theta_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p))
    (hcs : vk.cs = C.cs) :
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
        (uLenOf C.cs) ms polys chPrefix =
      thetaBad (envOf C inst polys chPrefix) C := by
  simp only [badSet, hcs, if_true]

theorem badSet_beta_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p))
    (hcs : vk.cs = C.cs) :
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
        (uLenOf C.cs + 1) ms polys chPrefix =
      betaBad (envOf C inst polys chPrefix) C (chOfPrefix C.cs chPrefix).θ polys := by
  have h0 : uLenOf C.cs + 1 ≠ uLenOf C.cs := by omega
  simp only [badSet, hcs, if_true, if_false, h0, show uLenOf C.cs + 1 = uLenOf C.cs + 1 from rfl]

theorem badSet_gamma_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p))
    (hcs : vk.cs = C.cs) :
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
        (uLenOf C.cs + 2) ms polys chPrefix =
      gammaBad (envOf C inst polys chPrefix) C (chOfPrefix C.cs chPrefix).β := by
  have h0 : uLenOf C.cs + 2 ≠ uLenOf C.cs := by omega
  have h1 : uLenOf C.cs + 2 ≠ uLenOf C.cs + 1 := by omega
  simp only [badSet, hcs, if_true, if_false, h0, h1]

theorem badSet_y_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p))
    (hcs : vk.cs = C.cs) :
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
        (uLenOf C.cs + 4) ms polys chPrefix =
      yBad (envOf C inst polys chPrefix) C polys (chOfPrefix C.cs chPrefix) := by
  have h0 : uLenOf C.cs + 4 ≠ uLenOf C.cs := by omega
  have h1 : uLenOf C.cs + 4 ≠ uLenOf C.cs + 1 := by omega
  have h2 : uLenOf C.cs + 4 ≠ uLenOf C.cs + 2 := by omega
  have h3 : uLenOf C.cs + 4 ≠ uLenOf C.cs + 3 := by omega
  simp only [badSet, hcs, if_true, if_false, h0, h1, h2, h3]

theorem badSet_x_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p))
    (hcs : vk.cs = C.cs) :
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
        (uLenOf C.cs + 5) ms polys chPrefix =
      xBad (envOf C inst polys chPrefix) C F N polys (chOfPrefix C.cs chPrefix) := by
  have h0 : uLenOf C.cs + 5 ≠ uLenOf C.cs := by omega
  have h1 : uLenOf C.cs + 5 ≠ uLenOf C.cs + 1 := by omega
  have h2 : uLenOf C.cs + 5 ≠ uLenOf C.cs + 2 := by omega
  have h3 : uLenOf C.cs + 5 ≠ uLenOf C.cs + 3 := by omega
  have h4 : uLenOf C.cs + 5 ≠ uLenOf C.cs + 4 := by omega
  simp only [badSet, hcs, if_true, if_false, h0, h1, h2, h3, h4]


/-! ## Opening grouping equality -/

/-- The polynomial attached to a commitment value by the opening grouping: the query polynomial
    of the first claim with that commitment, or `0`. -/
noncomputable def claimPoly (claims : List (Fr p × G₁ × Fr p))
    (qpoly : ℕ → Polynomial (Fr p)) (Q : G₁) : Polynomial (Fr p) := by
  classical
  exact match claims.findIdx? (fun c => decide (c.2.1 = Q)) with
  | some k => qpoly k
  | none => 0

private theorem getD_eq_getElem_list {α : Type} {l : List α} {i : ℕ} {d : α}
    (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Dependent function equality for families of finite domains. -/
private theorem heq_fun_fin_congr {α : Type} {β : Type} {n1 n2 : α → ℕ} (hn : n2 = n1)
    {f : (i : α) → Fin (n1 i) → β} {g : (i : α) → Fin (n2 i) → β}
    (h : ∀ (i : α) (j : Fin (n1 i)),
      f i j = g i (Fin.cast (congrFun hn i).symm j)) : HEq f g := by
  cases hn
  apply heq_of_eq
  funext i j
  simpa using h i j

/-- **The abstract opening grouping of `V` is `groupedOfSets` on its claims and sets.** -/
theorem groupedOfSets_eq_ofAbs (V : Abs.Values (Fr p) G₁)
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (claims : List (Fr p × G₁ × Fr p)) (qpoly : ℕ → Polynomial (Fr p))
    (hsets : V.sets = sets) (hclaims : V.queries = claims) :
    Grouped.ofAbs V (claimPoly claims qpoly) = groupedOfSets sets claims qpoly := by
  classical
  subst hsets
  subst hclaims
  have hgeti : ∀ i : Fin V.sets.length, V.sets.getD i.1 ([], []) = V.sets[i.1] :=
    fun i => getD_eq_getElem_list i.2
  unfold Grouped.ofAbs groupedOfSets claimPoly absSet
  rw [Grouped.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · apply heq_of_eq
    funext i
    rw [hgeti i]
  · apply heq_of_eq
    funext i
    rw [hgeti i]
  · refine heq_fun_fin_congr
      (n1 := fun i : Fin V.sets.length => V.sets[i.1].2.length)
      (n2 := fun i : Fin V.sets.length => (V.sets.getD i.1 ([], [])).2.length) ?_ ?_
    · funext i
      rw [hgeti i]
    · intro i j
      simp only [Fin.val_cast, hgeti i]
      rw [getD_eq_getElem_list j.2]
      rfl
  · refine heq_fun_fin_congr
      (n1 := fun i : Fin V.sets.length => V.sets[i.1].2.length)
      (n2 := fun i : Fin V.sets.length => (V.sets.getD i.1 ([], [])).2.length) ?_ ?_
    · funext i
      rw [hgeti i]
    · intro i j
      funext z
      simp only [Fin.val_cast, hgeti i]
      rw [getD_eq_getElem_list j.2]
      rfl


/-- **Reduction of `openingGrouped`** when the identity, claim and set formulas all succeed. -/
theorem openingGrouped_eq_groupedOfSets (E : VerifierEnv p G₁ G₂ Gₜ)
    (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (ids : List (Option ℕ × Fr p))
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (hIds : Formulas.identitiesOf E.delta vk F inst (chOfPrefix C.cs chPrefix)
      (Abstract.Abs.parse vk F ms).evals = some ids)
    (hClaims : Formulas.claimsOf vk F (chOfPrefix C.cs chPrefix).x
      (Abstract.Abs.parse vk F ms)
      (linComOf vk (chOfPrefix C.cs chPrefix) (Abstract.Abs.parse vk F ms) ids)
      (linEvalOf (chOfPrefix C.cs chPrefix) ids) = some claims)
    (hSets : Formulas.setsOf ((queryShape vk F).map (·.1)) claims = some sets) :
    openingGrouped E C F vk inst ms polys chPrefix =
      groupedOfSets sets claims
        (fun k => queryPoly C F vk (chOfPrefix C.cs chPrefix) polys ids k) := by
  unfold openingGrouped
  simp only [hIds, hClaims, hSets]

/-- The linearisation commitment of `Assembly.Bad` is `Abs.linComOf`. -/
theorem linComOf_eq_absLinComOf (vk : VerifyingKey (Fr p) G₁) (ch : Challenges (Fr p))
    (pr : Abs.Proof (Fr p) G₁) (arr : Array (Option ℕ × Fr p)) :
    linComOf vk ch pr arr.toList = Abs.linComOf vk ch.x ch.y pr.limbs arr := by
  unfold linComOf Abs.linComOf
  simp only [Array.length_toList, Array.getElem?_toList]
  rfl

/-- The linearisation evaluation of `Assembly.Bad` is `Abs.linEvalOf`. -/
theorem linEvalOf_toList (ch : Challenges (Fr p)) (arr : Array (Option ℕ × Fr p)) :
    linEvalOf ch arr.toList = Abs.linEvalOf ch.y arr := by
  unfold linEvalOf Abs.linEvalOf
  rw [Array.length_toList]
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [Array.getElem?_toList]
  rfl


/-- **The abstract grouping equals the concrete `openingGrouped`** of the module, with its
    query polynomials. -/
theorem groupedOfAbs_eq_openingGrouped (E : VerifierEnv p G₁ G₂ Gₜ)
    (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (pr : Abs.Proof (Fr p) G₁)
    (V : Abs.Values (Fr p) G₁) (ch : Challenges (Fr p)) (chPrefix : List (Fr p))
    (polys : ℕ → Polynomial (Fr p))
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hpr : pr = Abs.parse vk F ms)
    (hch : ch = chOfPrefix C.cs chPrefix) :
    Grouped.ofAbs V
      (claimPoly V.queries
        (fun k => queryPoly C F vk ch polys V.ids.toList k)) =
      openingGrouped E C F vk inst ms polys chPrefix := by
  rw [hch, hpr] at hA
  rw [hch]
  let chC := chOfPrefix C.cs chPrefix
  have hA' : Abs.AcceptsZS E F vk τ chC inst (Abs.parse vk F ms) V := hA
  have hlinCom : linComOf vk chC (Abs.parse vk F ms) V.ids.toList = V.linCom := by
    rw [linComOf_eq_absLinComOf vk chC (Abs.parse vk F ms) V.ids]
    exact hA'.linCom.symm
  have hlinEval : linEvalOf chC V.ids.toList = V.linEval := by
    rw [linEvalOf_toList]
    unfold Abs.linEvalOf
    exact hA'.linEval.symm
  have hclaims : Formulas.claimsOf vk F chC.x (Abs.parse vk F ms) V.linCom V.linEval =
      some V.queries := hA'.queries
  have hclaims' : Formulas.claimsOf vk F chC.x (Abs.parse vk F ms)
      (linComOf vk chC (Abs.parse vk F ms) V.ids.toList)
      (linEvalOf chC V.ids.toList) = some V.queries := by
    rw [hlinCom, hlinEval]
    exact hclaims
  rw [openingGrouped_eq_groupedOfSets E C F vk inst ms polys chPrefix
    V.ids.toList V.queries V.sets hA'.identities hclaims' hA'.grouped]
  exact groupedOfSets_eq_ofAbs V V.sets V.queries
    (fun k => queryPoly C F vk chC polys V.ids.toList k) rfl rfl


/-! ## Size bounds for the opening guards -/

private theorem divCeil_le_self {a b : ℕ} (hb : 1 ≤ b) : divCeil a b ≤ a := by
  unfold divCeil
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · refine Nat.div_le_of_le_mul ?_
    have h1 := Nat.mul_le_mul ha hb
    zify [show 1 ≤ a + b by omega] at *
    nlinarith

private theorem length_le_flatten_of_nonempty {α : Type} :
    ∀ l : List (List α), (∀ x ∈ l, x.length ≠ 0) → l.length ≤ l.flatten.length
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x.length ≠ 0 := h x List.mem_cons_self
    have hxs := length_le_flatten_of_nonempty xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hpos : 1 ≤ x.length := Nat.one_le_iff_ne_zero.mpr hx
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

/-- The number of helper commitments of a lookup is at most its input count. -/
theorem helperCount_le_input (vk : VerifyingKey (Fr p) G₁)
    (L : LogupBatchedArgument (Fr p)) :
    helperCount vk.csDegree L ≤ L.inputExpressions.size := by
  unfold helperCount
  cases hck : L.chunkByDegree vk.csDegree with
  | error _ => exact Nat.zero_le _
  | ok c =>
    have hok := Midfall.Proofs.Quotient.chunkByDegree_ok hck
    have hflat := chunkByDegree_flatten hck
    have hne : ∀ xs ∈ c.inputExpressionChunks.toList.map Array.toList, xs.length ≠ 0 := by
      intro xs hxs
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hxs
      have hi' : i < c.inputExpressionChunks.toList.length := by simpa using hi
      let x : Array (Array (Expression (Fr p))) := c.inputExpressionChunks.toList.get ⟨i, hi'⟩
      have hxmem : x ∈ c.inputExpressionChunks.toList := List.get_mem _ _
      have hxarr : x ∈ c.inputExpressionChunks := Array.mem_toList_iff.mp hxmem
      have hne0 : x.size ≠ 0 := hok.2 x hxarr
      have hxs_eq : xs = x.toList := by
        rw [← hget]
        simp only [List.getElem_map]
        congr 1
      intro hzero
      apply hne0
      have hxlen : xs.length = x.size := by rw [hxs_eq]; simp
      omega
    have hlen := length_le_flatten_of_nonempty
      (c.inputExpressionChunks.toList.map Array.toList) hne
    have hflat' : (c.inputExpressionChunks.toList.map Array.toList).flatten.length =
        L.inputExpressions.size := by rw [hflat]; simp
    have hlen' : c.inputExpressionChunks.toList.length ≤ L.inputExpressions.size := by
      rw [← hflat']; simpa using hlen
    simpa [LogupChunkedArgument.numChunks, Array.length_toList] using hlen'

/-- The permutation chunk count is at most the number of permutation columns. -/
theorem permSets_le_columns (vk : VerifyingKey (Fr p) G₁) (hdeg : 3 ≤ vk.csDegree) :
    permSets vk ≤ vk.cs.permutation.columns.size := by
  unfold permSets Permutation.numChunksOf
  exact divCeil_le_self (by omega)

private theorem sum_map_const_nat {α : Type} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_mul, one_mul]
      exact Nat.add_comm _ _

private theorem permShape_length_le (vk : VerifyingKey (Fr p) G₁) :
    (permShape (permSets vk) (blinding vk)).length ≤ 3 * permSets vk := by
  unfold permShape
  simp only [List.length_append, List.length_flatMap, List.length_map, List.length_cons,
    List.length_nil, List.length_range, List.length_drop, List.length_reverse]
  have h1 : ((List.range (permSets vk)).map fun _ : ℕ => 2).sum = 2 * permSets vk := by
    rw [sum_map_const_nat]; simp [Nat.mul_comm]
  rw [h1]
  have h2 : ((List.range (permSets vk)).reverse.drop 1).length ≤ permSets vk := by
    simp
  omega

private theorem lookupPart_length_le (vk : VerifyingKey (Fr p) G₁) :
    (((List.range vk.cs.lookups.size).zip (helperCounts vk)).flatMap
      (fun e => lookupShape e.1 e.2)).length ≤
      (vk.cs.lookups.toList.map fun L => L.inputExpressions.size + 3).sum := by
  rw [List.length_flatMap]
  have hlen : (helperCounts vk).length = vk.cs.lookups.size := by
    simp [helperCounts]
  have hzlen : ((List.range vk.cs.lookups.size).zip (helperCounts vk)).length =
      vk.cs.lookups.size := by simp [List.length_zip, hlen]
  have hsum : (((List.range vk.cs.lookups.size).zip (helperCounts vk)).map
      (fun e => (lookupShape e.1 e.2).length)).sum =
      (((List.range vk.cs.lookups.size).zip (helperCounts vk)).map
        (fun e => e.2 + 3)).sum := by
    congr 1
    apply List.map_congr_left
    intro e he
    unfold lookupShape
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
      List.length_range]
    ring
  rw [hsum]
  have hmap : ((List.range vk.cs.lookups.size).zip (helperCounts vk)).map Prod.snd =
      helperCounts vk :=
    Midfall.Security.Abstract.RowIds.map_snd_zip_eq_right (by simp [List.length_zip, hlen])
  have h1 : (((List.range vk.cs.lookups.size).zip (helperCounts vk)).map
        (fun e => e.2 + 3)).sum =
      ((helperCounts vk).map (· + 3)).sum := by
    calc (((List.range vk.cs.lookups.size).zip (helperCounts vk)).map
          (fun e => e.2 + 3)).sum
        = ((((List.range vk.cs.lookups.size).zip (helperCounts vk)).map Prod.snd).map
            (fun x => x + 3)).sum := by
          rw [List.map_map]
          rfl
      _ = ((helperCounts vk).map (· + 3)).sum := by rw [hmap]
  rw [h1]
  simp only [helperCounts, List.map_map, Function.comp_def]
  -- termwise helperCount ≤ inputExpressions.size
  have hterm : ∀ (L : LogupBatchedArgument (Fr p)) (n : ℕ),
      helperCount vk.csDegree L = n → n + 3 ≤ L.inputExpressions.size + 3 := by
    intro L n hn
    have := helperCount_le_input vk L
    omega
  -- induction on lookups list
  have aux : ∀ l : List (LogupBatchedArgument (Fr p)),
      ((l.map (fun L => helperCount vk.csDegree L + 3)).sum) ≤
        (l.map (fun L => L.inputExpressions.size + 3)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons L l ih =>
      simp only [List.map_cons, List.sum_cons]
      have := helperCount_le_input vk L
      omega
  simpa [Function.comp_def] using aux vk.cs.lookups.toList

/-- The number of opening query shapes is at most `qBound C` for the key of `C`. -/
theorem queryShape_length_le_qBound {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    (queryShape vk F).length ≤ qBound C := by
  classical
  have hcs : vk.cs = C.cs := hK.cs
  have hdeg3 : 3 ≤ vk.csDegree := hK.shape.trace.degree
  have hsigma : vk.permutation.commitments.size = vk.cs.permutation.columns.size :=
    hK.shape.trace.counts.2.1
  have hperm := permShape_length_le vk
  have hcols := permSets_le_columns vk hdeg3
  have hlook := lookupPart_length_le vk
  -- unfold queryShape and qBound, rewrite vk.cs to C.cs
  rw [hcs] at hsigma
  rw [hcs] at hlook
  unfold queryShape qBound
  simp only [hcs, List.length_append, List.length_map, List.length_flatMap,
    List.length_cons, List.length_nil, List.length_range, Array.length_toList]
  -- Need account for filtered instance/fixed length via length_filter_le.
  have hinst : (List.filter (fun q : Column × Rotation => decide (q.1.index < committedColumns F))
      (C.cs.instanceQueries.toList)).length ≤ C.cs.instanceQueries.size := by
    simpa using List.length_filter_le
      (fun q : Column × Rotation => decide (q.1.index < committedColumns F))
      (C.cs.instanceQueries.toList)
  have hfixf : (List.filter (fun q : Column × Rotation =>
      !C.cs.hasSimpleSelectorCol q.1.index) C.cs.fixedQueries.toList).length ≤
      C.cs.fixedQueries.size := by
    simpa using List.length_filter_le
      (fun q : Column × Rotation => !C.cs.hasSimpleSelectorCol q.1.index)
      (C.cs.fixedQueries.toList)
  have hsigma_eq : vk.permutation.commitments.size =
      C.cs.permutation.columns.size := hsigma
  have hpermC : (permShape (permSets vk) (blinding vk)).length ≤
      3 * C.cs.permutation.columns.size := by
    rw [hcs] at hcols
    omega
  have hlookC : (((List.range C.cs.lookups.size).zip (helperCounts vk)).flatMap
      (fun e => lookupShape e.1 e.2)).length ≤
      (C.cs.lookups.toList.map fun L => L.inputExpressions.size + 3).sum := hlook
  have hlookC' : (((List.range C.cs.lookups.size).zip (helperCounts vk)).map
      (fun e => (lookupShape e.1 e.2).length)).sum ≤
      (C.cs.lookups.toList.map fun L => L.inputExpressions.size + 3).sum := by
    simpa [List.length_flatMap] using hlookC
  have htotal := hinst
  have hselfix := hfixf
  have hreg := hpermC
  have hsig := hsigma_eq
  have hlook' := hlookC'
  omega

/-- The union of the points of `groupedOfSets` has at most as many points as there are claims. -/
theorem groupedOfSets_allPts_card_le (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (claims : List (Fr p × G₁ × Fr p)) (slots : List (Option CommitSlot))
    (qpoly : ℕ → Polynomial (Fr p))
    (h : Formulas.setsOf slots claims = some sets) :
    (groupedOfSets sets claims qpoly).allPts.card ≤ claims.length := by
  have hb := setsOf_card_bounds slots claims sets h
  have hsub : (groupedOfSets sets claims qpoly).allPts ⊆
      (claims.map (fun c => c.1)).toFinset := by
    intro z hz
    rw [Grouped.allPts, Finset.mem_biUnion] at hz
    obtain ⟨i, -, hi⟩ := hz
    rw [List.mem_toFinset]
    have hzi : z ∈ (sets.getD i.1 ([], [])).1 := by
      simpa [groupedOfSets, List.mem_toFinset] using hi
    have hi' : i.1 < sets.length := by simpa [groupedOfSets] using i.2
    have hS : sets.getD i.1 ([], []) ∈ sets := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact List.getElem_mem hi'
    exact hb.2 _ hS |>.2.2 z hzi
  exact le_trans (Finset.card_le_card hsub)
    (by simpa using List.toFinset_card_le (claims.map (fun c => c.1)))

/-! ## Opening guards for `openingGrouped` -/

/-- The empty grouping satisfies the opening guard. -/
theorem emptyGrouped_openingGuard1 (C : Circuit (Fr p)) :
    openingGuard1 (emptyGrouped p) C := by
  refine ⟨?_, ?_, ?_⟩
  · simp [emptyGrouped]
  · intro i; exact i.elim0
  · intro i; exact i.elim0

/-- The empty grouping has no opening points. -/
theorem emptyGrouped_allPts_card_le (C : Circuit (Fr p)) :
    (emptyGrouped p).allPts.card ≤ qBound C := by
  have h : (emptyGrouped p).allPts = ∅ := by
    ext z
    rw [Grouped.allPts, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨i, _⟩
    exact i.elim0
  rw [h]
  simp

/-- **The opening guard holds on a grouping built from `setsOf`.** The number of sets, points
    per set and members per set are bounded by the number of claims, which is the length of the
    key's query shape and hence at most `qBound C`. -/
theorem groupedOfSets_openingGuard1 {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (qpoly : ℕ → Polynomial (Fr p))
    (hClaimsLen : claims.length = (queryShape vk F).length)
    (hSets : Formulas.setsOf ((queryShape vk F).map (·.1)) claims = some sets) :
    openingGuard1 (groupedOfSets sets claims qpoly) C := by
  have hb := setsOf_card_bounds ((queryShape vk F).map (·.1)) claims sets hSets
  have hnd := setsOf_points_nodup ((queryShape vk F).map (·.1)) claims sets hSets
  have hq := queryShape_length_le_qBound hK
  have hcle : claims.length ≤ qBound C := by rw [hClaimsLen]; exact hq
  refine ⟨?_, ?_, ?_⟩
  · show sets.length ≤ qBound C
    exact le_trans hb.1 hcle
  · intro i
    have hi : i.1 < sets.length := by simpa [groupedOfSets] using i.2
    have hmem : sets[i.1] ∈ sets := List.getElem_mem hi
    show ((sets.getD i.1 ([], [])).1.toFinset).card ≤ qBound C
    rw [getD_eq_getElem_list hi]
    rw [List.toFinset_card_of_nodup (hnd sets[i.1] hmem)]
    exact le_trans (hb.2 sets[i.1] hmem).1 hcle
  · intro i
    have hi : i.1 < sets.length := by simpa [groupedOfSets] using i.2
    have hmem : sets[i.1] ∈ sets := List.getElem_mem hi
    show (sets.getD i.1 ([], [])).2.length ≤ qBound C
    rw [getD_eq_getElem_list hi]
    exact le_trans (hb.2 sets[i.1] hmem).2.1 hcle

/-- **The opening guard is unconditional on `openingGrouped`** (the failure branches return the
    empty grouping, where all bounds are `0 ≤ qBound C`). -/
theorem openingGuard1_openingGrouped (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (hK : KeyOf (P := P) C F τ N vk) :
    openingGuard1 (openingGrouped E C F vk inst ms polys chPrefix) C := by
  let ch := chOfPrefix C.cs chPrefix
  let pr := Abstract.Abs.parse vk F ms
  unfold openingGrouped
  dsimp only
  cases hIds : Formulas.identitiesOf E.delta vk F inst
      (chOfPrefix C.cs chPrefix) (Abstract.Abs.parse vk F ms).evals with
  | none => exact emptyGrouped_openingGuard1 C
  | some ids =>
    dsimp only
    cases hClaims : Formulas.claimsOf vk F (chOfPrefix C.cs chPrefix).x
        (Abstract.Abs.parse vk F ms)
        (linComOf vk (chOfPrefix C.cs chPrefix) (Abstract.Abs.parse vk F ms) ids)
        (linEvalOf (chOfPrefix C.cs chPrefix) ids) with
    | none => exact emptyGrouped_openingGuard1 C
    | some claims =>
      dsimp only
      cases hSets : Formulas.setsOf ((queryShape vk F).map (·.1)) claims with
      | none => exact emptyGrouped_openingGuard1 C
      | some sets =>
        dsimp only
        exact groupedOfSets_openingGuard1 hK claims sets _
          ((claimsOf_facts hClaims).1.symm) hSets

/-- **The number of opening sets is at most `qBound C`** (the `x2`/`x4` guard). -/
theorem openingGrouped_m_le_qBound (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (hK : KeyOf (P := P) C F τ N vk) :
    (openingGrouped E C F vk inst ms polys chPrefix).m ≤ qBound C :=
  (openingGuard1_openingGrouped E C F vk τ N inst ms polys chPrefix hK).1

/-- **The union of opening points is at most `qBound C`.** -/
theorem openingGrouped_allPts_card_le (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (hK : KeyOf (P := P) C F τ N vk) :
    (openingGrouped E C F vk inst ms polys chPrefix).allPts.card ≤ qBound C := by
  unfold openingGrouped
  dsimp only
  cases hIds : Formulas.identitiesOf E.delta vk F inst
      (chOfPrefix C.cs chPrefix) (Abstract.Abs.parse vk F ms).evals with
  | none => exact emptyGrouped_allPts_card_le C
  | some ids =>
    dsimp only
    cases hClaims : Formulas.claimsOf vk F (chOfPrefix C.cs chPrefix).x
        (Abstract.Abs.parse vk F ms)
        (linComOf vk (chOfPrefix C.cs chPrefix) (Abstract.Abs.parse vk F ms) ids)
        (linEvalOf (chOfPrefix C.cs chPrefix) ids) with
    | none => exact emptyGrouped_allPts_card_le C
    | some claims =>
      dsimp only
      cases hSets : Formulas.setsOf ((queryShape vk F).map (·.1)) claims with
      | none => exact emptyGrouped_allPts_card_le C
      | some sets =>
        dsimp only
        have hlen : claims.length = (queryShape vk F).length :=
          (claimsOf_facts hClaims).1.symm
        have hcle : claims.length ≤ qBound C := by
          rw [hlen]; exact queryShape_length_le_qBound hK
        exact le_trans (groupedOfSets_allPts_card_le sets claims
          ((queryShape vk F).map (·.1)) _ hSets) hcle

end Midfall.Security.Assembly
