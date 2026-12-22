import Midfall.Proofs.Algebra.Stages.Quotient.LookupEval
import Midfall.Proofs.Algebra.Stages.Quotient.LookupRules

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.LookupInputs: the table of factors of a chunk

## Purpose
Before the products, the lookup body compresses each input of a chunk by `θ`, adds `β`, and stores
the results in the first words of the stack region. This file proves it for both texts that the
generator prints. Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `fresh_prefix`, `bind_prefix`, `emit_prefix`, `compress_prefix`: new lines come after the others.
* `AccRep.stack`: the accumulators survive writes to the stack region.
* `inputList_sem`: the text that treats one input after the other.
* `sharedBase_some`, `sharedPrefix_sem`: the text for inputs that differ in their last word only.
* `inputs_sem`: **the table of `f_i + β`.**

## Proof strategy
One input after the other: by induction on the inputs. All share one scope, and the lines of an
input are what `compress` adds to the lines before (`compress_prefix`); so the values of the scope
stay valid from one input to the next.

Shared prefix: the test `sharedBase` says that input `i` is the first input without its last
expression, followed by a query of the word at `base + 32·i`. So its compressed value is that of the
prefix times `θ`, plus this word; the loop adds the word and `β`.

## Assumptions
None.

## Not covered
The addresses: that the word `base + 32·i` is the one the loop loads is in the annotation, and the
coverage proofs compare it with the printed address.

## References
`Midfall/Ir/Blocks/Quotient/Lookup.lean` (`inputsPC`); Rust `src/lowering/quotient.rs:1629-1650`,
`src/lowering/quotient_numerator/yul_emit.rs:119-183` of `proofs/solidity-verifier`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientBlock)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

/-! ### The lines only grow -/

/-- A new line comes after the others. -/
theorem fresh_prefix (n : Names) (f : String → QStep) : n.lines <+: (n.fresh f).2.lines :=
  List.prefix_append ..

/-- So does the line of a value, if there is a new one. -/
theorem bind_prefix (n : Names) (f : String → QStep) (x : Option String) :
    n.lines <+: (n.bind f x).2.lines := by
  unfold Names.bind
  split
  · exact List.prefix_refl _
  · split
    · exact List.prefix_append ..
    · exact fresh_prefix n f

/-- The lines of a tree come after the others. -/
theorem emit_prefix (v : VExpr) : ∀ n : Names, n.lines <+: (v.emit n).2.lines := by
  induction v with
  | lit c => exact fun n => bind_prefix ..
  | word x w => exact fun n => bind_prefix ..
  | neg a iha => exact fun n => (iha n).trans (bind_prefix ..)
  | pow5 a iha => exact fun n => (iha n).trans (bind_prefix ..)
  | add a b iha ihb => exact fun n => ((iha n).trans (ihb _)).trans (bind_prefix ..)
  | mul a b iha ihb => exact fun n => ((iha n).trans (ihb _)).trans (bind_prefix ..)
  | mul3 a b c iha ihb ihc =>
    exact fun n => (((iha n).trans (ihb _)).trans (ihc _)).trans (bind_prefix ..)

/-- The lines of a compressed list come after the others. -/
theorem compress_prefix (h5 : Bool) (ch : String) : ∀ (es : List NExpr) (acc : Option String)
    (n : Names), n.lines <+: (compress h5 ch es acc n).2.lines
  | [], some _, _ => List.prefix_refl _
  | [], none, _ => fresh_prefix ..
  | _ :: es, _, n =>
      ((emit_prefix _ n).trans (fresh_prefix ..)).trans (compress_prefix h5 ch es _ _)

/-! ### Slots -/

/-- **The accumulators survive every write to the stack region.** -/
theorem AccRep.stack {cfg : QCfg} {y : Fr r} {a : Accs r} {σ σ' : Store} (h : AccRep cfg y a σ)
    (hf : ∀ k, (∀ i, k ≠ .mem "stack" i) → σ' k = σ k) : AccRep cfg y a σ' where
  main := (hf _ (by simp)).trans h.main
  bucket s hs := (hf _ (by simp)).trans (h.bucket s hs)
  pow i h1 h2 := (hf _ (by simp)).trans (h.pow i h1 h2)

/-! ### Input by input -/

section Table
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {cs : ConstraintSystem (Fr r)} {L : QLayout}
  {P : NativePlan} {σ : Store} {E0 : String → U256} {θ β : Fr r} {V : Vars}

/-- **The inputs of a chunk one after the other**, from input `i` on.

    In words: `n` are the lines printed for the inputs before `i`, and `A` the variables that they
    declared in front of the body's variables `V`. Then the lines for the inputs `c` end normally;
    they declare no outer name; the factor of input `i + j` is in word `i + j` of the stack region;
    and no other slot changes.

    `hσ`: the store `σ₁` at this point has the evaluations of the store `σ` at the start; the lines
    before wrote the stack region only. -/
theorem inputList_sem (hr : look V "r" = some rW) (hβ : look V "q_lookup_beta" = some (wd β))
    (hθ : E0 "q_lookup_theta" = wd θ) : ∀ (c : List (List NExpr)) (i : Nat) (n : Names) (A : Vars)
    (σ₁ : Store), (∀ k, σ₁ (.mem "data" k) = σ (.mem "data" k)) →
    Scope (EvalName cs L) ["q_lookup_theta"] (dataMem P.dataBase σ) E0 n →
    (∀ e ∈ A, isOuter e.1 = false) →
    (∀ x, valOf (A ++ V) x = valAfter (dataMem P.dataBase σ) E0 n x) →
    (∀ es ∈ c, ∀ e ∈ es, QueriesOk cs L (dataMem P.dataBase σ) e) →
    HelpersIn C (inputListPC P i c n) →
    ∃ A' σ₂, semL C env ω (toACodeL (inputListPC P i c n)) (A ++ V) σ₁ = .next (A' ++ V) σ₂ ∧
      (∀ e ∈ A', isOuter e.1 = false) ∧
      (∀ j (h : j < c.length), σ₂ (.mem "stack" (i + j)) =
        wd (compN (dataMem P.dataBase σ) θ c[j] + β)) ∧
      ∀ k, (∀ j < c.length, k ≠ .mem "stack" (i + j)) → σ₂ k = σ₁ k := by
  -- Strategy: induction on the inputs. For each: its new lines run (`lines_sem`), the store has the
  -- factor (`val_add`), and the rest starts from the longer scope.
  intro c
  induction c with
  | nil => intro i n A σ₁ _ _ hA _ _ _; exact ⟨A, σ₁, rfl, hA, by simp, fun _ _ => rfl⟩
  | cons es c ih =>
    intro i n A σ₁ hσ hn hA hv hg hh
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.1 hg
    have hm : dataMem P.dataBase σ₁ = dataMem P.dataBase σ := funext fun a => hσ _
    -- the lines of the first input
    have K := compress_val (by decide) P.pow5 (List.mem_singleton_self _) hθ hn g1
    obtain ⟨ls, hl⟩ := compress_prefix P.pow5 "q_lookup_theta" es none n
    have hd : (compress P.pow5 "q_lookup_theta" es none n).2.lines.drop n.lines.length = ls := by
      rw [← hl, List.drop_left]
    rw [inputListPC] at hh ⊢
    rw [hd] at hh ⊢
    obtain ⟨W, e1, e2, e3⟩ := lines_sem C env ω (D := P.dataBase) (σ := σ₁) hl.symm
      (by rw [hm]; exact K.scope) ((look_outer hA).trans hr) (by rw [hm]; exact hv)
      hh.left
    rw [hm] at e3
    -- the store
    let f : Fr r := compN (dataMem P.dataBase σ) θ es + β
    have hA' : ∀ e ∈ W ++ A, isOuter e.1 = false := fun e he => (List.mem_append.1 he).elim
      (e2 e) (hA e)
    rw [← List.append_assoc] at e1 e3
    have e4 : (PExpr.op3 .addmod (pv (compress P.pow5 "q_lookup_theta" es none n).1)
        (pv "q_lookup_beta") (pv "r")).toAExpr.eval env ((W ++ A) ++ V) σ₁ = wd f :=
      val_add ((look_outer hA').trans hr) ((e3 _).trans K.val) (val_var ((look_outer hA').trans hβ))
    obtain ⟨A₂, σ₂, f1, f2, f3, f4⟩ := ih (i + 1) _ (W ++ A) (σ₁.set (.mem "stack" i) (wd f))
      (fun k => by simp [Store.set, hσ]) K.scope hA' e3 g2
      (HelpersIn.right (a := [_]) hh.right)
    refine ⟨A₂, σ₂, ?_, f2, fun j hj => ?_, fun k hk => ?_⟩
    · rw [toACodeL_append, semL_append_next _ e1]
      exact (semL_store _ e4).trans f1
    · cases j with
      | zero =>
        rw [f4 _ fun j _ e => by simp at e; omega]
        simp [Store.set, f]
      | succ j =>
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact f3 j (by simpa using hj)
    · rw [f4 k fun j hj => by
        rw [show i + 1 + j = i + (j + 1) by omega]; exact hk _ (by simpa using hj)]
      have := hk 0 (by simp)
      simpa [Store.set] using fun e => absurd e this

/-! ### Inputs with a shared prefix -/

/-- **What the test for a shared prefix says**: every input is the prefix of the first one, then a
    query whose word is the next one of memory. -/
theorem sharedBase_some {c : List (List NExpr)} {base : Nat} (h : sharedBase c = some base) :
    ∀ i (hi : i < c.length), ∃ k j rot w, w.addr = base + 32 * i ∧
      c[i] = (c.headD []).dropLast ++ [NExpr.col k j rot w] := by
  intro i hi
  cases c with
  | nil => simp at hi
  | cons first c =>
    simp only [sharedBase, List.head?_cons, Option.bind_eq_bind, Option.bind_some] at h
    simp only [guard, Option.bind_eq_some_iff, Option.failure_eq_none, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨-, ⟨⟨-, hn⟩, -⟩, -, ⟨h1, -⟩, b, -, -, ⟨h2, -⟩, rfl⟩ := h
    have h1 := List.all_eq_true.1 h1 _ (List.getElem_mem hi)
    have h2 := List.all_eq_true.1 h2 i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rw [List.getElem?_eq_getElem hi, Option.bind_some, beq_iff_eq, Option.bind_eq_some_iff] at h2
    obtain ⟨e, h3, h4⟩ := h2
    generalize (first :: c)[i] = es at *
    have h5 : ∃ k j rot w, w.addr = b + 32 * i ∧ e = NExpr.col k j rot w := by
      unfold NExpr.addr? at h4
      split at h4 <;> cases h4
      exact ⟨_, _, _, _, rfl, rfl⟩
    obtain ⟨k, j, rot, w, hw, rfl⟩ := h5
    refine ⟨k, j, rot, w, hw, ?_⟩
    rw [List.headD_cons, List.dropLast_eq_take, ← h1.2, ← h1.1, ← List.dropLast_eq_take]
    obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h3
    rw [List.dropLast_concat]

/-- **The inputs of a chunk with a shared prefix.**

    In words: when the test `sharedBase` finds the address `base`, the lines compress the prefix
    once and multiply it by `θ`, and the loop adds to it each input's last word and `β`. At the end
    the factor of input `j` is in word `j` of the stack region; no other slot has changed, and no
    outer name is declared. The same result as `inputList_sem` from the first input on. -/
theorem sharedPrefix_sem (hr : look V "r" = some rW) (hβ : look V "q_lookup_beta" = some (wd β))
    (hθ : look V "q_lookup_theta" = some (wd θ)) {c : List (List NExpr)} {base : Nat}
    (hs : sharedBase c = some base)
    (hg : ∀ es ∈ c, ∀ e ∈ es, QueriesOk cs L (dataMem P.dataBase σ) e)
    (hh : HelpersIn C (sharedPrefixPC P c base)) :
    ∃ A' σ₂, semL C env ω (toACodeL (sharedPrefixPC P c base)) V σ = .next (A' ++ V) σ₂ ∧
      (∀ e ∈ A', isOuter e.1 = false) ∧
      (∀ j (h : j < c.length), σ₂ (.mem "stack" j) =
        wd (compN (dataMem P.dataBase σ) θ c[j] + β)) ∧
      ∀ k, (∀ j < c.length, k ≠ .mem "stack" j) → σ₂ k = σ k := by
  -- Strategy: 1. the lines for the prefix and the product with `θ`, as values; 2. they run; 3. the
  -- loop by `forN_inv`, whose invariant is that the factors before `i` are stored.
  have hb := sharedBase_some hs
  let E0 := valOf V
  have hθ' : E0 "q_lookup_theta" = wd θ := by simp [E0, valOf, hθ]
  have hO : ∀ x ∈ ["q_lookup_theta"], isOuter x = true := by decide
  let pre := (c.headD []).dropLast
  have gp : ∀ e ∈ pre, QueriesOk cs L (dataMem P.dataBase σ) e := by
    intro e he
    cases c with
    | nil => simp [pre] at he
    | cons f c => exact hg f (by simp) e (List.dropLast_subset _ he)
  -- 1. the prefix, times θ
  have K := compress_val hO P.pow5 (List.mem_singleton_self _) hθ'
    (Scope.empty (P := EvalName cs L) (m := dataMem P.dataBase σ)) gp
  have hv1 : valAfter (dataMem P.dataBase σ) E0 (compress P.pow5 "q_lookup_theta" pre none {}).2
      "q_lookup_theta" = wd θ := by
    rw [← hθ']
    exact stepsDen_other _ _ _ fun s hs e => absurd (hO _ (List.mem_singleton_self _))
      (by simp [← e, scope_dst K.scope s hs])
  have U := fresh_spec (naming_outer hO) K.scope
    (.mul · (.nm (compress P.pow5 "q_lookup_theta" pre none {}).1) "q_lookup_theta")
    (fun _ => rfl) (u := wd (compN (dataMem P.dataBase σ) θ pre * θ))
    (by
      rintro _ y (_ | ⟨_, _ | ⟨_, h⟩⟩)
      · exact K.live
      · exact .inl (List.mem_singleton_self _)
      · cases h)
    (fun _ => by
      rw [QStep.den, hv1]
      exact (congrArg (mulR · _) K.val).trans (wd_mul _ _))
  -- 2. the lines run
  rw [sharedPrefixPC] at hh ⊢
  obtain ⟨W, e1, e2, e3⟩ := lines_sem C env ω (D := P.dataBase) (σ := σ) (n := {}) rfl U.scope hr
    (fun _ => rfl) hh.left
  have hu := (e3 _).trans U.val
  have hr' : look (W ++ V) "r" = some rW := (look_outer e2).trans hr
  have hβ' : look (W ++ V) "q_lookup_beta" = some (wd β) := (look_outer e2).trans hβ
  have hou : isOuter ((compress P.pow5 "q_lookup_theta" pre none {}).2.fresh
      (.mul · (.nm (compress P.pow5 "q_lookup_theta" pre none {}).1) "q_lookup_theta")).1 = false :=
    isOuter_qVar _
  generalize ((compress P.pow5 "q_lookup_theta" pre none {}).2.fresh
      (.mul · (.nm (compress P.pow5 "q_lookup_theta" pre none {}).1) "q_lookup_theta")).1 = u at *
  generalize hW : W ++ V = V₁ at *
  have hu' : (look V₁ u).getD 0#256 = wd (compN (dataMem P.dataBase σ) θ pre * θ) := hu
  have ne : ∀ x, isOuter x = true → x ≠ u := by rintro x hx rfl; simp [hx] at hou
  -- 3. the loop
  have hw : ∀ i (hi : i < c.length), σ (.mem "data" (dataIx P.dataBase (base + 32 * i))) =
      wd (compN (dataMem P.dataBase σ) θ c[i] - compN (dataMem P.dataBase σ) θ pre * θ) := by
    intro i hi
    obtain ⟨k, j, rot, w, h1, h2⟩ := hb i hi
    have h3 : QueriesOk cs L (dataMem P.dataBase σ) (.col k j rot w) :=
      hg _ (List.getElem_mem hi) _ (by rw [h2]; simp)
    rw [h2, compN_concat, add_sub_cancel_left, ← word_val h3, h1]
  obtain ⟨_, σ₂, f1, rfl, f2, f3⟩ := forN_inv C env ω c.length "q_lookup_shared_i" (pd 0)
    (.op2 .lt (pv "q_lookup_shared_i") (pd c.length)) (padd (pv "q_lookup_shared_i") (pd 1))
    (fun i => [.letE "q_lookup_shared_off" (.op2 .shl (pd 5) (pv "q_lookup_shared_i")),
        .letE "q_lookup_shared_tail" (.load (padd (pm base) (pv "q_lookup_shared_off")) "data"
          (dataIx P.dataBase (base + 32 * i))),
        .letE "q_lookup_shared_compressed"
          (.op3 .addmod (pv u) (pv "q_lookup_shared_tail") (pv "r")),
        .store (padd (pv "q_lookup_f") (pv "q_lookup_shared_off")) "stack" i
          (.op3 .addmod (pv "q_lookup_shared_compressed") (pv "q_lookup_beta") (pv "r"))]) .line
    (fun i V' σ' => V₁ = V' ∧ (∀ j (h : j < c.length), j < i →
        σ' (.mem "stack" j) = wd (compN (dataMem P.dataBase σ) θ c[j] + β)) ∧
      ∀ k, (∀ j < c.length, k ≠ .mem "stack" j) → σ' k = σ k)
    (V := V₁) (σ := σ) ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    (by rintro j _ _ ⟨rfl, -⟩; rfl) (by
      rintro j hj z _ σ' ⟨rfl, g1, g2⟩
      refine ⟨_, σ'.set (.mem "stack" j) (wd (compN (dataMem P.dataBase σ) θ c[j] + β)), ?_, rfl,
        fun i hi h => ?_, fun k hk => ?_⟩
      · lksem [hr', hβ', hu', g2 (.mem "data" _), hw j hj, ne "q_lookup_shared_i" (by decide),
          ne "q_lookup_shared_off" (by decide), ne "q_lookup_shared_tail" (by decide)]
      · by_cases hij : i = j
        · subst hij; simp [Store.set]
        · simpa [Store.set, hij] using g1 i hi (by omega)
      · simpa [Store.set, hk j hj] using g2 k hk)
  refine ⟨W, σ₂, ?_, e2, fun j hj => f2 j hj hj, f3⟩
  rw [hW, toACodeL_append]
  exact (semL_append_next _ (by exact e1)).trans ((semL_step _ f1).trans rfl)

end Table

/-! ### The table of a chunk -/

/-- The names that the lines of a lookup read from outside are bound by no line. -/
theorem isOuter_lkNames : ∀ x ∈ lkNames, isOuter x = true := by decide

section Chunk
variable {G : Type} [One G] {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan}
  {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps} {rd : Reads (Fr r) G}
  {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The plan of the generated bodies. -/
local notation "natP" => Midfall.Gen.Quotient.QuotientMap.toNativePlan (Plan.quotientMap p)

/-- **The variables of the lookup body are read past the lines**, and so is `r`. -/
theorem look_lkHead {M : Nat} {a : IdIn (Fr r)} {P : NativePlan} {V0 : Vars}
    (hr : look V0 "r" = some rW) : look (lkHead P M a ++ V0) "r" = some rW ∧
      look (lkHead P M a ++ V0) "q_lookup_beta" = some (wd a.beta) ∧
      look (lkHead P M a ++ V0) "q_lookup_theta" = some (wd a.theta) := by
  simp [lkHead, look_cons, hr]

set_option linter.unusedVariables false in -- `hM`: the reviewed statement has it
omit [One G] in
/-- **The table of factors of a chunk.**

    In words: let the chunk `ca` of the key be lowered to `c`, with at most `M` inputs, and let the
    variables be those that the lookup body declares first. Then the lines before the products end
    normally; the first words of the stack region hold the factors `f_i + β`, each input compressed
    by `θ`; the variables that the lines declare hide none of the names that later lines read
    (`Above lkNames`); the accumulators are as before, and only the first `M` words of the stack
    region have changed.

    Hypotheses: `hr`: `r` is the modulus; `hh`: the helpers that the lines call are declared; `hM`:
    the tables have room, which the proof does not need, because slots of the stack region are
    counted and not compared with its size.

    What it does not say: that the lines add an identity; they add none.

    Used by `lkChunk_adds`. -/
theorem inputs_sem (S : QSetting C p vk Q D) {V0 : Vars}
    (hr : look V0 "r" = some rW) {M : Nat} (hM : 3 * M ≤ Q.cfg.nstack)
    {ca : Array (Array (Expression (Fr r)))} {c : List (List NExpr)}
    (hc : ca.toList.mapM (lowerAll vk.cs p.qWords) = .ok c) (hl : c.length ≤ M)
    (hh : ∀ f ∈ Midfall.Gen.Quotient.helpersOf (inputsPC natP c),
      C.F.lookup f.name = some (PFn.sig f).2) :
    AddsBetween Q.cfg (stackPW M) inputs (FactorTab (densT vals ca)) rd.y []
      (· = lkHead natP M vals ++ V0) (Above lkNames (lkHead natP M vals ++ V0))
      (semL C env ω (toACodeL (inputsPC natP c))) := by
  -- Strategy: the two texts give the same result (`sharedPrefix_sem`, `inputList_sem`), in terms of
  -- the lowered inputs; `lowerAll_val` says that these have the values of the key's.
  rintro a _ σ rfl hi ha
  obtain ⟨hr1, hβ, hθ⟩ := look_lkHead (M := M) (a := vals) (P := natP) hr
  have hc := mapM_ok hc
  have hg : ∀ es ∈ c, ∀ e ∈ es, QueriesOk vk.cs p.qWords.toQLayout
      (dataMem p.quotientMap.dataBase σ) e := by
    intro es he
    obtain ⟨x, -, h1⟩ := forall₂_mem hc es he
    exact (lowerAll_val S.toQPlanned hi h1 (vals).theta).2
  -- both ways to fill the table
  have h1 : ∃ A σ', semL C env ω (toACodeL (inputsPC natP c)) (lkHead natP M vals ++ V0) σ =
      .next (A ++ (lkHead natP M vals ++ V0)) σ' ∧ (∀ e ∈ A, isOuter e.1 = false) ∧
      (∀ j (h : j < c.length), σ' (.mem "stack" j) =
        wd (compN (dataMem p.quotientMap.dataBase σ) (vals).theta c[j] + (vals).beta)) ∧
      ∀ k, (∀ j < c.length, k ≠ .mem "stack" j) → σ' k = σ k := by
    rw [inputsPC] at hh ⊢
    split at hh
    · next h => exact sharedPrefix_sem hr1 hβ hθ h hg hh
    · simpa using inputList_sem (E0 := valOf (lkHead natP M vals ++ V0)) hr1 hβ
        (by simp [valOf, hθ]) c 0 {} [] σ (fun _ => rfl) Scope.empty (by simp) (fun _ => rfl) hg hh
  obtain ⟨A, σ', e1, e2, e3, e4⟩ := h1
  have hlen : (densT vals ca).length = c.length := by simp [densT, hc.length_eq]
  refine ⟨_, σ', e1, ⟨A, rfl, fun e he h => ?_⟩, fun i hi' => ?_, ha.stack fun k hk =>
    e4 k fun j _ => hk j, fun k hk => e4 k fun j hj h => hk ⟨j, by omega, h⟩⟩
  · exact absurd (isOuter_lkNames _ h) (by simp [e2 e he])
  · rw [hlen] at hi'
    rw [e3 i hi', densT]
    have hi'' : i < ca.toList.length := by rw [hc.length_eq]; exact hi'
    have h2 : lowerAll vk.cs p.qWords ca.toList[i] = .ok c[i] :=
      (List.forall₂_iff_get.1 hc).2 i hi'' hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi'',
      Option.map_some, Option.getD_some, (lowerAll_val S.toQPlanned hi h2 (vals).theta).1]

end Chunk

end Midfall.Proofs.Algebra.Stages
