import Midfall.Proofs.Quotient.Gates
import Midfall.Proofs.Quotient.Program

/-!
# Midfall.Proofs.Quotient.Wf: the compiled program is well-formed

## Purpose
The interpreter's theorems (`loop_sem`, `block_sem`, and the acceptance of the interpreter block)
are about programs that pass the test `Qvm.wf`: every operand in range, every stack access inside
the stack. This file shows that a program the compiler returns passes it, when the layout has the
sizes the compiler asks for. Layer: algebra (SPEC §3), for the compiler (§7.4).

## Main definitions
* `wfOps`: the operands `Qvm.wf` allows.

## Main statements
* `wfFrom_ok`: operands in range and the depth the compiler computed give `wfFrom`.
* `compile_wf`: the compiled program is well-formed.

## Proof strategy
The stack discipline is what `maxDepth` tested, instruction by instruction, with the same depths:
the interpreter keeps the top in a register, so it spills one word less than the depth. That the
operands are in range is the first half of `compile_run`, used for a machine whose values do not
matter. **`wfFrom_ok` has one case per instruction**: with `step_sim` the only other place that a
new instruction of the interpreter changes.

## Assumptions
The sizes of the layout are hypotheses of `compile_wf`.

## References
SPEC §7.1, §7.4; `Midfall/Ir/Qvm/Instr.lean` (`Qvm.wf`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256)
open Midfall.Halo2 Midfall.Ir.Qvm Midfall.Gen.Quotient

/-- **The operands `Qvm.wf` allows**, for a program of `len` bytes. -/
def wfOps (cfg : QCfg) (len : Nat) : Operands where
  const c := cfg.c8 c = true
  addr q := cfg.dptr len q = true
  fold s g := s < cfg.nsel ∧ s < 256 ∧ (g = 0 ∨ g < cfg.npow) ∧ g < 65536
  native
    | .ident k => k < cfg.nident ∧ k < 65536
    | _ => True

/-- The depths along a program are at most the result. -/
theorem maxDepth_le : ∀ {code : List CInstr} {n d m r : Nat}, maxDepth n d m code = .ok r →
    m ≤ r := by
  intro code
  induction code with
  | nil =>
    intro n d m r h
    unfold maxDepth at h
    split at h <;> cases h
    exact le_rfl
  | cons i is ih =>
    intro n d m r h
    unfold maxDepth at h
    split at h
    · exact (Nat.le_max_left ..).trans (ih h)
    · cases h

/-- The operands of `modarith7`, as the interpreter's test has them. -/
theorem ma7_ok {cfg : QCfg} {len : Nat} {m : MA7} (h : MA7Ok (wfOps cfg len) m)
    (hp : m.pairs = []) : m.ok cfg len = true := by
  have t3 : ∀ t, (wfOps cfg len).term t → cfg.t3 len t = true := fun t ht =>
    Bool.and_eq_true_iff.2 ht
  obtain ⟨c, s, l, r, q, e, d⟩ := m
  obtain ⟨h1, h2, ⟨h3, h4, h5, h6⟩, h7, h8, h9, h10⟩ := h
  simp only at hp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  subst hp
  simp only [MA7.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.length_nil,
    List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, Nat.succ_pos _⟩, h5⟩, h6⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases c with
    | none => rfl
    | some c => exact h1 c rfl
  · cases s with
    | none => rfl
    | some s => exact h2 s rfl
  · exact fun b hb => ⟨(h7 b hb).1, fun t ht => t3 t ((h7 b hb).2 t ht)⟩
  · exact fun r hr => ⟨⟨(h8 r hr).1, (h8 r hr).2.1⟩, fun t ht => t3 t ((h8 r hr).2.2 t ht)⟩
  · exact fun t ht => t3 t (h9 t ht)
  · exact fun t ht => ⟨⟨(h10 t ht).1, (h10 t ht).2.1⟩, (h10 t ht).2.2⟩

/-- **A push has room**, when the depth after it fits the stack with the top register. -/
theorem push_room {cfg : QCfg} {a : QAbs} {d d' : Nat} (h : some (d + 1) = some d')
    (hd : d' ≤ cfg.nstack + 1) (ht : a.top = decide (0 < d)) (hs : a.depth = d - 1) :
    (!a.top || decide (a.depth < cfg.nstack)) = true ∧ true = decide (0 < d') ∧
      a.pushD = d' - 1 := by
  cases h
  rw [QAbs.pushD, ht, hs]
  cases d with
  | zero => simp
  | succ d => simpa using hd

/-- **A program is well-formed from a state with `d` words on the stack**, the first of them in the
    top register, when nothing is refused, the operands are in range and the compiler's depth fits
    the stack. One case per instruction of `QInstr`. -/
theorem wfFrom_ok {cfg : QCfg} {len : Nat} : ∀ {code : List CInstr} {prog : List QInstr}
    {n d m r : Nat} {a : QAbs}, toQL code = some prog → (∀ i ∈ code, refusal i = none) →
    (∀ i ∈ code, i.Ok (wfOps cfg len)) → maxDepth n d m code = .ok r → r ≤ cfg.nstack + 1 →
    a.top = decide (0 < d) → a.depth = d - 1 → wfFrom cfg len a prog = true := by
  -- Strategy: induction on the code. `stepDepth` gives the condition on the depth before the
  -- instruction; the instruction's operands give the rest.
  intro code
  induction code with
  | nil =>
    intro prog n d m r a hq _ _ h _ ht _
    cases hq
    unfold maxDepth at h
    split at h <;> [skip; cases h]
    next h0 => simp [wfFrom, ht, h0]
  | cons i code ih =>
    intro prog n d m r a hq hr ho h hd ht hs
    simp only [toQL, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hq
    obtain ⟨q, h1, qs, h2, hq⟩ := hq
    cases hq
    unfold CInstr.toQ at h1
    split at h1 <;> cases h1
    obtain ⟨r1, r2⟩ := List.forall_mem_cons.1 hr
    obtain ⟨o1, o2⟩ := List.forall_mem_cons.1 ho
    unfold maxDepth at h
    split at h <;> [skip; cases h]
    next d' hd' =>
    have hm : d' ≤ cfg.nstack + 1 := ((Nat.le_max_right ..).trans (maxDepth_le h)).trans hd
    have ih := fun a => ih (a := a) h2 r2 o2 h hd
    rw [wfFrom, Bool.and_eq_true]
    unfold stepDepth at hd'
    cases q <;> simp only [CInstr.effect] at hd'
    case pushMem q | pushConstU8 c =>
      obtain ⟨h1, h2, h3⟩ := push_room hd' hm ht hs
      exact ⟨Bool.and_eq_true_iff.2 ⟨o1, h1⟩, ih _ h2 h3⟩
    case modarith7 m =>
      obtain ⟨h1, h2, h3⟩ := push_room hd' hm ht hs
      have hp : m.proved = true := by
        cases hp : m.proved with
        | true => rfl
        | false => simp [refusal, hp] at r1
      exact ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨ma7_ok o1 (List.isEmpty_iff.1 hp), hp⟩,
        h1⟩, ih _ h2 h3⟩
    case lin7 ts =>
      obtain ⟨h1, h2, h3⟩ := push_room hd' hm ht hs
      refine ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true o1.1, ?_⟩, h1⟩,
        ih _ h2 h3⟩
      exact List.all_eq_true.2 fun t h => Bool.and_eq_true_iff.2 (o1.2 t h)
    case add | mul =>
      split at hd' <;> cases hd'
      next h2 =>
      exact ⟨by simp [wfStep, ht, hs]; omega, ih _ (by simp [stepAbs]; omega)
        (by simp [stepAbs, hs])⟩
    case neg =>
      split at hd' <;> cases hd'
      next h1 => exact ⟨ht.trans (decide_eq_true h1), ih _ ht hs⟩
    case addConstU8 c | mulConstU8 c | addMemU16 q | mulMemU16 q =>
      split at hd' <;> cases hd'
      next h1 =>
      exact ⟨Bool.and_eq_true_iff.2 ⟨ht.trans (decide_eq_true h1), o1⟩, ih _ ht hs⟩
    case addConstMem q c | addProd q c | runProdConst ts =>
      split at hd' <;> cases hd'
      next h1 =>
      refine ⟨Bool.and_eq_true_iff.2 ⟨ht.trans (decide_eq_true h1), Bool.and_eq_true_iff.2 ?_⟩,
        ih _ ht hs⟩
      first
        | exact o1
        | exact o1.symm
        | exact ⟨decide_eq_true o1.1, List.all_eq_true.2 fun t h => by
            obtain ⟨b1, b2, b3⟩ := o1.2 t h
            exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨b2, b3⟩, b1⟩⟩
    case foldSelector s g =>
      split at hd' <;> cases hd'
      next h1 =>
      subst h1
      obtain ⟨b1, b2, b3, b4⟩ := o1
      exact ⟨by simp [wfStep, ht, hs, b1, b2, b3, b4], ih _ rfl hs⟩
    case native k =>
      split at hd' <;> cases hd'
      refine ⟨?_, ih _ rfl rfl⟩
      cases k with
      | ident k => exact Bool.and_eq_true_iff.2 ⟨decide_eq_true o1.1, decide_eq_true o1.2⟩
      | _ => rfl

section
variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **The compiled program is well-formed.**

    In words: when `compile` succeeds, the interpreter has all instructions of the program (`hq`),
    and the interpreter's memory has the sizes the compiler computed, then the program passes the
    test `Qvm.wf` of the interpreter's theorems.

    Hypotheses, all about the layout `cfg` that the generator chooses:
    * `hp`: a scalar fits a word.
    * `ht`: the constant table in the key contract starts with the program's.
    * `ha`: every address that `L` gives is that of a word of the data region.
    * `hc`: the layout ends below `2^32`, and its key has a tail (`QCfg.ok`).
    * `hs`, `hd`, `hi`: there are as many buckets, stack words and native identities as the compiler
      counted; the stack is one word shorter than the depth, because the top is in a register.
    * `hw`: the table of powers has the words Rust gives it: none when no power is needed.

    What it does not say: that `compile` succeeds, or what the program computes.

    Used by: the theorems on the interpreter block, `loop_sem`, `block_sem` and the block's
    acceptance. -/
theorem compile_wf (hp : p < 2 ^ 256) {cs : ConstraintSystem (Fr p)} {deg : Nat} {L : QLayout}
    {forms : List Form} {P : Program p} (h : compile cs deg L forms = .ok P)
    {prog : List QInstr} (hq : toQL P.code = some prog) {cfg : QCfg}
    (ht : P.consts <+: cfg.pre.drop cfg.chead)
    (ha : Places L (InData cfg (encodeProg prog).length))
    (hc : cfg.ok (encodeProg prog).length = true) (hs : (selectorCols cs).length ≤ cfg.nsel)
    (hw : powerWords P.maxPower ≤ cfg.npow) (hd : P.maxStack ≤ cfg.nstack + 1)
    (hi : P.natives ≤ cfg.nident) :
    wf cfg prog = true := by
  -- Strategy: `compile_run` for a machine on which every value is zero gives the operands;
  -- `wfFrom_ok` the rest.
  obtain ⟨n, code, C, hdep⟩ := compiled h
  let ids := nativeItems (forms.zip (P.items (P.gates.map fun g => g.expr.den fun _ => 0)))
  let M : Machine p := ⟨cfg.pre.drop cfg.chead, fun _ => 0, 0, nativeEffect 0 ids
    (List.replicate n.perm 0) (List.replicate n.lookup 0)⟩
  have S : Setting M (wfOps cfg (encodeProg prog).length) := ⟨hp, fun c hc => by
    have := (List.getElem?_eq_some_iff.1 hc.2).1
    have h8 := hc.1
    simp only [M, List.length_drop] at this
    simp only [wfOps, QCfg.c8, Bool.and_eq_true, decide_eq_true_eq]
    omega⟩
  suffices ho : ∀ i ∈ P.code, i.Ok (wfOps cfg (encodeProg prog).length) from
    Bool.and_eq_true_iff.2 ⟨hc, wfFrom_ok hq C.accepted ho hdep hd rfl rfl⟩
  refine (compile_run S C ht (fun g hg => ?_) (fun g hg s hs' h8 i hi hi' => ?_)
    (List.length_replicate) (List.length_replicate) (fun k i hk => ⟨fun h16 => ?_, fun A => ?_⟩)
    (fun _ => ⟨trivial, fun _ => rfl⟩) (fun _ => ⟨trivial, fun _ => rfl⟩) Accs.zero).1
  · obtain ⟨G, -, e, -, -, he⟩ := gateIds_from C.gate g hg
    exact (lower_mem ha he).mono fun m hm => by
      cases m with
      | lit q => exact fun h => InData.dptr hm h
      | token t => trivial
  · refine ⟨(gateIds_sel C.gate g hg s hs').trans_le hs, by omega, ?_, by omega⟩
    unfold powerWords at hw
    split at hw <;> omega
  · have hk := (List.getElem?_eq_some_iff.1 hk).1
    rw [nativeItems_length (items_length C (by simp)), ← C.native] at hk
    exact ⟨by omega, by omega⟩
  · exact nativeEffect_ident 0 (List.replicate n.perm 0) (List.replicate n.lookup 0) hk A

end

end Midfall.Proofs.Quotient
