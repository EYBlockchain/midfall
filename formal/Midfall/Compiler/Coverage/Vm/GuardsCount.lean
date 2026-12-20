import Midfall.Compiler.Coverage.Vm.Suitability

/-! Compositional bound for the actual lists of denominator checks. Each chunk contributes at most 32 checks and each native lookup has at most 33 chunks. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Writes

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct (Tree Write)
open Direct.Structured (Bindings Output asTree covered)
open Vm (Term)

open Direct.Structured
open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b a i j d k : Nat} {cs : Array Nat} {B : Bindings}
  {δ : FrR} {s : Streams} {l : Vm.Plan} {O : Output} {x y z : Vm.Term}
  {α β : Type} {xs : List α} {ys : List β}



set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Reader (Group Rows)

def BoundedGuards (e : Except Fault (Guarded α)) (k : Nat) : Prop :=
  Gives e (fun x => x.guards.length ≤ k)

theorem Gives.skip {e : Except Fault α} {f : α → Except Fault β} {Q : β → Prop}
    (h : ∀ a, Gives (f a) Q) : Gives (e >>= f) Q :=
  Gives.step (P := fun _ => True) (fun _ _ => trivial) fun a _ => h a

theorem BoundedGuards.chain {e : Except Fault (Guarded α)} {f : α → Except Fault (Guarded β)}
    (h : BoundedGuards e i) (k : ∀ a, BoundedGuards (f a) j) (hn : i + j ≤ n) :
    BoundedGuards (chain e f) n := by
  unfold BoundedGuards Direct.Structured.chain
  refine Gives.step h fun a ha => Gives.step (k a.value) fun b hb => Gives.ok ?_
  rw [List.length_append]
  exact (Nat.add_le_add ha hb).trans hn

theorem Reader.helper_bound (h : Reader v B) (hi : Initial v n b cs)
    {ps : List (Chunk × Vm.Term)} (hp : ∀ p ∈ ps, Rows v p.1) (u : Helpers Vm.Term) :
    BoundedGuards (helpers (vals v B) B.input.theta B.input.beta ps u) (32*ps.length) := by
  induction ps generalizing u with
  | nil => exact Gives.ok (Nat.zero_le _)
  | cons p ps ih =>
    rw [helpers,List.length_cons]
    rw [List.forall_mem_cons] at hp
    refine BoundedGuards.chain (i := 32) ?_ (ih hp.2) (by omega)
    unfold BoundedGuards helper
    exact Gives.step (h.denominators_ok hi hp.1) fun _ hx => Gives.ok hx.1

theorem Reader.lookup_bound (h : Reader v B) (hi : Initial v n b cs)
    {p : LookupPair Vm.Term} (hp : Group v p.2) (hc : p.2.inputExpressionChunks.size ≤ 33) :
    BoundedGuards (lookupTerms (vals v B) B.input p.1 p.2) (32*33) := by
  let ps := p.2.inputExpressionChunks.toList.zip p.1.helperEvals.toList
  have hh : ∀ z ∈ ps, Rows v z.1 := fun _ hz => hp.rows _ (List.of_mem_zip hz).1
  have hl : ps.length ≤ 33 := by simp only [ps,List.length_zip,Array.length_toList]; omega
  unfold BoundedGuards lookupTerms
  refine Gives.skip fun _ => Gives.skip fun _ => Gives.skip fun _ => ?_
  exact BoundedGuards.chain (h.helper_bound hi hh _) (j := 0)
    (fun _ => Gives.ok le_rfl) (by omega)

theorem Reader.list_bound (h : Reader v B) (hi : Initial v n b cs)
    {ps : List (LookupPair Vm.Term)}
    (hp : ∀ p ∈ ps, Group v p.2 ∧ p.2.inputExpressionChunks.size ≤ 33)
    (u : Array Vm.Term) :
    BoundedGuards (lookupList (vals v B) B.input ps u) (32*33*ps.length) := by
  induction ps generalizing u with
  | nil => exact Gives.ok (Nat.zero_le _)
  | cons p ps ih =>
    rcases p with ⟨ev,arg⟩
    rw [lookupList,List.length_cons]
    rw [List.forall_mem_cons] at hp
    exact BoundedGuards.chain (h.lookup_bound hi hp.1.1 hp.1.2) (fun _ => ih hp.2 _) (by omega)

#assert_axioms Gives.skip [propext, Classical.choice, Quot.sound] native []
#assert_axioms BoundedGuards.chain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.helper_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.lookup_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.list_bound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes
