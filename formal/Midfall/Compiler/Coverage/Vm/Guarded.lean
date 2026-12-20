import Midfall.Compiler.Coverage.Vm.Denominators
import Midfall.Compiler.Coverage.Vm.Arity

/-! Length, address coverage and depth for every lookup output and every emitted inverse guard. Counts are computed from actual zip lengths, including empty lists. -/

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


namespace Reader

def Counted (B : Bindings) (n : Nat) (es : Array Vm.Term) := Produced B 400 es ∧ es.size = n

def count (p : LookupPair Vm.Term) :=
  min p.2.inputExpressionChunks.size p.1.helperEvals.size + 2

theorem extraction {xs : Array Vm.Term} (h : ∀ x ∈ xs.toList, Good B 256 x) :
    Gives (Logup.swapRemove0 xs) (Good B 256) :=
  Gives.index (i := 0) (name := "proofs/src/plonk/logup.rs:443") h

theorem guarded (h : Reader v B) (hi : Initial v n b cs)
    {p : LookupPair Vm.Term} (he : LookupOk B p.1)
    (hr : Group v p.2) (hn : p.2.inputExpressionChunks.size ≤ 33) :
    Tracked B (lookupTerms (vals v B) B.input p.1 p.2) (Counted B (count p)) := by
  rcases p with ⟨ev,arg⟩
  change LookupOk B ev at he
  change Group v arg at hr
  change arg.inputExpressionChunks.size ≤ 33 at hn
  have ht := h.compressed hi hr.table
  have hs := Gives.array (as := #[arg.selector]) (Q := Good B 256)
    (f := Expression.evaluate (symbolicCallbacks (vals v B))) (by
      rw [show #[arg.selector].toList = [arg.selector] from rfl,List.forall_mem_singleton]
      exact h.expression hi hr.selector)
  let ps := arg.inputExpressionChunks.toList.zip ev.helperEvals.toList
  have hp : ∀ p ∈ ps, Rows v p.1 ∧ Good B 2 p.2 :=
    fun p hp => ⟨hr.rows _ (List.of_mem_zip hp).1,he.2.1 _ (List.of_mem_zip hp).2⟩
  have hlen : ps.length = min arg.inputExpressionChunks.size ev.helperEvals.size := by
    simp [ps]
  have hbound : ps.length ≤ 33 := hlen.trans_le ((min_le_left _ _).trans hn)
  have initial : HAcc B 2 0 (.lit 0,#[]) :=
    ⟨(Good.lit B 0).mono (by decide),fun _ h => (List.not_mem_nil h).elim,rfl⟩
  unfold Tracked lookupTerms
  refine Gives.step ht fun table tb => Gives.step hs fun ss sel =>
    Gives.step (extraction sel.2) fun u hu => ?_
  refine Tracked.chain (h.helper_all hi hp initial le_rfl) ?_
  rintro acc ⟨ha,hw,hl⟩
  refine Tracked.pure ⟨?_,?_⟩
  · have z := he.2.2.1
    have zn := he.2.2.2
    have h₁ := (h.zero.plus h.last).times z
    have h₂ := (zn.minus z).minus (hu.times ha)
    have h₃ := (h₂.times (tb.plus h.beta)).plus he.1
    exact ((Produced.one (h₁.mono (by decide))).append hw).append
      (Produced.one ((h₃.times h.active).mono (by omega)))
  · simp only [Array.size_append,show ∀ x : Vm.Term, #[x].size = 1 from fun _ => rfl,hl,count,
      Nat.zero_add,hlen]; omega

theorem guarded_list (h : Reader v B) (hi : Initial v n b cs)
    {ps : List (LookupPair Vm.Term)} {acc : Array Vm.Term}
    (hp : ∀ p ∈ ps, LookupOk B p.1 ∧ Group v p.2 ∧ p.2.inputExpressionChunks.size ≤ 33)
    (ha : Produced B 400 acc) :
    Tracked B (lookupList (vals v B) B.input ps acc)
      (Counted B (acc.size + (ps.map count).sum)) := by
  induction ps generalizing acc with
  | nil => exact Tracked.pure ⟨ha,rfl⟩
  | cons p ps ih =>
    rcases p with ⟨ev,arg⟩
    rw [lookupList,List.map_cons,List.sum_cons]
    rw [List.forall_mem_cons] at hp
    refine (h.guarded hi hp.1.1 hp.1.2.1 hp.1.2.2).chain ?_
    rintro es ⟨he,hl⟩
    rw [← hl,← Nat.add_assoc,← Array.size_append]
    exact ih hp.2 (ha.append he)

theorem sizes (es : List (Logup.Evals Vm.Term)) (ds : List (LogupChunkedArgument FrR)) :
    (es.zip ds).map count = ((es.map (·.helperEvals.size)).zip ds).map
      (fun x => min x.2.inputExpressionChunks.size x.1 + 2) := by
  induction es generalizing ds with
  | nil => rfl
  | cons e es ih => cases ds <;> simp [ih,count]

theorem lookup_all (h : Reader v B) (hi : Initial v n b cs)
    {ds : Direct.Chunks r} (hd : Direct.chunk v = .ok ds) :
    Tracked B (lookupList (vals v B) B.input (B.input.le.toList.zip ds.toList) #[])
      (Counted B (Vm.counts v B.input.widths ds).2.1) := by
  obtain ⟨ds',hd',he⟩ := Qvm.Emit.native_chunks hi
  cases Except.ok.inj (hd'.symm.trans hd)
  have hg := groups hi _ hd
  have hh : ∀ c ∈ ds.toList, c.inputExpressionChunks.size ≤ 33 := by
    intro c hc
    exact hi.bound c.numChunks (he.symm ▸ List.mem_map_of_mem (f := LogupChunkedArgument.numChunks) hc)
  have hf := h.guarded_list hi (ps := B.input.le.toList.zip ds.toList)
    (fun p hp => ⟨h.lookups _ (List.of_mem_zip hp).1,hg _ (List.of_mem_zip hp).2,
      hh _ (List.of_mem_zip hp).2⟩)
    (acc := #[]) (fun _ hz => (List.not_mem_nil hz).elim)
  rw [Array.size_empty,Nat.zero_add,sizes] at hf
  exact hf

end Reader

#assert_axioms Reader.extraction [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.guarded_list [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.lookup_all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

