import Midfall.Compiler.Coverage.Flow.GuardChunks

/-! Lookup guards read only addresses bound to a symbolic input or scalar. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Guards

open Direct.Structured
variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {I : Inputs} {δ : Fr r}


variable {α β : Type}

def Clean (B : Bindings) (e : Except Fault (Guarded α)) :=
  ∃ z, e = .ok z ∧ z.guards.all (covered B) = true

theorem Clean.chain {e : Except Fault (Guarded α)} {f : α → Except Fault (Guarded β)}
    (h : Clean B e) (k : ∀ a, Clean B (f a)) : Clean B (chain e f) := by
  obtain ⟨x,hx,hg⟩ := h
  obtain ⟨y,hy,hh⟩ := k x.value
  refine ⟨⟨x.guards ++ y.guards,y.value⟩,?_,by simp [hg,hh]⟩
  simp only [Direct.Structured.chain,hx,bind,Except.bind,hy]
  rfl

abbrev values (v : Key) (B : Bindings) := B.input.queries v.cs

theorem covered_fold {ts : List Vm.Term} {θ z : Vm.Term}
    (ht : ∀ x ∈ ts, covered B x = true) (hθ : covered B θ = true) (hz : covered B z = true) :
    covered B (ts.foldl (fun a x => Vm.Term.add (.mul a θ) x) z) = true := by
  induction ts generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih (fun y hy => ht y (List.mem_cons_of_mem _ hy))
    simp [covered,hθ,hz,ht x List.mem_cons_self]

theorem Reader.compress {es : Array (Expression (Fr r))} (h : Reader v B) (hrow : Row v es) :
    Good B (compress (values v B) B.input.theta es) := by
  have hr : ∀ e ∈ es.toList, ∃ z, Expression.evaluate (symbolicCallbacks (values v B)) e = .ok z ∧
      covered B z = true := fun e he => h.expr (hrow e he)
  obtain ⟨ts,hs,_,ht⟩ := map_total es hr
  rw [Direct.Structured.compress,hs]
  refine ⟨_,rfl,?_⟩
  rw [← Array.foldl_toList]
  exact covered_fold ht h.theta rfl

theorem Reader.denominators {x : Chunk} (h : Reader v B) (hr : Rows v x) :
    ∃ ds, denominators (values v B) B.input.theta B.input.beta x = .ok ds ∧
      ds.toList.all (covered B) = true := by
  unfold Direct.Structured.denominators
  suffices ∀ es ∈ x.toList, ∃ z, (do return Vm.Term.add (← Direct.Structured.compress (values v B) B.input.theta es) B.input.beta) = Except.ok z ∧
      covered B z = true by
    obtain ⟨ds,hd,_,ha⟩ := map_total _ this
    exact ⟨ds,hd,List.all_eq_true.mpr ha⟩
  intro es he
  obtain ⟨z,hz,hg⟩ := h.compress (hr _ he)
  rw [hz]
  exact ⟨_,rfl,by simp [covered,hg,h.beta]⟩

theorem Reader.helper {p : Chunk × Vm.Term} (h : Reader v B) (hr : Rows v p.1)
    (acc : Helpers Vm.Term) :
    Clean B (helper (values v B) B.input.theta B.input.beta p acc) := by
  obtain ⟨ds,hd,ha⟩ := h.denominators hr
  rw [Direct.Structured.helper,hd]
  exact ⟨_,rfl,ha⟩

theorem Reader.helpers {ps : List (Chunk × Vm.Term)} (h : Reader v B)
    (hr : ∀ p ∈ ps, Rows v p.1) (acc : Helpers Vm.Term) :
    Clean B (Direct.Structured.helpers (values v B) B.input.theta B.input.beta ps acc) := by
  induction ps generalizing acc with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons p ps ih =>
    rw [Direct.Structured.helpers]
    exact (h.helper (hr p List.mem_cons_self) _).chain
      (fun a => ih (fun q hq => hr q (List.mem_cons_of_mem _ hq)) a)

theorem selector_one (v : Key) (B : Bindings) {e : Expression (Fr r)}
    (h : Good B (Expression.evaluate (symbolicCallbacks (values v B)) e)) :
    ∃ ts, mapExceptArray (Expression.evaluate (symbolicCallbacks (values v B))) #[e] = .ok ts ∧
      ∃ x, Logup.swapRemove0 ts = .ok x := by
  obtain ⟨x,hx,_⟩ := h
  refine ⟨#[x],?_,x,rfl⟩
  unfold mapExceptArray
  change mapExceptArray.go _ [e] #[] = _
  rw [mapExceptArray.go,hx]
  rfl

theorem Reader.lookupTerms {arg : LogupChunkedArgument (Fr r)} (h : Reader v B)
    (hg : LookupGroup v arg) (ev : Logup.Evals Vm.Term) :
    Clean B (lookupTerms (values v B) B.input ev arg) := by
  obtain ⟨table,ht,_⟩ := h.compress hg.table
  obtain ⟨ts,hs,sel,he⟩ := selector_one v B (h.expr hg.selector)
  rw [Direct.Structured.lookupTerms,ht,hs]
  simp only [bind,Except.bind,he]
  refine Clean.chain (h.helpers ?_ _) (fun _ => ⟨_,rfl,rfl⟩)
  intro p hp
  exact hg.chunks _ (List.of_mem_zip hp).1

theorem Reader.lookupList {ps : List (LookupPair Vm.Term)} (h : Reader v B)
    (hg : ∀ p ∈ ps, LookupGroup v p.2) (acc : Array Vm.Term) :
    Clean B (lookupList (values v B) B.input ps acc) := by
  induction ps generalizing acc with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons p ps ih =>
    rcases p with ⟨ev,arg⟩
    rw [Direct.Structured.lookupList]
    exact (h.lookupTerms (hg _ List.mem_cons_self) ev).chain
      (fun _ => ih (fun q hq => hg q (List.mem_cons_of_mem _ hq)) _)

#assert_axioms Reader.lookupList [propext, Classical.choice, Quot.sound] native []

end Guards

end Midfall.CheckedGenerator.Coverage.Flow
