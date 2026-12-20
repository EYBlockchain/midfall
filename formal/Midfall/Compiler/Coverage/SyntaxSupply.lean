import Midfall.Compiler.Coverage.SyntaxProof
import Midfall.Compiler.Coverage.SyntaxCommon

/-! Every template constant reference is supplied by the printed header. The exceptional local Q_EVAL_CPTR stays distinct from its storage pointer. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

open Midfall.Yul Decider
open Constants (fixed fixedNames directNames directTable Distinct titles)

theorem Supply.sub (hs : Supply xs cs) (ha : a ⊆ xs) : Supply a cs :=
  ⟨fun _ hx => hs.get _ (ha hx),hs.disjoint⟩

theorem Supply.of_scope (hc : Scope.Constants cs)
    (hq : "Q_EVAL_CPTR" ∉ cs.map Prod.fst) (ha : a ⊆ cs.map Prod.fst) :
    Supply a cs := by
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (ha hx)
    cases hh : cs.lookup p.1 with
    | none =>
      have := List.lookup_eq_none_iff.mp hh p hp
      simp at this
    | some n =>
      refine ⟨n,rfl,?_⟩
      obtain ⟨pre,rest,he,_⟩ := List.lookup_eq_some_iff.mp hh
      exact (hc.2 (p.1,n) (by rw [he]; exact List.mem_append_right _ List.mem_cons_self)).2.2.2
  · intro y hy hmem
    rw [atom,Bool.or_eq_true,beq_iff_eq] at hy
    rcases hy with hy|rfl
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hmem
      unfold Flow.lower at hy
      cases hh : p.1.toList.head? with
      | none => simp [hh] at hy
      | some c =>
        have hm : c ∈ p.1.toList := by
          obtain ⟨_,hh⟩ := List.head?_eq_some_iff.mp hh
          rw [hh]; exact List.mem_cons_self
        have hl := (hc.2 p hp).2.2.1 c hm
        simp [hh,hl] at hy
    · exact hq hmem

theorem no_cptr {extras : Table} (h : Constants.Shape extras) (p c : Bool) :
    "Q_EVAL_CPTR" ∉ fixed p c ++ extras.map Prod.fst := by
  intro he
  rcases List.mem_append.mp he with h' | h'
  · have hn : "Q_EVAL_CPTR" ∉ fixed true true := by decide +kernel
    exact hn ((Constants.included p c).subset h')
  · rcases h with rfl | ⟨l,rfl⟩
    · cases h'
    · rw [Constants.direct_names] at h'
      have hd : "Q_EVAL_CPTR" ∉ directNames := by decide +kernel
      have e := (List.mem_append.mp h').resolve_left hd
      rcases List.mem_append.mp e with hy | hy
      · obtain ⟨i,_,hi⟩ := List.mem_map.mp hy
        have hd : Distinct "YP_" ["Q_EVAL_CPTR"] := by decide +kernel
        exact hd.excludes List.mem_cons_self i hi
      · obtain ⟨i,_,hi⟩ := List.mem_map.mp hy
        have hd : Distinct "Q_BUCKET_" ["Q_EVAL_CPTR"] := by decide +kernel
        exact hd.excludes List.mem_cons_self i hi

theorem common_subset (p c : Bool) : common ⊆ fixed p c := by
  intro y hy
  simp only [common,fixed,Constants.base,List.mem_append] at hy ⊢
  tauto

variable {ctx : PartialCtx} {p : Shell.Pin} {hash : Word256} {extras : Table}

theorem supplies (hr : Constants.Readable ctx hash p extras) (hs : Constants.Shape extras) :
    Supply (fixed p.isSome ctx.expectedHasAccumulator ++ extras.map Prod.fst)
      (Constants.head ctx hash p extras).constants := by
  apply Supply.of_scope (hr.scope hs)
  · rw [titles]
    exact no_cptr hs _ _
  · rw [titles]

theorem public_names (hr : Constants.Readable ctx hash p extras) (hs : Constants.Shape extras) :
    Supply common (Constants.head ctx hash p extras).constants :=
  (supplies hr hs).sub fun _ hx => List.mem_append_left _ (common_subset _ _ hx)

theorem artifact (ar : Solidity.Artifact) : Constants.Shape ar.extra := by
  cases ar with
  | qvm _ => exact Or.inl rfl
  | direct o _ => exact Or.inr ⟨o.build.layout,rfl⟩

#assert_axioms Supply.of_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_cptr [propext, Classical.choice, Quot.sound] native []
#assert_axioms supplies [propext, Classical.choice, Quot.sound] native []
#assert_axioms public_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms artifact [propext] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
