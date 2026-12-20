import Midfall.Compiler.Scope.Proof

/-!
Uniqueness across local, function, hidden and contract names. Helpers
have fresh local frames. Names hidden by the function boundary cannot
be captured or redeclared there. A declaration extends precisely the
subsequent sequence. Loop declarations extend the test, post and body.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

namespace Ctx

structure Good (γ : Ctx) : Prop where
  table : Constants γ.constants
  names : γ.used.Nodup
  safe : ∀ x ∈ γ.used, SafeName x ∨ x = "vk" ∨ x = "quotientEvaluator"

variable {γ : Ctx} {k fuel : Nat} {e t : E} {s u : S} {a b : Body}

variable {cs : Table} {vars xs : Names}

theorem Good.root (h : Constants cs) (hv : vars = [] ∨ vars = ["vk"] ∨ vars = ["quotientEvaluator","vk"]) :
    (Ctx.root cs vars).Good := by
  have hn : ∀ x ∈ cs.map Prod.fst, SafeName x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (h.2 _ hp).1
  have base : ("vk" :: cs.map Prod.fst).Nodup :=
    List.nodup_cons.mpr ⟨fun ho => (hn "vk" ho).2.2.1 (by decide),h.1⟩
  refine ⟨h,?_,?_⟩
  · rcases hv with rfl | rfl | rfl
    · exact h.1
    · exact base
    · refine List.nodup_cons.mpr ⟨?_,base⟩
      intro ho
      obtain ⟨p,hp,he⟩ := List.mem_map.mp
        ((List.mem_cons.mp ho).resolve_left (by decide))
      have hu := (h.2 _ hp).2.1
      rw [he] at hu
      contradiction
  · intro x hx
    simp only [used,Ctx.root,List.map_nil,List.append_nil,List.mem_append] at hx
    rcases hx with hm|hm
    · rcases hv with rfl|rfl|rfl
      · contradiction
      · exact Or.inr (Or.inl (List.mem_singleton.mp hm))
      · rcases List.mem_cons.mp hm with rfl|hm
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (List.mem_singleton.mp hm))
    · exact Or.inl (hn _ hm)

theorem Good.extend {δ : Ctx} (h : γ.Good) (hf : γ.Fresh xs)
    (hc : δ.constants = γ.constants) (hp : δ.used.Perm (xs ++ γ.used)) : δ.Good := by
  refine ⟨hc.symm ▸ h.table,hp.nodup_iff.mpr ?_,?_⟩
  · exact List.nodup_append.mpr ⟨hf.1,h.names,fun x hx y hy he =>
      (hf.2 x hx).2 (he.symm ▸ hy)⟩
  · intro x hx
    rcases List.mem_append.mp (hp.mem_iff.mp hx) with hm|hm
    · exact Or.inl (hf.2 x hm).1
    · exact h.safe x hm

theorem Good.enter (h : γ.Good) (hf : γ.Fresh ((prototypes a).map Prod.fst)) :
    (γ.enter a).Good := by
  refine h.extend hf ?_ ?_
  · rfl
  have hp := List.Perm.append_right (γ.functions.map Prod.fst ++ γ.constants.map Prod.fst)
    (List.perm_append_comm (l₁ := γ.vars ++ γ.hidden) (l₂ := (prototypes a).map Prod.fst))
  simpa only [used,Ctx.enter,List.map_append,List.append_assoc] using hp

theorem Good.fn {ps rs : Names} (h : γ.Good) (hf : γ.Fresh (ps ++ rs)) :
    (γ.fn ps rs).Good := by
  refine h.extend hf ?_ ?_
  · rfl
  simp [Ctx.fn,used,List.append_assoc]

theorem Good.add (h : γ.Good) (hf : γ.Fresh xs) :
    ({γ with vars := xs ++ γ.vars} : Ctx).Good := by
  refine h.extend hf ?_ ?_
  · rfl
  simp [used,List.append_assoc]

theorem Good.loop (h : γ.Good) (flag : Bool) (initializing : Bool := false) :
    (γ.loop flag initializing).Good :=
  ⟨h.table,h.names,h.safe⟩

theorem Good.of_loop {flag initializing : Bool} (h : (γ.loop flag initializing).Good) : γ.Good :=
  ⟨h.table,h.names,h.safe⟩

theorem Good.next (h : γ.Good) (hs : Line γ s u) : (γ.after s).Good := by
  cases hs <;> first | exact h | exact h.add (by assumption)

theorem Good.finish (h : γ.Good) (hs : Spine γ a b) : (γ.afterAll a).Good := by
  induction a generalizing γ b with
  | nil => exact h
  | cons s a ih =>
    cases hs with
    | cons hh ht => exact ih (h.next hh) ht

theorem loop_afterAll (γ : Ctx) (flag initializing : Bool) (a : Body) :
    (γ.loop flag initializing).afterAll a = (γ.afterAll a).loop flag initializing := by
  induction a generalizing γ with
  | nil => rfl
  | cons s a ih =>
    have he : (γ.loop flag initializing).after s = (γ.after s).loop flag initializing := by cases s <;> rfl
    change ((γ.loop flag initializing).after s).afterAll a = _
    rw [he]
    exact ih (γ.after s)

theorem Good.initialized (h : γ.Good) (hf : prototypes a = [])
    (hs : Region (γ.loop false true) a b) : (γ.afterAll a).Good := by
  cases hs with
  | block hn hb =>
    have step := ((h.loop false true).enter hn).finish hb
    have he : (γ.loop false true).enter a = γ.loop false true := by simp [Ctx.enter,hf]
    rw [he,loop_afterAll] at step
    exact Good.of_loop step

theorem Good.locals (h : γ.Good) : γ.vars.Nodup :=
  h.names.of_append_left.of_append_left.of_append_left

theorem Good.functions (h : γ.Good) : (γ.functions.map Prod.fst).Nodup :=
  h.names.of_append_left.of_append_right

theorem Good.local_not_constant (h : γ.Good) {x : String} (hx : x ∈ γ.vars) :
    x ∉ γ.constants.map Prod.fst :=
  fun hc => (List.nodup_append.mp h.names).2.2 x
    (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx)))) x hc rfl

theorem Good.local_not_function (h : γ.Good) {x : String} (hx : x ∈ γ.vars) :
    x ∉ γ.functions.map Prod.fst :=
  fun hf => (List.nodup_append.mp h.names.of_append_left).2.2 x
    (List.mem_append.mpr (Or.inl hx)) x hf rfl

theorem Good.not_captured (h : γ.Good) {x : String} (hx : x ∈ γ.hidden) :
    x ∉ γ.vars :=
  fun hv => (List.nodup_append.mp h.names.of_append_left.of_append_left).2.2 x hv x hx rfl

#assert_axioms Good.root [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.enter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.fn [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.not_captured [propext, Classical.choice, Quot.sound] native []

end Ctx

theorem Resolved.root {cs : Table} {vars : Names} {a b : Body}
    (h : Resolved cs vars a b) : (Ctx.root cs vars).Good :=
  Ctx.Good.root h.table h.locals

end Midfall.CheckedGenerator.Scope

