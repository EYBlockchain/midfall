import Midfall.Compiler.VmExecution.Deliver

/-!
Connect the packet interpreter and the aggregate Yul proof to the same
physical query words. The reference interpreter sees a separate domain
for each memory token. The generated verifier uses absolute byte pointers.
A checked translation relates every gate leaf under these two encodings.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.CheckedGenerator.Direct.Structured (Inputs Bindings Output)
open Midfall.CheckedGenerator.Fold (Bucket Row bucket weighted linearizationFold)
open Midfall.Generator.PlanNew (pn)

def tokenBases (l : Plan) : List (Nat × Nat) :=
  let m := l.memory
  [(qMemL0, pn m.l0Mptr), (qMemLLast, pn m.lLastMptr), (qMemLBlind, pn m.lBlindMptr),
   (qMemBeta, pn m.betaMptr), (qMemGamma, pn m.gammaMptr), (qMemX, pn m.xMptr),
   (qMemTheta, pn m.thetaMptr), (qMemTrashChallenge, pn m.trashChallengeMptr),
   (qMemInstanceEval, pn m.instanceEvalMptr)]

def physical (l : Plan) : Nat × Nat → Option Nat
  | (0,p) => some p
  | (d+1,p) => ((tokenBases l).lookup d).map (· + p)

def logical (l : Plan) (m : Memory) : Memory :=
  fun d p => m 0 ((physical l (d,p)).getD 0)

def Addressed (l : Plan) (B : Bindings) (gs : Rows) : Prop :=
  ∀ g ∈ gs, ∀ a ∈ slots g.2,
    let p := physical l (memKey (alloc (frame l) a))
    (resolveMem (frame l) a).isSome = true ∧ p.isSome = true ∧
    p.getD 0 ∈ B.addresses ∧ B.input.read a = .load (0, p.getD 0)

instance (l : Plan) (B : Bindings) (gs : Rows) : Decidable (Addressed l B gs) := by
  unfold Addressed
  infer_instance

variable {G : Type} {vk : VerifyingKey FrR G} {l : Plan} {B : Bindings}
  {gs : Rows} {q : PlannedQuotient} {c a : Nat} {m : Memory} {s : EvmState}

theorem Addressed.loaded (ha : Addressed l B gs) (live : Live l B m s)
    {g : Direct.Identity FrR} (hg : g ∈ gs) {u : Direct.Slot} (hu : u ∈ slots g.2) :
    let k := memKey (alloc (frame l) u)
    ∃ p, physical l k = some p ∧ loadWord s.memory p =
      frWord (readSlot (alloc (frame l)) (logical l m) u) ∧
      readSlot (alloc (frame l)) (logical l m) u = B.input.readAt m u := by
  have h := ha g hg u hu
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h.2.1
  refine ⟨p, hp, ?_, ?_⟩
  · have read := live.reads _ h.2.2.1
    rw [hp] at read
    unfold readSlot logical
    rw [hp]
    exact read
  · rw [Inputs.readAt, h.2.2.2]
    rfl

private theorem expr_congr (e : Direct.Expr FrR) {r₁ r₂ : Direct.Slot → FrR}
    (h : ∀ u ∈ slots e, r₁ u = r₂ u) : e.eval r₁ = e.eval r₂ := by
  induction e with
  | constant | simpleSelector => rfl
  | slot u => exact h u (by simp [slots])
  | negated e ih => rw [Direct.Expr.eval, Direct.Expr.eval, ih h]
  | sum x y hx hy | product x y hx hy =>
    simp only [slots, List.forall_mem_append] at h
    rw [Direct.Expr.eval, Direct.Expr.eval, hx h.1, hy h.2]

theorem Addressed.gate (ha : Addressed l B gs) (live : Live l B m s)
    {g : Direct.Identity FrR} (hg : g ∈ gs) :
    g.2.eval (readSlot (alloc (frame l)) (logical l m)) = g.2.eval (B.input.readAt m) := by
  apply expr_congr
  intro u hu
  obtain ⟨_,_,_,eq⟩ := ha.loaded live hg hu
  exact eq

/-- For every interpreted packet, use the actual byte slice in the final
    runtime image. Its result is the value of the row at its global index
    in the full native stream, including the structured rows. -/
theorem segment (hc : Vm.Certificate vk l q gs c a) (ha : Addressed l B gs)
    (live : Live l B m s) (O : Output) {pre post : List Packet} {p : Packet}
    (ord : packets q = pre ++ p :: post) {i : QuotientIdentity} (hi : p.item = .identity i) :
    ∃ b e, gs[i.meta_.globalIndex]? = some (b,e) ∧ targetOk q.plan i b = true ∧
      let mem := memOfρ (raw (logical l m)) (footprint (frame l) e)
      let bs := slice l.vk.runtimeBytes (1 + 32*a + prefixSize q pre) p.body.length
      let v := e.eval (B.input.readAt m)
      (specialize m (nativeRows B.input gs O))[i.meta_.globalIndex]? = some (b,v) ∧
        evalQuotientIdentity bs q.build.consts mem = .ok (v.val, mem) := by
  obtain ⟨b,e,he,ht,h⟩ := interpreted hc.image hc.stream ord hi
  refine ⟨b,e,he,ht,?_,?_⟩
  · have bound := (List.getElem?_eq_some_iff.mp he).choose
    simp only [specialize_rows, Array.toList_append, Direct.evalRows]
    rw [List.getElem?_append_left (by simpa using bound), List.getElem?_map, he]
    rfl
  · have eq := ha.gate live (List.mem_of_getElem? he)
    change e.eval _ = _ at eq
    rw [← eq]
    exact (h (logical l m)).1

#assert_axioms Addressed.loaded [propext, Classical.choice, Quot.sound] native []
#assert_axioms segment [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
