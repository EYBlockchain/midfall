import Midfall.Compiler.Coverage.Flow.PcsSimCall

/-! Concrete loop guards and a lockstep iteration rule, including guard concatenation. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

structure Iter (ctx : Context) (n : Nat) (s : State) (e : E) (post body : Body) (t : State) : Prop where
  replay : Replay ctx n s (.loop e post body) t
  access : ∀ ⦃amb xs h⦄, Holds amb s xs h →
    Access.Iter amb.key boundary amb.fs xs h e post body (Holds amb t) n

theorem Iter.cost (hr : Iter ctx n s e a b t) (hn : n ≤ m) : Iter ctx m s e a b t :=
  ⟨hr.replay.cost hn,fun _ _ _ hs => (hr.access hs).cost hn⟩

theorem lt_eq (hi : i < 2^256) (hj : j < 2^256) :
    b2w ((tag i).ult (tag j)) = tag (if i < j then 1 else 0) := by
  unfold b2w BitVec.ult
  simp only [tag_nat hi,tag_nat hj,decide_eq_true_eq]
  split <;> rfl

theorem Read.lt (hd : d < 32) (he : Read ctx (d+1) s e (.known i))
    (hf : Read ctx (d+1) s f (.known j)) (hi : i < 2^256) (hj : j < 2^256) :
    Read ctx d s (yop .lt [e,f]) (.known (if i < j then 1 else 0)) := by
  apply Read.binary hd he hf
  · change some (Vm.Execution.Value.lit (b2w ((tag i).ult (tag j)))) = _
    rw [lt_eq hi hj]; rfl
  · intro key h a b ha hb
    change a = .number (tag i) at ha
    change b = .number (tag j) at hb
    subst a b
    exact ⟨_,congrArg Permissions.Value.number (lt_eq hi hj),rfl⟩

theorem Read.test (he : Read ctx 0 s e (.known i)) (hn : 256 ≤ n) :
    Opening.test ctx s.machine n e = some (tag i) := by
  rw [Opening.test,he.replay n hn]
  rfl

theorem Iter.done (he : Read ctx 0 s e (.known 0)) :
    Iter ctx 257 s e a b s := by
  refine ⟨⟨[],(List.append_nil _).symm,?_⟩,fun _ _ _ hs => Access.Iter.done (he.exact hs) hs⟩
  intro w hw
  cases w with
  | zero => omega
  | succ w =>
    change Opening.iteration ctx (Opening.execute ctx w) s.machine w e a b = _
    rw [Opening.iteration,he.test (n := w) (by omega)]
    rfl

theorem Iter.step {z : State} (hn : 256 ≤ n) (he : Read ctx 0 s e (.known 1))
    (hb : Exec ctx n s (.block b) t) (ha : Exec ctx n t (.block a) u)
    (hr : Iter ctx n u e a b z) : Iter ctx (n+1) s e a b z := by
  constructor
  · obtain ⟨bs,hbs,hb'⟩ := hb.replay
    obtain ⟨as,has,ha'⟩ := ha.replay
    obtain ⟨gs,hgs,hr'⟩ := hr.replay
    refine ⟨bs ++ as ++ gs,by simp only [hgs,has,hbs,List.append_assoc],?_⟩
    intro w hw
    cases w with
    | zero => omega
    | succ w =>
      change Opening.iteration ctx (Opening.execute ctx w) s.machine w e a b = _
      simp only [Opening.iteration,he.test (n := w) (by omega),Option.bind_eq_bind,Option.bind_some,
        ite_eq_right (show tag 1 ≠ 0 by decide),hb' w (by omega),ha' w (by omega),
        hr' w (by omega),Opening.Result.thenDo,List.append_assoc]
      rfl
  · intro amb xs h hs
    exact Access.Iter.step ((he.exact hs).cost hn) (by decide) (hb.access hs)
      (fun _ _ ht => ha.access ht) (fun _ _ hu => hr.access hu)

#assert_axioms Iter.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Read.lt [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
