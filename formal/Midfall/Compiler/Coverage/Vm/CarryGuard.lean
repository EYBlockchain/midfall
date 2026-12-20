import Midfall.Compiler.Coverage.Vm.CarryValidation

/-! Both accumulator failure codes halt. The continuing branch retains active verifier locals and the saved key. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace Midfall.CheckedGenerator.Coverage.Permission.Carry

open Midfall Midfall.Yul
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num)
open Accumulator (shiftDecl sentinelDecl packingDecl coordDecl pointDecl validateDecl)
open Midfall.Lowering.GenAst (yvar yop ylit ycall ylet yset yexpr yif yblock)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {i d p q n m : Nat} {xs ys : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {src : U256} {cell : Cell} {s : S} {e : E}
  {x : String} {post : Vars → Heap → Prop}
  {ns : List String} {es : List E} {ws : Values} {zs : Vars}
  {P : Heap → Prop} {α : Type}
open Accumulator (first lhs rhs scratch sites leftBlock rightBlock validation msm)
open Vm.Execution (vkBase modulus)

def failure : Body :=
  [ yif (yvar "acc_precompile_failed") [yexpr (ycall "fail" [ylit 0x84e81692])]
  , yexpr (ycall "fail" [ylit 0xf27905ec]) ]

theorem abort (hf : Fails key fs) (code : Nat) :
    Runs key boundary fs xs h [yexpr (ycall "fail" [ylit code])] Stops 23 := by
  have hh : Eval key boundary fs xs h (.call "fail" [num code]) (fun _ _ => False) 18 := by
    refine Eval.call (Args.exact (n := 16) (by decide)
      (.cons (Atom.num _ (by decide)) .nil)) ?_
    rintro n hn _ _ ⟨rfl,rfl⟩
    exact .inl (hf n (by omega) _ _)
  exact ((Exec.effect (post := Stops) hh fun _ _ h' => h').one (by decide)).cost (by decide)

theorem failure_stops (hf : Fails key fs) (hx : "acc_precompile_failed" ∈ keys xs) :
    Exec key boundary fs xs h (.block failure) Stops 25 := by
  apply Exec.block (after := Stops) _ (fun _ _ hh => hh)
  exact Exec.thenExact (hf.push.cond 0x84e81692 (Free.var hx (by decide)) (by decide))
    (abort hf.push 0xf27905ec)

def locals (xs : Vars) := ("acc_precompile_failed",Value.number 0)::xs

def result (xs : Vars) :=
  setMany (locals xs) ["success","acc_precompile_failed"] [.unknown,.unknown]

theorem active (ha : Keys.Active xs) :
    Keys.Active (result xs) ∧ "acc_precompile_failed" ∈ keys (result xs) := by
  obtain ⟨v,hv⟩ := get_of_key ha.2
  have hg : Permissions.get (result xs) "r" = some (.number modulus) := by
    change Permissions.get (("acc_precompile_failed",Value.unknown) ::
      Permissions.set xs "success" .unknown) "r" = _
    rw [get_cons,ite_eq_right (by decide),Syntax.Access.Trace.set_info hv,
      ite_eq_right (by decide)]
    exact ha.1
  refine ⟨⟨hg,?_⟩,?_⟩
  · rw [result,keys_setMany]
    exact List.mem_cons_of_mem _ ha.2
  · rw [result,keys_setMany]
    exact List.mem_cons_self

theorem final_guard (hf : Fails key fs) (ha : Keys.Active xs) (hs : Saved cell h) :
    Runs key boundary fs (result xs) h [yif (yop .iszero [yvar "success"]) failure]
      (fun ys k => Keys.Active ys ∧ Saved cell k) 300 := by
  obtain ⟨hr,hx⟩ := active ha
  have he : Free key boundary fs (result xs) h (yop .iszero [yvar "success"]) 25 :=
    Free.one (n := 1) rfl (Free.var hr.2 (by decide)) (by decide) (by decide)
  apply Exec.thenExact ((Exec.rejectPure he (failure_stops hf hx)).cost (by decide))
  exact (Runs.nil ⟨hr,hs⟩).cost (by decide)

#assert_axioms abort [propext, Classical.choice, Quot.sound] native []
#assert_axioms failure_stops [propext, Classical.choice, Quot.sound] native []
#assert_axioms active [propext, Classical.choice, Quot.sound] native []
#assert_axioms final_guard [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
