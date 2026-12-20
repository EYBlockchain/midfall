import Midfall.Compiler.Weights.BatchBackward

/-! Execution of all statements in the generated batch helper on the
actual Lagrange window. The only spacing between scratch and the input
is the exact number of prefixes and six MODEXP words. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun restore)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst (yop yvar ylit yexpr ylet yset ysetN yif yfor ycall)
open Direct (word num heap number_eval)
open Opening (store Frame)
open Source (Body)

namespace Batch

variable {c : ExternalCalls} {gas : ExternalGas} {f : FunEnv (Dialect c gas)}
    {s : EvmState} {a b p q e : Nat} {x y z gp last total : FrR}

variable {P : PairingProduct} {env : FunEnv (Dialect (callsOf P) gas)}
    {V : VEnv (Dialect (callsOf P) gas)} {first : FrR} {xs : List FrR}

def stop (a : Nat) (xs : List FrR) := a+32+32*xs.length+32
def totalProduct (first : FrR) (xs : List FrR) (last : FrR) := product first xs * last

set_option maxHeartbeats 700000 in
theorem execute (env : FunEnv (Dialect (callsOf P) gas)) (single : Body) (gasN : Nat)
    (hb : 32 ≤ b) (ha : b + 32*xs.length + 192 ≤ a) (hf : stop a xs < 2^256)
    (hs : stored s a (first :: (xs ++ [last])))
    (hz : first ≠ 0) (hx : ∀ z ∈ xs, z ≠ 0) (hl : last ≠ 0) :
    ∃ second u,
      Run env (entry a (stop a xs) b 0) s (body single (ylit gasN))
        (results a (stop a xs) b last (totalProduct first xs last) first second) u ∧
      Writes s u b (stop a xs) ∧ stored u a ((first::(xs++[last])).map (·⁻¹)) := by
  let e := stop a xs
  let p := a+32+32*xs.length
  let q := b+32*xs.length
  have hp : p+32=e := rfl
  have hq : q+192 ≤ a := ha
  have he : e < 2^256 := hf
  have h0 := (stored_cons.mp hs).1
  have h1 := (stored_snoc.mp (stored_cons.mp hs).2).1
  have hlast := (stored_snoc.mp (stored_cons.mp hs).2).2
  have hstart : Run env (entry a e b 0) s (beginBody single)
      (going a e b (a+32) b first) (touchMemory s a 32) :=
    front single (by unfold e stop; omega) he h0
  obtain ⟨v,hfor,hw,hpre⟩ := forward_exec env hp he (by omega) (by omega : q ≤ a)
    (h1.touch a) first b
  have hfw : Writes s v b q := (Writes.touch _ _ _ _).trans hw
  have hp' : a ≤ p := by unfold p; omega
  have hq' : b ≤ q := by unfold q; omega
  have hxl : heap v p = frWord last := (hfw.word (.inr (by omega))).trans hlast
  have hn := mul_ne_zero (product_nonzero hz hx) hl
  let u := Opening.inverseEnd (touchMemory v p 32) q (totalProduct first xs last)
  have hinv : Run env (going a e b p q (product first xs)) v
      (bridgeBody ++ stores ++ invertBody (ylit gasN))
      (cursor a e b last (totalProduct first xs last) first xs last) u :=
    bridge_inverse gasN (by omega) (by omega) (by omega) hxl hn
  have hi : Writes v u q (q+192) := bridge_writes ..
  have hv := hfw.merge hi hq' (by omega)
  have hpref : stored u b (prefixes first xs) :=
    hi.preserve (.inl (by rw [prefix_length])) hpre
  obtain ⟨hfirst,htail⟩ := stored_cons.mp (hv.preserve (.inr hq) hs)
  obtain ⟨second,t,hback,hw',hvalues⟩ := backward_exec env hb (by omega) hf hfirst htail hpref
    hz hx hl e last (totalProduct first xs last)
  refine ⟨second,t,?_,?_,hvalues⟩
  · have hfull := Sequence.append (Sequence.append (Sequence.append hstart (Sequence.cons hfor))
      hinv) hback
    simpa only [body, List.append_assoc] using hfull
  · exact (hv.widen le_rfl (by unfold stop; omega)).trans (hw'.widen (by omega) le_rfl)

/-- Each nonempty list includes all Lagrange denominators. The final
    word is x^n−1, outside this list. -/
theorem call (hbatch : HasBatch env) {args : List Expr}
    (hargs : EvalArgs (Dialect (callsOf P) gas) env V s args
      (.vals [1,word a,word e,word b,word r] s))
    (hxs : xs ≠ []) (he : e = a+32*xs.length+32) (hb : 32 ≤ b)
    (ha : b+32*(xs.length-1)+192 ≤ a) (hf : e < 2^256)
    (hs : stored s a (xs++[last]))
    (hx : ∀ z ∈ xs, z ≠ 0) (hl : last ≠ 0) :
    ∃ u, EvalExpr (Dialect (callsOf P) gas) env V s (ycall "batch_invert" args) (.vals [1,0] u) ∧
      Writes s u b e ∧ stored u a ((xs++[last]).map (·⁻¹)) := by
  cases xs with
  | nil => contradiction
  | cons first xs =>
    obtain ⟨parent,single,gasN,hlook⟩ := hbatch
    have he' : e = stop a xs := by simp only [List.length_cons] at he; unfold stop; omega
    clear he
    subst e
    have ha' : b+32*xs.length+192 ≤ a := by simpa using ha
    obtain ⟨second,u,hrun,hw,hout⟩ := execute
      (hoist (Dialect (callsOf P) gas) (body single (ylit gasN)) :: parent)
      single gasN hb ha' hf hs (hx _ List.mem_cons_self)
      (fun z hz => hx z (List.mem_cons_of_mem _ hz)) hl
    refine ⟨u,?_,hw,hout⟩
    exact Step.callOk hargs hlook rfl (Step.block hrun) (.inl rfl)

#assert_axioms execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms call [propext, Classical.choice, Quot.sound] native []

end Batch

end Midfall.CheckedGenerator.Weights

