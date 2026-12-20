import Midfall.Compiler.Coverage.Flow.PcsSimCopy

/-! Permission analysis covers both arms of the success test around each EIP-2537 call. -/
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

open Permissions (done operate)
open Access (Same Atom Eval keys)
variable {call : Opening.Call} {key : Option (List UInt8)} {fs : Permissions.Funs}

def CallSafe (call : Opening.Call) :=
  Safe call.input call.len ∧ Safe call.output 128

theorem call_access (hc : CallSafe call) :
    Access.Exec key boundary fs xs h
      (PcsCode.call (ylit call.gasN) call.address call.input call.len (ylit call.output))
      (Same xs) 32 := by
  obtain ⟨hi,ho⟩ := hc
  have hl : call.len < 2^256 := by have := hi.2; omega
  have hd : Permissions.Range boundary (tag call.input).toNat (tag call.len).toNat := by
    rw [hi.nat,tag_nat hl]; exact hi.range
  have hs : Permissions.Range boundary (tag call.output).toNat (tag 128).toNat := by
    rw [ho.nat]; exact ho.range
  apply Access.Exec.assign (Eval.staticcall (.num _ (by decide)) (.num _ (by decide))
    (.num _ (by decide)) (.num _ (by decide)) (.num _ (by decide)) (.num 128 (by decide))
    (n := 8) (by decide) hd hs (d := 31) (by decide))
  rintro _ _ ⟨rfl,rfl⟩
  exact Access.keys_setMany ..

theorem check_access (hx : "success" ∈ keys xs) :
    Access.Exec key boundary fs xs h PcsCode.checkSize (Same xs) 31 := by
  obtain ⟨v,hv⟩ := Access.get_of_key hx
  have ha : Atom key boundary fs xs h (yop .returndatasize []) .unknown 4 :=
    Atom.builtin (n := 1) (by decide) .nil rfl (by decide)
  have hb : Atom key boundary fs xs h
      (yop .eq [yop .returndatasize [],ylit 128]) .unknown 8 :=
    ha.binary (.num _ (by decide)) (by decide) rfl (by decide)
  have hg : operate key boundary h .and [v,.unknown] = done [.unknown] h := by cases v <;> rfl
  apply Access.Exec.assign (Atom.binary (.var hv (by decide)) hb (by decide) hg (d := 30) (by decide))
  rintro _ _ ⟨rfl,rfl⟩
  exact Access.keys_setMany ..

theorem body_access (hc : CallSafe call) (hx : "success" ∈ keys xs) :
    Access.Exec key boundary fs xs h (.block call.body) (Same xs) 34 := by
  apply Access.Exec.block (after := Same xs)
  · apply Access.Exec.cons (call_access hc)
    intro ys k hy
    have hz : "success" ∈ keys ys := by rw [show keys ys = _ from hy]; exact hx
    exact ((check_access hz).one (by decide)).weaken (fun _ _ hw => Eq.trans hw hy) (Nat.le_refl _)
  · intro ys _ hy
    exact Access.keys_restore (zs := []) hy

theorem invoke_access (hc : CallSafe call) (hx : "success" ∈ keys xs) :
    Access.Exec key boundary fs xs h (.cond (yvar "success") call.body) (Same xs) 35 := by
  obtain ⟨v,hv⟩ := Access.get_of_key hx
  refine Access.Exec.cond (.var hv (by decide) : Atom _ _ _ _ _ _ _ 34) ?_
    (fun _ _ _ => body_access hc hx)
  exact fun _ _ hy => ⟨v,hy.1⟩

#assert_axioms invoke_access [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
