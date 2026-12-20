import Midfall.Compiler.Coverage.Flow.PcsSimPrimitives

/-! The inlined loop guards, counters and guarded precompile calls have the expected closed shapes. -/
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


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

variable {call : Opening.Call} {point : Opening.Point}

theorem invoke_map (ha : Supply Typing.common cs)
    (hg : slot cs 63 e = ylit call.gasN) (ho : slot cs 63 f = ylit call.output) :
    mapRaw (D+2) cs [PcsCode.invoke e call.address call.input call.len f] =
      [PcsCode.invoke (ylit call.gasN) call.address call.input call.len (ylit call.output)] := by
  have hs : cs.lookup "success" = none := ha.none (by decide +kernel)
  change [yif (slot cs 64 (yvar "success"))
    [PcsCode.call (slot cs 63 e) call.address call.input call.len (slot cs 63 f),
     yset "success" (yop .and [slot cs 63 (yvar "success"),
       yop .eq [yop .returndatasize [],ylit g1Bytes]])]] = _
  rw [hg,ho,at_name (D := 64) (by decide) hs,at_name (D := 63) (by decide) hs]
  rfl

theorem Raw.invoke (hk : 35 ≤ k) (ha : Supply Typing.common cs)
    (hg : slot cs 63 e = ylit call.gasN) (ho : slot cs 63 f = ylit call.output)
    (hc : CallSafe call) (hs : get "success" s.vars = none) (hl : Loose s.vars)
    (hp : Opening.callPoints s.heap call = some point) :
    Raw cs ctx (d+2) k s [PcsCode.invoke e call.address call.input call.len f]
      (s.copy call.output point) := by
  intro D hd
  match D with
  | 0 | 1 => omega
  | D+2 =>
    rw [invoke_map ha hg ho]
    exact Steps.invoke hk hc hs hl hp

theorem walk_map (ha : Supply Typing.common cs) (i n : Nat) (b : Body) :
    mapRaw (D+2) cs [yfor [ylet "i" (ylit i)] (condition n) tick b] =
      [yfor [ylet "i" (ylit i)] (condition n) tick (mapRaw (D+1) cs b)] := by
  have hi : cs.lookup "i" = none := ha.none (by decide +kernel)
  change [yfor [ylet "i" (ylit i)] (yop .lt [slot cs 63 (yvar "i"),ylit n])
    [yset "i" (yop .add [slot cs 63 (yvar "i"),ylit 1])] (mapRaw (D+1) cs b)] = _
  rw [at_name (by decide) hi]
  rfl

def RawWalk (cs : Source.Table) (ctx : Context) (d : Nat) (inv : Nat → State) (b : Body)
    (i n : Nat) :=
  ∀ j, i ≤ j → j < n → ∃ t, Raw cs ctx d 320 (counter (inv j) j) b t ∧
    (counter (inv j) j).pop t = counter (inv (j+1)) j

theorem Raw.walk {inv : Nat → State} (ha : Supply Typing.common cs)
    (hn : n ≤ 2000) (hi : i ≤ n) (hl : (inv i).vars.length = (inv n).vars.length)
    (hb : RawWalk cs ctx (d+1) inv b i n) :
    Raw cs ctx (d+2) 2600 (inv i) [yfor [ylet "i" (ylit i)] (condition n) tick b] (inv n) := by
  intro D hd
  match D with
  | 0 | 1 => omega
  | D+2 =>
    rw [walk_map ha]
    apply Steps.walk hn hi hl
    intro j hj hj'
    obtain ⟨t,ht,ht'⟩ := hb j hj hj'
    exact ⟨t,ht _ (by omega),ht'⟩

#assert_axioms Raw.invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Raw.walk [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
