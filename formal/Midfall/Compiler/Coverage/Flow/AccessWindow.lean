import Midfall.Compiler.Coverage.SyntaxExternal
import Midfall.Compiler.Coverage.Assembly

/-! All pairing, accumulator, digest and verifier-return addresses lie in permitted memory. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open YulSemantics (hoist)
open Permissions Syntax.Access
open Direct (num word)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

namespace ClosingAccess

variable {key : Option (List UInt8)} {fs parent : Funs} {xs ys : Vars} {h k : Heap}
    {x : String} {a c e : E} {b whole : Body} {v u : Value} {p q i j n m d : Nat}
    {post : Vars → Heap → Prop} {l : Final.Layout} {z : Batch.Layout}
    {plan : Vm.Plan}

def Window (p n : Nat) : Prop := boundary ≤ p ∧ p+n ≤ 2^256

theorem Window.range (w : Window p n) (hn : 0 < n) :
    Range boundary (word p).toNat (word n).toNat := by
  obtain ⟨hl,hu⟩ := w
  unfold boundary at hl
  exact word_range (.inr (.inr ⟨hl,hu⟩)) (by omega) (by omega)

theorem Window.load (w : Window p 32) : Load boundary (word p).toNat :=
  .inr (word_address w.1 w.2)

theorem Window.inside (w : Window p n) (h : i+m ≤ n) : Window (p+i) m :=
  ⟨w.1.trans (Nat.le_add_right p i),by have := w.2; omega⟩

theorem Window.prefix (w : Window p n) (h : m ≤ n) : Window p m :=
  ⟨w.1,by have := w.2; omega⟩

structure Pair (l : Final.Layout) : Prop where
  scratch : Window l.scratch 768
  lhs : Window l.lhs 128
  rhs : Window l.rhs 128
  g2 : Window l.base 256
  neg : Window l.neg 256
  result : Window l.result 32

structure BatchSpace (z : Batch.Layout) : Prop where
  pair : Pair z.result
  pack : Window z.ptr 576
  digest : Window z.digest 32
  lhs : Window z.left 128
  rhs : Window z.right 128

open Midfall.Generator
open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset)

theorem allocated {site : Flow.Site} {cfg : VerifierMemoryLayoutConfig}
    (ho : Origin site plan cfg) (hu : site.edge < 2^210) :
    BatchSpace (Batch.layout plan) := by
  have ha := ho.addresses
  have hv := site.v_le
  have he := site.edge_low
  have hl := Ending.low site
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals
    simp only [Window,boundary,Batch.layout,Final.layout,(Ending.fixed ho).1,
      (Ending.fixed ho).2.1,(Ending.fixed ho).2.2,ha.pairingRhs,ha.pairingLhs,
      ha.accRhs,ha.accLhs,ha.vk,pn_offset,show VkHeaderSlot.vkDigest.word = 0 by rfl,
      show VkHeaderSlot.g2Base.word = 15 by rfl,show VkHeaderSlot.negSG2Base.word = 23 by rfl]
    omega

#assert_axioms Window.range [propext, Classical.choice, Quot.sound] native []
#assert_axioms Window.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Window.inside [propext, Classical.choice, Quot.sound] native []
#assert_axioms Window.prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms allocated [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
