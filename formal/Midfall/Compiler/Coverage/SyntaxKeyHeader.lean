import Midfall.Compiler.Coverage.SyntaxKeyCopy

/-! Memory analysis of the six header slots and the failure guard. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Keys
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

open Midfall Midfall.Generator Midfall.Halo2 Midfall.Assumptions Midfall.Lowering
open Midfall.LoweringV2 (Render)
open Midfall.LoweringV2.Blocks.VkLoading
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV3.VkWindow Midfall.LoweringV3.VkClean
open Source (Table)
open Accumulator (KeyFacts keyBlock keyHeader)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {R : Render r G₁ G₂ Gₜ} {cs : Table} {bytes : List UInt8}

def flag (xs : Vars) (v : Permissions.Value) := ("success",v)::xs

def Keeps (xs : Vars) (h : Heap) (ys : Vars) (k : Heap) := (∃ v, ys = flag xs v) ∧ k = h

theorem flag_read {v : Permissions.Value} (hd : 1 ≤ d) :
    Free key boundary fs (flag xs v) h vkSucc d :=
  (Atom.var (x := "success") (v := v) (by rw [flag,get_cons,ite_eq_left rfl]) hd).free

theorem next_header {v : Permissions.Value} (f : KeyFacts R cs) (hp : boundary ≤ ptrAddr R.pv.memory.vkMptr)
    (hi : i ≤ 10)
    (hl : R.consts.lookup x = some (cAddr (Ptr.add R.pv.memory.vkMptr i)))
    (hd : 16 ≤ d)
    (hb : ∀ w, Runs key boundary fs (flag xs w) h b post (d+1)) :
    Runs key boundary fs (flag xs v) h (vkHdr x n R.consts vkSucc :: b) post (d+2) := by
  rw [vkHdr]
  refine Exec.thenSet ?_ hb
  have ha : cAddr (Ptr.add R.pv.memory.vkMptr i) = ptrAddr R.pv.memory.vkMptr + 32*i :=
    f.address i
  have hk := f.payload.constantsLength
  have hw : 32*i + 32 ≤ R.pv.vk.len := by
    change _ ≤ R.pv.vk.constants.length * 32 + _
    omega
  have hf := f.layout.2.2.2
  simp only [vkSite,hl,ha]
  refine Free.two (n := 12) rfl (flag_read (by decide)) ?_ (by decide) (by omega)
  exact Free.two (n := 6) rfl
    ((Atom.num _ (n := 2) (by decide)).load (by decide)
      (.inr (word_address (by omega) (by omega))) (by decide)).free
    (Atom.num _ (by decide)).free (by decide) (by decide)

theorem guard_flag {v : Permissions.Value} (env : External key fs) (hx : cs.lookup x = some n) :
    Exec key boundary fs (flag xs v) h
      (.cond (.builtin .iszero [vkSucc]) [.exprStmt (.call "fail" [vkSite x cs])])
      (Exact (flag xs v) h) 143 := by
  apply env.failIf (Free.one (n := 2) rfl (flag_read (by decide)) (by decide) (by decide))
    _ (by decide)
  rw [vkSite,hx]
  exact (Atom.num _ (by decide)).free

theorem headers {v : Permissions.Value} (f : KeyFacts R cs) (hp : boundary ≤ ptrAddr R.pv.memory.vkMptr)
    (env : External key fs)
    (hb : ∀ w, Runs key boundary fs (flag xs w) h b post 147) :
    Runs key boundary fs (flag xs v) h (keyHeader R |>.drop 2 |>.append b) post 154 := by
  have hh := f.layout.1
  refine next_header f hp (d := 152) (i := vkHeaderTemplateSlotsDefault.numInstances) (by decide)
    (f.params.lookup (expectedConsts_lookup_hdr_numInstances _ _ hh)) (by decide) (fun _ => ?_)
  refine next_header f hp (d := 151) (i := vkHeaderTemplateSlotsDefault.k) (by decide)
    (f.params.lookup (expectedConsts_lookup_hdr_k _ _ hh)) (by decide) (fun _ => ?_)
  refine next_header f hp (d := 150) (i := vkHeaderTemplateSlotsDefault.hasAccumulator) (by decide)
    (f.params.lookup (expectedConsts_lookup_hdr_hasAccumulator _ _ hh)) (by decide) (fun _ => ?_)
  refine next_header f hp (d := 149) (i := vkHeaderTemplateSlotsDefault.accOffset) (by decide)
    (f.params.lookup (expectedConsts_lookup_hdr_accOffset _ _ hh)) (by decide) (fun _ => ?_)
  refine next_header f hp (d := 148) (i := vkHeaderTemplateSlotsDefault.numAccLimbs) (by decide)
    (f.params.lookup (expectedConsts_lookup_hdr_numAccLimbs _ _ hh)) (by decide) (fun _ => ?_)
  refine next_header f hp (d := 147) (i := vkHeaderTemplateSlotsDefault.numAccLimbBits) (by decide)
    (f.params.lookup (expectedConsts_lookup_hdr_numAccLimbBits _ _ hh)) (by decide) (fun last => ?_)
  exact Exec.thenExact ((guard_flag env f.errVK).cost (by decide)) (hb last)

#assert_axioms flag_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms next_header [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_flag [propext, Classical.choice, Quot.sound] native []
#assert_axioms headers [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Keys
