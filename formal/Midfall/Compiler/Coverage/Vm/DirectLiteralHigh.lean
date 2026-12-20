import Midfall.Compiler.Coverage.Vm.DirectRoom

/-! Every literal Direct tree reads from the key or the checked slot layout. Initialization and bucket writes remain in the arena. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Permission.DirectPass

open Midfall Midfall.Yul Midfall.Assumptions Midfall.Lowering
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num Tree Write Build Layout)
open Direct.Structured (Bindings Output asTree)
open Vm.Execution (vkBase)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {B : Bindings} {O : Output} {db : Build}
  {i j d p q n m : Nat} {xs ys zs : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {s : S} {e a c : E} {t : Tree} {w : Write} {ws : List Write}
  {x : String} {post : Vars → Heap → Prop} {term : Vm.Term}
open Optimized.Emit (Stats Generated letOne assign plus mul load put add modulusAt eachWord)
variable {compact : Bool} {st : Stats} {g : Generated} {es : List E} {family : Body}
  {decl : Decider.Routine.Template} {fn : String} {ps rs : List String}
  {row : Direct.Identity FrR} {rows : Direct.Gates} {label : Option Nat}
  {a₁ a₂ a₃ a₄ : E} {v₁ v₂ v₃ : Value} {off : Nat}
  {args : List E} {ws' : Values} {t₀ : Nat}
  {r z : Nat}

theorem literal_tree (hp : Placement db) (hc : boundary ≤ db.layout.constBase)
    (e : Direct.Expr FrR)
    (hs : ∀ s ∈ Vm.slots e, Tuned.Existing db (db.layout.ptr s)) :
    High (Direct.tree db.layout db.gs e) := by
  induction e with
  | constant x =>
    rw [Direct.tree]
    split
    · exact hc.trans (Nat.le_add_right _ _)
    · trivial
  | simpleSelector => trivial
  | slot s => exact hp.high _ (hs _ List.mem_cons_self)
  | negated _ ih => exact ih hs
  | sum a b ih kh | product a b ih kh =>
    simp only [Vm.slots,List.forall_mem_append] at hs
    exact ⟨ih hs.1,kh hs.2⟩

theorem literal_gates (hp : Placement db) (hc : boundary ≤ db.layout.constBase)
    (hn : rows.length + d ≤ db.layout.count)
    (hl : ∀ row ∈ rows, row.1 ∈ db.layout.buckets)
    (hs : ∀ row ∈ rows, row ∈ db.gs) :
    Raised (Direct.gateWrites db.layout db.gs d rows) := by
  induction rows with
  | nil => simp [Raised,Direct.gateWrites]
  | cons row rows ih =>
    rw [Direct.gateWrites,Raised,List.forall_mem_cons]
    rw [List.length_cons] at hn
    have hu := (hp.bucket _ (hl _ List.mem_cons_self)).1
    have hw := (hp.power (rows.length+d) (by omega)).1
    have he := literal_tree hp hc row.2 (fun s ht =>
      .inl ⟨row,hs _ List.mem_cons_self,s,ht,rfl⟩)
    exact ⟨⟨hu,hu,hw,he⟩,ih (by omega)
      (fun _ hm => hl _ (List.mem_cons_of_mem _ hm))
      (fun _ hm => hs _ (List.mem_cons_of_mem _ hm))⟩

theorem literal_chain (hp : Placement db) (hn : n ≤ db.layout.count) :
    Raised (Direct.chain db.layout db.yp n) := by
  induction n with
  | zero => simp [Raised,Direct.chain]
  | succ n ih =>
    rw [Direct.chain,Raised,List.forall_mem_append]
    refine ⟨ih (by omega),?_⟩
    simp only [List.mem_singleton,forall_eq]
    refine ⟨(hp.power n hn).1,?_⟩
    cases n with
    | zero => trivial
    | succ m => exact ⟨(hp.power m (by omega)).1,hp.y.1⟩

theorem literal_init (hp : Placement db) :
    Raised (Direct.initializeAt db.layout db.yp) := by
  rw [Direct.initializeAt,Raised,List.forall_mem_append,List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,literal_chain hp le_rfl⟩
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact ⟨(hp.bucket a ha).1,trivial⟩
  · simp only [List.mem_singleton,forall_eq]
    exact ⟨hp.prime.1,trivial⟩

theorem literal_prefix (hg : Tuned.Script.Geometry l db B O family)
    (hv : boundary ≤ vkBase l) :
    Raised (Direct.gatePrefix db.layout db.gs db.yp) := by
  have hp := placement hg hv
  obtain ⟨k,hk,_⟩ := hg.image.key
  have hc : boundary ≤ db.layout.constBase := by rw [hk]; omega
  have hn := hg.supported.1.2.2.2.2.1
  rw [Direct.gatePrefix,Raised,List.forall_mem_append]
  exact ⟨literal_init hp,literal_gates hp hc (by omega) hg.supported.1.2.2.2.2.2.2
    (fun _ hm => hm)⟩

#assert_axioms literal_tree [propext, Classical.choice, Quot.sound] native []
#assert_axioms literal_gates [propext, Classical.choice, Quot.sound] native []
#assert_axioms literal_chain [propext, Classical.choice, Quot.sound] native []
#assert_axioms literal_init [propext, Classical.choice, Quot.sound] native []
#assert_axioms literal_prefix [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
