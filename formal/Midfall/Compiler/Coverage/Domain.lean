import Midfall.Compiler.Coverage.Key
import Midfall.Compiler.DeciderRequest.Profile
import Midfall.Compiler.Codegen.Input

/-! The source domain shared by QVM and both inline Direct lowerings. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}


/-- Frozen input vocabulary. An input clause is about the native key,
a public setup equation, a requested mode, or explicit source dimensions.
It cannot mention the output of any pass or a verifier verdict. -/
def version : String := "midfall-source-domain-1"

def options (o : Optimized.Options) : Prop :=
  1 ≤ o.minTerms ∧ o.minTerms ≤ o.maxTerms ∧ o.maxTerms ≤ 256 ∧
  1 ≤ o.maxWidth ∧ o.maxWidth ≤ 32

instance (o : Optimized.Options) : Decidable (options o) := by unfold options; infer_instance

def Legal : Decider.Target → Prop
  | .external (n,h) => 0 < n ∧ n < 2^64 ∧ h ≠ 0
  | .optimized o => options o
  | .qvm | .direct => True

instance (t : Decider.Target) : Decidable (Legal t) := by
  cases t <;> unfold Legal <;> dsimp only <;> infer_instance

/-- External placement is implemented only by QVM. The typed API has
no external Direct constructor, and this request adapter refuses it. -/
def select : Codegen.Target → Option Evaluator.Pin → Option Decider.Target
  | .qvm,none => some .qvm
  | .qvm,some pin => some (.external pin)
  | .direct,none => some .direct
  | .optimized o,none => some (.optimized o)
  | _,some _ => none

def inlineTarget : Codegen.Target → Decider.Target
  | .qvm => .qvm
  | .direct => .direct
  | .optimized o => .optimized o

theorem inline_ok : select c none = some (inlineTarget c) := by cases c <;> rfl

theorem refuse_external_direct (pin : Evaluator.Pin) (o : Optimized.Options) :
    select .direct (some pin) = none ∧ select (.optimized o) (some pin) = none := ⟨rfl,rfl⟩

/-- Public group equations. The powers use the input domain, and the
pairing equality is between actual group elements. -/
structure Setup (v : Key) (basis : List G₁z) (g : G2fold) : Prop where
  full : basis.length = v.domain.n
  sum : basis.foldl (· * ·) 1 = g1zGen
  equation : pairingC.e (Additive.ofMul (srsTauCommitment basis v.domain.getOmega))
      (Additive.ofMul (g2foldExp 1)) =
    pairingC.e (Additive.ofMul g1zGen) (Additive.ofMul g)

def Represents (q : Input) : Prop :=
  match q.setup with
  | none => True
  | some (basis,point) => ∃ s, point.bytes = g2foldToEip s ∧ Setup q.key basis s

def Suffix (q : Input) : Prop :=
  match q.accOffset with
  | none => True
  | some off => off + 12 = q.instances

instance (q : Input) : Decidable (Suffix q) := by unfold Suffix; split <;> infer_instance

structure Advertised (t : Decider.Target) (q : Input) : Prop where
  circuit : Circuit q.key q.instances
  setup : Represents q
  carried : Suffix q
  legal : Legal t

/-- The original inline compiler also supports a disclosed scalar and
an explicit full test basis. A production request carries only the point. -/
structure BaseAdvertised (c : Codegen.Target) (x : Pinned.Request) : Prop where
  circuit : Circuit x.key x.instances
  setup : Setup x.key x.basis x.sG2
  legal : Legal (inlineTarget c)

def recognize (t : Decider.Target) (q : Input) : Bool :=
  circuitOK q.key q.instances && decide (Suffix q) && decide (Legal t)

def baseRecognize (c : Codegen.Target) (x : Pinned.Request) : Bool :=
  circuitOK x.key x.instances && decide (Legal (inlineTarget c))

theorem recognize_iff : recognize t q = true ∧ Represents q ↔ Advertised t q := by
  simp only [recognize,Bool.and_eq_true,decide_eq_true_eq,circuit_iff]
  exact ⟨fun ⟨⟨⟨d,a⟩,l⟩,h⟩ => ⟨d,h,a,l⟩,fun h => ⟨⟨⟨h.circuit,h.carried⟩,h.legal⟩,h.setup⟩⟩

theorem base_iff : baseRecognize c x = true ∧ Setup x.key x.basis x.sG2 ↔ BaseAdvertised c x := by
  simp only [baseRecognize,Bool.and_eq_true,decide_eq_true_eq,circuit_iff]
  exact ⟨fun ⟨⟨d,l⟩,h⟩ => ⟨d,h,l⟩,fun h => ⟨⟨h.circuit,h.legal⟩,h.setup⟩⟩

theorem Advertised.change (h : Advertised t q) {u : Decider.Target} (hu : Legal u) :
    Advertised u q := ⟨h.circuit,h.setup,h.carried,hu⟩

theorem BaseAdvertised.change (h : BaseAdvertised c x) {d : Codegen.Target}
    (hd : Legal (inlineTarget d)) : BaseAdvertised d x := ⟨h.circuit,h.setup,hd⟩


#assert_axioms inline_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms refuse_external_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms recognize_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms base_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.change [propext, Classical.choice, Quot.sound] native []
#assert_axioms BaseAdvertised.change [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
