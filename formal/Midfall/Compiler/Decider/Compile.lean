import Midfall.Compiler.Decider.Reusable

/-! Partial certified compiler with exact file validation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}

open Solidity (Bundle Mode Artifact Parameters KeyLayout Slots Suitable viewOf)
open Direct.Structured (bindings guardValid Output Bindings)
variable [DecidableEq G₂]
variable {m : Mode} {a : Artifact} {b : Bundle} {fuel : Nat}
open YulSemantics (FunEnv VEnv ExecStmts)
open Midfall.Yul.Bridge (Dialect)
open Direct (heap word)
open Vm.Execution (Live ySlot native_result nativeRows specialize)
open Direct.Structured (guardBody guard_pass guard_fail Setup)
variable {c : ExternalCalls} {gas : ExternalGas} {s t : EvmState}
  {f : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)} {M : Vm.Memory}
  {alg : Solidity.LinearRead G₁} {es : Direct.Terms r}
open Source (Body)
variable {target : Target} {z : Variant} {p : Evaluator.Pin}
  {ext : Midfall.Generator.QuotientExternal} {src : Bytes}
open Midfall.Lowering.Stage (Decoded SnapXcript)
variable {iw : Array Word256} {ms : List (Msg (Fr r) G₁)} {inst : Array (Fr r)}
  {t₁ t₂ t₃ : Transcript} {x : SnapXcript r G₁}
  {qs : Array (VerifierQuery (Fr r) G₁)} {e : Fault} {i : Nat}
open Solidity (At Exact top)
open Midfall.Yul.Bridge (WorldEq Obs)
variable {s₀ w before : EvmState} {product : PairingProduct} {whole body : Body}
open YulSemantics.SyntaxEq (stmtsBeq stmtsBeq_eq)
open Source (Verifier)
open Solidity (front mainBlock)
variable {v : Verifier} {addr : U256} {qe : Option U256}
variable {files : Files}

/-- A build records the exact bytes. A consumer can discard the intermediate
objects and revalidate just the request and the files with `check`. -/
structure Build where
  bundle : Bundle
  variant : Variant
  files : Files

abbrev Build.out (a : Build) := a.bundle.base.output
abbrev Build.render (gi : GenInput r G₁ G₂ Gₜ) (a : Build) := renderOf gi a.out
abbrev Build.encode (gi : GenInput r G₁ G₂ Gₜ) (a : Build) := Enc gi a.out

def validate (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant)
    (files : Files) : Bool :=
  evaluate fuel gi b z && stageCheck fuel gi b && readCheck fuel (renderOf gi b.base.output) &&
    inspect fuel gi b z files

def compile (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (target : Target)
    (b : Bundle) : Option Build := do
  let z ← select b target
  let files := z.files gi b
  if validate fuel gi b z files then some ⟨b,z,files⟩ else none

def attempt (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (target : Target) (rel : Bool) :
    Option Build := do
  if admitInput gi target then
    let b ← plan gi target.mode rel
    compile fuel gi target b
  else none

/-- The two deployments must choose the same evaluator, regardless of
the value subsequently pinned or a caller's local computation budget.
The choice is made with the original planner at a fixed, public test pin.
No deployment accepts that pin in place of its actual pin. -/
def probeFlags (f : RenderFlags) : RenderFlags :=
  {f with externalQuotient := true,expectedQuotient := some (1,1)}

def probeInput (gi : GenInput r G₁ G₂ Gₜ) : GenInput r G₁ G₂ Gₜ :=
  {gi with flags := probeFlags gi.flags}

def probeFuel (n : Nat) := n + 36000

/-- A legacy program can be retained only when the current memory plan
still fits the original scratch areas. The check is independent of the
final pin, and is repeated on both public generation paths. -/
def reusable (job : Build) : Bool := decide (Reusable job.out.out.plan)

def probe (gi : GenInput r G₁ G₂ Gₜ) : Option Build :=
  (attempt (probeFuel gi.cfg.numInstances) (probeInput gi) (.external (1,1)) false).filter reusable

def choose {α : Type} (target : Target) (tryPath : Bool → Option α)
    (test : Unit → Option α) : Option α :=
  match target with
  | .external _ => tryPath (test ()).isNone
  | .qvm | .direct | .optimized _ => (tryPath false).orElse fun _ => tryPath true

theorem chosen {α : Type} {target : Target} {f : Bool → Option α} {g : Unit → Option α}
    {y : α} (h : choose target f g = some y) : ∃ r, f r = some y := by
  cases target with
  | external p => exact ⟨(g ()).isNone,h⟩
  | qvm | direct | optimized =>
    change (f false).orElse (fun _ => f true) = some y at h
    cases e : f false with
    | some x => rw [e] at h; exact ⟨false,e.trans h⟩
    | none => rw [e] at h; exact ⟨true,h⟩

def generate (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (target : Target) : Option Build :=
  if admitInput gi target then
    choose target (attempt fuel gi target) (fun _ => probe gi)
  else none

theorem path {job : Build} (h : generate fuel gi target = some job) :
    ∃ rel, attempt fuel gi target rel = some job := by
  unfold generate at h
  split at h
  · exact chosen h
  · contradiction

theorem pinned_path {pin : Evaluator.Pin} {job : Build}
    (h : generate fuel gi (.external pin) = some job) :
    attempt fuel gi (.external pin) (probe gi).isNone = some job := by
  unfold generate at h
  split at h
  · exact h
  · contradiction

def emit (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (target : Target) : Option Files :=
  (generate fuel gi target).map Build.files

def check (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (target : Target) (files : Files) : Bool :=
  decide (emit fuel gi target = some files)

structure Built (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (target : Target)
    (a : Build) (v : Verifier) : Prop where
  engine : Engine fuel gi target a.bundle a.variant
  stages : Stages fuel gi a.bundle
  parser : readCheck fuel (a.render gi) = true
  emitted : a.files = a.variant.files gi a.bundle
  source : Inspected fuel gi a.bundle a.variant a.files v

variable {job : Build}

theorem built (h : generate fuel gi target = some job) : ∃ v, Built fuel gi target job v := by
  obtain ⟨rel,h⟩ := path h
  unfold attempt at h
  split at h
  · rename_i ha
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i ok
      cases h
      simp only [validate,Bool.and_eq_true] at ok
      obtain ⟨⟨⟨eval,stage⟩,reader⟩,src⟩ := ok
      have hs := selected hz
      have input := admit_ok ha
      obtain ⟨linked,verified⟩ := evaluated hs eval
      obtain ⟨v,hv⟩ := inspected src
      exact ⟨v,⟨planned hb,input,hs,linked,verified⟩,
        stages_ok input.toAccepted stage,reader,rfl,hv⟩
    · contradiction
  · contradiction

theorem check_iff : check fuel gi target files = true ↔
    ∃ job, generate fuel gi target = some job ∧ job.files = files := by
  rw [check,decide_eq_true_eq,emit,Option.map_eq_some_iff]

theorem verified_files (h : check fuel gi target files = true) :
    ∃ job v, generate fuel gi target = some job ∧ job.files = files ∧
      Built fuel gi target job v := by
  obtain ⟨job,hg,hf⟩ := check_iff.mp h
  obtain ⟨v,hv⟩ := built hg
  exact ⟨job,v,hg,hf,hv⟩

#assert_axioms chosen [propext, Classical.choice, Quot.sound] native []
#assert_axioms path [propext, Classical.choice, Quot.sound] native []
#assert_axioms pinned_path [propext, Classical.choice, Quot.sound] native []
#assert_axioms built [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms verified_files [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
