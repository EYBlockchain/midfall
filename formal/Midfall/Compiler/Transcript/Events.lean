import Midfall.Compiler.Transcript.Boot
import Midfall.Compiler.Transcript.Groups
import Midfall.Compiler.Weights.Pass
import Midfall.Compiler.Opening.Projection

/-! All native challenge squeezes in relation to the exact commitments
and scalar evaluations. The event list records x3 before truncation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
  {b : Bundle} {cd : Bytes} {ms : List (Msg FrR G₁)} {iw : Array Word256} {inst : Array FrR}

variable {E : VerifierEnv r G₁ G₂ Gₜ} {vk : VerifyingKey FrR G₁}
  {t u v : Transcript} {tr : VerifierTrace FrR G₁}


inductive Event (G : Type) where
  | point : G → Event G
  | scalar : FrR → Event G
  | squeeze : FrR → Event G

variable {G : Type} {codec : G1Codec G} {xs ys : List (Event G)}

inductive Flow (c : G1Codec G) : Transcript → List (Event G) → Transcript → Prop
  | nil (s : Transcript) : Flow c s [] s
  | point {p : G} {s a b : Transcript} {rest : List (Event G)}
      (read : (tmRead (hashableG1 c)).run s = .ok (p,a)) (next : Flow c a rest b) :
      Flow c s (.point p :: rest) b
  | scalar {x : FrR} {s a b : Transcript} {rest : List (Event G)}
      (read : (tmRead (hashableFr (p := r))).run s = .ok (x,a)) (next : Flow c a rest b) :
      Flow c s (.scalar x :: rest) b
  | squeeze {x : FrR} {s a b : Transcript} {rest : List (Event G)}
      (read : (tmSqueezeChallenge (p := r)).run s = .ok (x,a)) (next : Flow c a rest b) :
      Flow c s (.squeeze x :: rest) b

theorem Flow.append (a : Flow codec t xs u) (b : Flow codec u ys v) :
    Flow codec t (xs ++ ys) v := by
  induction a with
  | nil => exact b
  | point h _ ih => exact .point h (ih b)
  | scalar h _ ih => exact .scalar h (ih b)
  | squeeze h _ ih => exact .squeeze h (ih b)

theorem Pass.points {ps : List G} (a : Pass (hashableG1 codec) t ps u) :
    Flow codec t (ps.map Event.point) u := by
  induction a with
  | nil => exact .nil _
  | cons h _ ih => exact .point h ih

theorem Pass.scalars {zs : List FrR} (a : Pass (hashableFr (p := r)) t zs u) :
    Flow codec t (zs.map Event.scalar) u := by
  induction a with
  | nil => exact .nil _
  | cons h _ ih => exact .scalar h ih

def advice (tr : VerifierTrace FrR G) := (tr.adviceCommitments.getD 0 #[]).toList

def traceEvents (tr : VerifierTrace FrR G) : List (Event G) :=
  let ls := (tr.lookups.getD 0 #[]).toList
  (advice tr).map Event.point ++ (.squeeze tr.theta ::
    ((ls.map (·.multiplicities)).map Event.point ++
    (.squeeze tr.beta :: .squeeze tr.gamma ::
    (((tr.permutations.map (·.permutationProductCommitments)).getD 0 #[]).toList.map Event.point ++
    ((ls.flatMap helperGroup).map Event.point ++ (.squeeze tr.trashChallenge ::
    (((tr.trashcans.getD 0 #[]).toList.map (·.trashCommitment)).map Event.point ++
      [.squeeze tr.y])))))))

def algebraEvents (vk : VerifyingKey FrR G) (alg : Halo2.Verifier.AlgebraRead FrR G) :
    List (Event G) :=
  alg.quotientLimbComs.toList.map Event.point ++ (.squeeze alg.x ::
    (Weights.evaluations vk alg).map Event.scalar)

def tailEvents (k : PcsReads FrR G) : List (Event G) :=
  [.squeeze k.x1, .squeeze k.x2, .point k.fCom, .squeeze k.x3raw] ++
    (k.qEvalsOnX3.map Event.scalar ++ [.squeeze k.x4, .point k.pi])

def events (vk : VerifyingKey FrR G) (x : SnapXcript r G) :=
  traceEvents x.trace ++ (algebraEvents vk x.alg ++ tailEvents x.r)

theorem Pass.repeated {zs : List FrR} {n : Nat}
    (h : ((List.range n).mapM (fun _ => tmRead (hashableFr (p := r)))).run t = .ok (zs,u)) :
    Pass (hashableFr (p := r)) t zs u := by
  have he : zs.flatMap (fun x => [x]) = zs := by
    clear h
    induction zs <;> simp [*]
  rw [← he]
  exact Pass.mapM _ h (fun _ _ _ _ _ he => .single he)

theorem tail_events {n : Nat} {k : PcsReads FrR G} {fc : FieldConsts FrR}
    (h : (pcsReads codec fc Features.solidity n).run t = .ok (k,u)) :
    Flow codec t (tailEvents k) u ∧ k.x3 = truncate fc.numBits k.x3raw ∧
      k.qEvalsOnX3.length = n := by
  unfold pcsReads at h
  obtain ⟨_,_,h₁,h⟩ := run_bind_ok h
  obtain ⟨_,_,h₂,h⟩ := run_bind_ok h
  obtain ⟨_,_,h₃,h⟩ := run_bind_ok h
  obtain ⟨_,_,h₄,h⟩ := run_bind_ok h
  obtain ⟨qs,_,h₅,h⟩ := run_bind_ok h
  obtain ⟨_,_,h₆,h⟩ := run_bind_ok h
  obtain ⟨_,_,h₇,h⟩ := run_bind_ok h
  cases h
  have len := (NativeSchedule.mapM_runs h₅).length_eq
  rw [List.length_range] at len
  exact ⟨.squeeze h₁ (.squeeze h₂ (.point h₃ (.squeeze h₄
    ((Pass.repeated h₅).scalars.append (.squeeze h₆ (.point h₇ (.nil _))))))), rfl, len.symm⟩

#assert_axioms tail_events [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
