import Midfall.Compiler.Middle.Stored

/-! All the loaded operands of the middle execution are consequences
of the transcript rows, the preserved VK and the actual calldata.
The third PCS challenge uses the verifier's native truncation. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Middle

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (word heap)
open Opening (g1Stored g1Advice tailOf)
open Solidity (Bundle Stamped Protected viewOf Mode)
open Midfall.LoweringV3 (payloadWord PayloadAgrees)

open Midfall.CheckedGenerator.Parser (Row Slot Event Dimensions Saved advice products lookups trash helperGroup)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open NativeSchedule (permCount evalCount)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {l : Vm.Plan}
  {x : SnapXcript r G} {s : EvmState} {cd : Bytes} {p q n : Nat}


open Midfall.CheckedGenerator.Parser (saved_append saved_cons)

theorem saved (h : Saved codec cd s.memory (rows vk l x))
    (hk : bytesAt s (pn l.memory.vkMptr) l.vk.len = l.vk.bytes)
    (hc : s.env.calldata = cd.data.toList)
    (h3 : x.r.x3 = truncate 255 x.r.x3raw)
    (ha : l.meta_.adviceIndices = List.range vk.cs.numAdviceColumns) :
    Weights.TranscriptMemory vk l x.trace x.alg s ∧ ParserLive codec l x s := by
  simp only [rows,traceRows,algebraRows,tailRows,saved_append,saved_cons] at h
  obtain ⟨ht,halg,htail⟩ := h
  obtain ⟨hadv,hθ,hm,hβ,hγ,hprod,hgroups,hτ,htrash,hy,_⟩ := ht
  obtain ⟨hlimbs,hx,hevals⟩ := halg
  obtain ⟨⟨h1,h2,hf,hcut,_⟩,hq,h4,hpi,_⟩ := htail
  obtain ⟨hhelper,hacc⟩ := saved_groups hgroups
  obtain ⟨hx3,hpos⟩ := hcut
  exact ⟨⟨hx,hβ,hγ,hθ,hτ,hy,saved_scalars hevals⟩,
    hk,saved_advice ha hadv,saved_points hm,saved_points hprod,hhelper,hacc,
    saved_points htrash,saved_points hlimbs,h1,h2,by rw [h3]; exact hx3,h4,hf,hpi,hpos,
    saved_qevals hq hc⟩

#assert_axioms saved [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

