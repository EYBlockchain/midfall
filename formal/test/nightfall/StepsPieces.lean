import Harness
import StepsParse

/-!
# StepsPieces: generated identities, as lists of steps

## Purpose
The pieces of the deployed contract that the generator derives from gate expressions and prints
without a loop: the identities computed inline (lines 1462–1564), the four native identities
(2169–2442, inside the interpreter's arm `0x1b`), the trash block (2495–2687), and the helper
`q_pow5` (1320–1335) that the trash block calls. The steps are read from the text when the test runs
(`StepsParse`), printed from the builders of `Midfall/Ir/Blocks/Quotient/Steps.lean`, compared, and
checked. `StepsCorpus.lean` does the same on the outputs for other circuits.

## Main definitions
* `DeployedSteps`, `readSteps`: the three places of the deployed contract, read.
* `nativeBody`, `natAccVerdict`: the native bodies as the interpreter takes them, and the verdict
  of its hypothesis on them (`Midfall.Proofs.Coverage.Qvm.NatAcc`).
* `stepsPieces`, `stepsChecks`: the comparisons and the check runs of this part.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Harness`. The runs start from `stepStart`: that the code before leaves the accumulator, the
buckets and the powers written is what the check of the whole block has to show.

## References
`test/nightfall/README.md`; `test/qvm/README.md` (the native bodies' hypothesis).
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.StepsTest

/-- The generated identities of the deployed contract. -/
structure DeployedSteps where
  /-- The inline identities. -/
  inl : Found (List QIdent)
  /-- The native identities. -/
  nat : List (Found QIdent)
  /-- The trash block. -/
  trash : Found (List QTrash)

/-- **The steps of the deployed contract**, read from its text. The places found must be the lines
    this part covers. -/
def readSteps (d : Deployed) : Except String DeployedSteps := do
  let cs := QvmTest.constants (QvmTest.tokens d.src)
  let some inl ← findInline cs nightfallMap d.srcLines | .error "no inline identity"
  let some nat ← findNative cs nightfallMap d.srcLines | .error "no native identity"
  let some trash ← findTrash cs nightfallMap d.srcLines | .error "no trash block"
  let lines := (inl.first, inl.last) :: nat.map (fun f => (f.first, f.last)) ++
    [(trash.first, trash.last)]
  let expected := [(1462, 1564), (2169, 2313), (2316, 2364), (2367, 2403), (2406, 2442),
    (2495, 2687)]
  if lines = expected then return { inl, nat, trash }
  else .error s!"the generated identities are at lines {lines}, expected {expected}"

/-- `TRASH_CHALLENGE_MPTR` (V l.97). -/
def trashTau : Nat := 0x6a00

/-- The bodies of the native identities, as the interpreter takes them (nothing for the permutation
    and the lookup, which are another part). -/
def nativeBody (s : DeployedSteps) : NK → List PCode
  | .ident k => ((s.nat[k]?).map fun f => identPC nightfallMap f.val).getD []
  | _ => []

/-- **The interpreter's hypothesis on the native bodies**, decided on the deployed program: from the
    state after the arm's reset the check accepts the body, and at its end the same registers have
    the same values and the same slots are meaningful (`natAcc_of_check`). -/
def natAccVerdict (d : Deployed) (s : DeployedSteps) : Except String Bool := do
  let prog ← decodeAll (d.pay.extract (progMptr - vkMptr) (progMptr - vkMptr + progLen)) progLen 0
  let start : SState := ⟨["success", "r", "vk", "shell_selector"], [],
    (DSet.all.kill nightfallMap.low vkMptr).kill vkMptr challengeMptr, true, []⟩
  let cfg := mkCfg d.pay
  return Proofs.Coverage.Qvm.natAccB (qLayout cfg prog) cfg prog start [] (nativeBody s)

/-- The comparisons of this part. -/
def stepsPieces (d : Deployed) : Except String (List Piece) := do
  let s ← readSteps d
  let m := nightfallMap
  let arm := printL 24 (toCstL (nativeIdentPC (mkCfg d.pay) progLen (fun _ => []) 0))
  let bodies := s.nat.map fun f => flatText 28 (identPC m f.val)
  return [⟨"helper q_pow5", 1320, 1335, printL 12 (postLast 12 bar qPow5PF.toCst), false⟩,
    ⟨s!"{s.inl.val.length} inline identities", s.inl.first, s.inl.last,
      flatText 16 (inlinePC m s.inl.val), false⟩] ++
    (s.nat.zipIdx.map fun (f, k) =>
      ⟨s!"native identity {k}, {f.val.steps.length} steps", f.first, f.last, bodies.getD k "",
        false⟩) ++
    [⟨"arm 0x1b with its bodies", 2156, 2444, spliceCases arm bodies, false⟩,
     ⟨s!"trash block, {(s.trash.val.map (·.steps.length)).sum} steps", s.trash.first, s.trash.last,
      flatText 16 [trashPC m .horner trashTau s.trash.val], false⟩]

/-- The check runs of this part. -/
def stepsChecks (d : Deployed) : Except String (List CheckRun) := do
  let s ← readSteps d
  let m := nightfallMap
  let L := nightfallLayout d
  let start0 := stepStart m L prologueNames
    [("q_program_mptr", progMptr), ("q_const_mptr", constMptr)]
  let nat0 := fun k => stepStart m L ("q_native_idx" :: "q_op" :: registerNames)
    [("q_native_idx", k), ("q_op", 0x1b), ("q_has_top", 0), ("q_top", 0), ("q_sp", stackMptr),
     ("q_end", progMptr + progLen), ("q_program_mptr", progMptr), ("q_const_mptr", constMptr)]
  let trash : CheckRun := { tag := "trash block", fns := [PFn.sig qPow5PF],
                            start := stepStart m L registerNames,
                            code := [trashPC m .horner trashTau s.trash.val] }
  let ok ← natAccVerdict d s
  unless ok do .error "the native bodies do not satisfy the interpreter's hypothesis (natAccB)"
  let some i0 := s.inl.val.head? | .error "no inline identity"
  return (s.inl.val.zipIdx.map fun (i, k) =>
      { tag := s!"inline identity {k}, with its fold", fns := [], start := start0
        code := identPC m i }) ++
    [{ tag := "the inline identities in order", fns := [], start := start0
       code := inlinePC m s.inl.val }] ++
    (s.nat.zipIdx.map fun (f, k) =>
      { tag := s!"native identity {k} (natAccB: {ok})", fns := [], start := nat0 k
        code := identPC m f.val }) ++
    [trash,
     { tag := "control: inline identity 0 without its first step", fns := [], start := start0
       code := identPC m { i0 with steps := i0.steps.drop 1 }, accept := false },
     { tag := "control: a gap past the last power", fns := [], start := start0
       code := identPC m { i0 with target := .sel 0 powBound }, accept := false },
     { tag := "control: a load below the data region", fns := [], start := start0
       code := identPC m { i0 with steps := .load "a_0" (challengeMptr - 32) :: i0.steps.drop 1 },
       accept := false },
     { tag := "control: inline identity 0 before the prologue", fns := []
       start := segStart prologueNames, code := identPC m i0, accept := false },
     { trash with tag := "control: trash block without q_pow5", fns := [], accept := false }]

end Midfall.Nightfall
