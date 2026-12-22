import Proto.Code.ParamInst

/-!
# Proto.Code.Synth: synthetic programs for measuring the check

## Purpose
G3 of round 4: does kernel evaluation of the check scale to the size of the deployed contract?
This file only builds programs; the measurements are the files under `Bench/`, which are not part
of any build target (they are timed by hand with `lake env lean`).

## Main definitions
* `synL`: a layout of 10 regions `r0 … r9` of 64 words; `r{2k+1}` starts 32 words into `r{2k}`,
  so every write to the upper half of an even region kills slots of the next odd one.
* `cwR r i`: `common_word`'s body annotated to write `r[i]` (erases to `cwYul`).
* `synUnit u m join`: one unit: set the cursor to region `r(u mod 10)`, a loop of `m` iterations
  each reading a calldata word and storing it through `common_word`; with `join`, an `if` on a
  calldata word that writes a word of the next region (an unknown condition: the check joins),
  and with `rd` an `mload` of a word no run writes (so `has` scans every killed interval).
* `synProg k m join`: `k` units in sequence.
* `synExec k m join`: the number of statements a run executes (loops unrolled, helper bodies
  counted at each call).

## Main statements
None (measurement only).

## Assumptions
None.

## References
Round-4 brief, G3.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- The region of a synthetic name: `r0 … r9` of 64 words; odd ones overlap the even one before. -/
def synRegion (r : RegionName) : Region :=
  match ["r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9"].idxOf? r with
  | some k => ⟨0x1000 + 0x1000 * (k % 10 / 2) + 0x400 * (k % 10 % 2), 64⟩
  | none => ⟨0, 0⟩

/-- The synthetic layout. -/
def synL : Layout where
  region := synRegion
  bounded := by
    intro r
    simp only [synRegion]
    split
    · rename_i k _
      have : k % 10 < 10 := Nat.mod_lt _ (by omega)
      have : k % 10 % 2 < 2 := Nat.mod_lt _ (by omega)
      have : k % 10 / 2 < 5 := by omega
      show 0x1000 + 0x1000 * (k % 10 / 2) + 0x400 * (k % 10 % 2) + 32 * 64 < 2 ^ 32
      omega
    · decide

/-- Region `r{u mod 10}`. -/
def synR (u : Nat) : RegionName := s!"r{u % 10}"

/-- `common_word`'s body annotated to write `r[i]`. -/
def cwR (r : RegionName) (i : Nat) : List ACode :=
  [.store (av "buf_len") r i (av "word"), .assign "ret" (aadd (av "buf_len") (al 32))]

/-- One unit (see the module header). Starts and ends in scope `["buf_len", ...]`. -/
def synUnit (u m : Nat) (join rd : Bool) : ACode :=
  let r := synR u
  .block ([
    .assign "buf_len" (al (synL.addr r 0)),
    .letE "c" (al 0),
    .forN m [.letE "e" (al (32 * m))] (.op2 .lt (av "c") (av "e"))
      (fun _ => [.assign "c" (aadd (av "c") (al 32))])
      (fun j => [.letE "w" (.cd (av "c")),
        .call false ["buf_len"] "common_word" [av "buf_len", av "w"] (cwR r j)])] ++
    (if join then [.ifNZ (.cd (al 0)) [.store (al (synL.addr (synR (u + 1)) 0)) (synR (u + 1)) 0 (al 1)]]
     else []) ++
    (if rd then [.assign "buf_len" (.load (al (synL.addr (synR (u + 5)) 63)) (synR (u + 5)) 63)] else []))

/-- `k` units of `m` iterations. -/
def synProg (k m : Nat) (join rd : Bool) : List ACode :=
  (List.range k).map fun u => synUnit u m join rd

/-- Statements a run executes: per unit 3 (block, assign, let) + the loop (1 + init 1 + per
    iteration: body let, call, the 2 helper statements, post assign = 5) + 3 for the `if` and the
    `mload`. -/
def synExec (k m : Nat) (join rd : Bool) : Nat :=
  k * (3 + 2 + 5 * m + (if join then 2 else 0) + (if rd then 1 else 0))

/-- The start state: `buf_len` in scope, nothing known, every slot meaningful. -/
def synS0 : SState := ⟨["buf_len"], [], DSet.all⟩

/-- The check of a synthetic program. -/
def synChk (k m : Nat) (join rd : Bool) : Bool :=
  accepts (checkL (pC synL) none synS0 0 (synProg k m join rd))

end Proto.AC
