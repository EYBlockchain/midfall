import OpeningRuns
import OpeningWords

/-!
# StageOpeningCode: the statements W6, W7, WV, run on the meaning of the code

## Purpose
Runs `semL` on the code of the opening section, of the batching and of the verdict, for every
recorded circuit that the planner accepts, over the group of `ToyPairing`, and compares with the
typed functions. Each sub-block runs from a store that has the words of **its own input relation**
and a different large word in every other slot, so a hypothesis that is missing in the statement
shows as a wrong result.

    .lake/build/bin/midfall-stages opening-code corpus/pin-outputs [--short | --corners] [circuit …]

`--short`: three inputs for each circuit instead of eight. `--corners`: only `corners` and
`controls`.

## Main definitions
* `toyPc`: precompiles for the toy group. Modexp is the model of `Midfall/Spec/Externals.lean`.
* `circuit`: all statements for one circuit and one typed input. `cases`: the inputs tried.
* `controls`: false statements that the test must find.
* `corners`: the first sub-blocks on point sets that no recorded circuit has.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `ToyPairing`. The answers of the precompiles on real points are tested in
`StageOpeningTrace.lean`.

## References
docs/STAGES.md §6, groups W6 and W7.
-/

set_option autoImplicit false

namespace Midfall.Corpus.OpeningCode

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Reference
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars ACode RegionName Res semL look dataIx
  siSig evalTab lowIx)
open Midfall.Gen (Plan comRef evalRef g1Bytes VkSlot)
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Proofs (rotPoint)

variable (p : Plan) (vk : VerifyingKey (Fr r) Toy) (a : OpenArg Toy)

/-- `EvalsAt`. -/
def evalsF : Facts :=
  p.sets.flatMap fun S => S.coms.flatMap fun c => S.rots.flatMap fun rot =>
    dF (dataIx p.opening.challengeMptr (p.opening.evalAt (evalRef p.addresses p.protocol c rot)))
      (evalT p a.1 a.2.1 c rot)

/-- `ComsAt`. -/
def comsF : Facts :=
  let at' (ad : Nat) (Q : Toy) := ptF toyCodec (p.opening.slot ad).1 (p.opening.slot ad).2 Q
  (p.sets.flatMap fun S => S.coms.flatMap fun
    | none => []
    | some s => match comRef p.addresses p.protocol (some s) with
      | .point ad => at' ad (comT p vk a.1 a.2.1 a.2.2 (some s))
      | _ => []) ++
  ((List.range p.protocol.limbs).flatMap fun j =>
    at' (p.opening.limbMptr + 128 * j) (a.1.ptNamed p.protocol (.limb j))) ++
  (p.protocol.selectors.flatMap fun c => at' (p.fixedCom c) (vk.fixedCommitments.getD c 1)) ++
  ptF toyCodec .data (p.opening.ix .fCom) (a.1.ptNamed p.protocol .fCom)

/-- `RepMsmIn`, without the calldata. -/
def msmInF (fe : Fr r) : Facts :=
  dF (p.opening.ix .x4) a.1.x4 ++
    [((.data, p.opening.ix .qEvalCptr), BitVec.ofNat 256 p.layout.qEvalsCptr)] ++
    dF (p.opening.ix .fEval) fe ++ dF (p.opening.ix .quotient) a.2.2.1 ++
    dF (p.opening.ix .quotient + 1) a.2.2.2 ++ x1F p a ++ bucketsF p a ++ comsF p vk a

/-! ### Precompiles for the toy group -/

/-- A `G₂` point: its logarithm in 256 bytes. -/
def toyG2 : G2Enc Toy := ⟨fun Q => natToBytesBE (ZMod.val (Multiplicative.toAdd Q)) 256⟩

/-- Cut a list in pieces of `n`. -/
def chunks (n : Nat) (l : List UInt8) : List (List UInt8) :=
  (List.range (l.length / n)).map fun i => (l.drop (n * i)).take n

/-- The point that 128 bytes encode. -/
def rdPt (l : List UInt8) : Option Toy := toyCodec.ofEip? ⟨l.toArray⟩

/-- The number that bytes write. -/
def num (l : List UInt8) : Fr r := (bytesToNatBE ⟨l.toArray⟩ : ZMod r)

/-- **The precompiles**: `G1ADD`, `G1MSM`, the pairing on logarithms; modexp of the library. A frame
    that is not of points, or empty, is refused. -/
def toyPc : Precompiles := fun ad inp =>
  let out (Q : Toy) := (toyCodec.toEip Q).data.toList
  match ad.toNat with
  | 0x05 => ((Midfall.Yul.modexpRelation.respond ⟨.staticcall, 0, 5, 0, ⟨inp.toArray⟩⟩).map
      fun o => o.returndata.data.toList)
  | 0x0b => do
      if inp.length ≠ 256 then none
      return out ((← rdPt (inp.take 128)) * (← rdPt (inp.drop 128)))
  | 0x0c => do
      if inp.length = 0 ∨ inp.length % 160 ≠ 0 then none
      let l ← (chunks 160 inp).mapM fun c => (rdPt (c.take 128)).map fun Q => gsmul (num (c.drop 128)) Q
      return out l.prod
  | 0x0f => do
      if inp.length = 0 ∨ inp.length % 384 ≠ 0 then none
      let l ← (chunks 384 inp).mapM fun c => (rdPt (c.take 128)).map fun Q =>
        (Multiplicative.toAdd Q : ZMod r) * num (c.drop 128)
      return (natToBytesBE (if l.sum = 0 then 1 else 0) 32).data.toList
  | _ => none

/-- The relation has no word in the zone: `Stable`. -/
def stable (name : String) (fs : Facts) (z : Zone) : List String :=
  if fs.any fun ((q, i), _) => inZ z q i then [name ++ ": not stable"] else []

/-- `OpenShape`, computed. -/
def shape : List String :=
  let P := p.protocol
  let t (n : String) (b : Bool) := if b then [] else ["shape: " ++ n]
  t "wf" p.opening.wf ++
  t "evals" (p.sets.all fun S => S.coms.all fun
    | none => true
    | some s => S.rots.all fun rot => P.evals.contains (s, rot)) ++
  t "coms" (p.sets.all fun S => S.coms.all fun
    | none => true
    | some (.instance_ _ _) => true
    | some (.anon _) => false
    | some (.fixed c) => c < P.fixedColumns
    | some (.sigma i) => i < P.permColumns
    | some s => P.commitments.contains s) ++
  t "selectors" (P.selectors.all (· < P.fixedColumns)) ++ t "nodup" (decide P.commitments.Nodup) ++
  t "hfit" (p.layout.numInstanceCptr < 2 ^ 256) ++
  t "sets" (p.sets.all fun S => !S.rots.isEmpty && !S.coms.isEmpty)

/-- **W6.5b and W6.5c**: the pairs that the code writes for the last multiplication, one by one, and
    the names of the variables it declares. -/
def pairsWritten : List String :=
  let S := p.opening
  let n := S.sets.length
  let V : Vars := (List.range n).map (fun s =>
      (Midfall.Ir.idxName "x4_pow_" (s + 1), wd (powT (cutT p) a.1.x4 (s + 1)))) ++
    [("lin_x_split", wd a.2.2.1), ("lin_one_minus_x_n", wd a.2.2.2), ("r", rW)]
  let σ := storeOf (x1F p a ++ bucketsF p a ++ comsF p vk a)
  let code := Midfall.Ir.toACodeL (S.pairsPC S.msmFrame 0 S.entries ++
    Midfall.Ir.pairPC S.msmFrame (S.msmTerms - 1) (S.adr .fCom) (.data, S.ix .fCom)
      (Midfall.Ir.pv (Midfall.Ir.idxName "x4_pow_" n)))
  match semL (ctx p) {} (Oracle.ordinary fun _ _ => none) code V σ with
  | .next V' σ' =>
      let out : Facts := (msmPairsT p vk a).zipIdx.flatMap fun (q, i) =>
        ptF toyCodec .msm (5 * i) q.1 ++ [((.msm, 5 * i + 4), wd q.2)]
      let new := V'.take (V'.length - V.length)
      (if V'.drop new.length == V then [] else ["pairs: variables"]) ++
      (if new.all fun b => (List.range 200).any fun k => b.1 == Midfall.Ir.OpeningSchedule.linQ k ||
        b.1 == Midfall.Ir.OpeningSchedule.linC k then [] else ["pairs: names"]) ++
      (if holds out σ' then [] else ["pairs: the words"]) ++
      (if (watched p).all fun (q, i) => inZ [(.msm, 0, 5 * S.msmTerms)] q i ||
        σ' (.mem q i) == σ (.mem q i) then [] else ["pairs: frame"])
  | _ => ["pairs: the end"]

/-- **All statements on one typed input.** `τ`: the secret of the toy SRS. -/
def circuit (H : Hash) (acc : Toy × Toy) : List String :=
  let g : Toy := .ofAdd 1
  let site := 40
  let inp := openInF toyCodec p vk a g
  let fe := (fEvalT p vk a.1 a.2.1).toOption
  let k := openingT p vk g a.1 a.2.1 a.2.2
  let run := fun n i o z c => runBlock p a H n i o z c toyPc
  let xin := dF (p.opening.ix .x) a.1.x ++
    [((.vk, 4), wd vk.domain.omega), ((.vk, 5), wd vk.domain.omegaInv)]
  shape p ++
  (if holds (evalsF p a ++ comsF p vk a) (storeOf inp) then [] else ["W6i"]) ++
  -- W6s
  stable "entry" inp (openingZ p) ++ stable "rotations" (rotsF p vk a) (x1PowersZ p ++ evalSetsZ p) ++
  stable "x1 powers" (x1F p a) (evalSetsZ p ++ fEvalZ p) ++
  stable "accumulator" (accF toyCodec p (some acc)) (openingZ p) ++
  stable "vk" ((List.range 200).map fun j => ((.vk, j), 0)) (openingZ p ++ batchZ p) ++
  -- W6.1 to W6.6, each from its own relation
  run "rotations" xin (some (rotsF p vk a)) (rotationsZ p) (rotationsC p) ++
  run "x1 powers" (dF (p.opening.ix .x1) a.1.x1) (some (x1F p a)) (x1PowersZ p) (x1PowersC p) ++
  ((p.sets.zip p.opening.sets).zipIdx.flatMap fun ((S, T), s) =>
    run s!"set {s}" (x1F p a ++ evalsF p a) (some (setEvalF p a s S)) (evalSetZ p s T) (evalSetC p s T)) ++
  run "sets" (x1F p a ++ evalsF p a) (some (setEvalsF p a)) (evalSetsZ p) (evalSetsC p) ++
  run "f_eval" (fEvalInF p vk a) (fe.map fun v => dF (p.opening.ix .fEval) v) (fEvalZ p)
    (fEvalC p site) ++
  (let v := fe.getD 77
   let C := finalComT p vk a.1 a.2.1 a.2.2
   let w := vT p a.1 v
   let pi := a.1.ptNamed p.protocol .pi
   (if ((msmPairsT p vk a).map fun q => gsmul q.2 q.1).prod = C ∧
      (msmPairsT p vk a).length = p.opening.msmTerms then [] else ["W6.5b"]) ++
   run "final MSM" (msmInF p vk a v) (some (finalF toyCodec p (C, w))) (finalMsmZ p) (finalMsmC p site) ++
   run "pairing inputs" (pairInF toyCodec p g ((C, w), (pi, a.1.x3)))
     (some (pairF toyCodec p ⟨pi, C * (gsmul w g)⁻¹ * gsmul a.1.x3 pi⟩)) (pairingInputsZ p)
     (pairingInputsC p site)) ++
  pairsWritten p vk a ++
  -- W6
  run "section" inp (k.map fun k => inp ++ pairF toyCodec p k) (openingZ p) (openingC p site) ++
  -- W7
  (let k := k.getD ⟨acc.2, acc.1⟩
   let A := if p.acc.isSome then some acc else none
   run "batching" (accF toyCodec p A ++ pairF toyCodec p k) (some (pairF toyCodec p (batchT (p := r) H toyCodec A k)))
     (batchZ p) (batchC p site))

/-- **WV on one pair**: the verdict against the pairing equation, for the secret `τ`. -/
def verdict (τ : Fr r) (k : PairIn Toy) : List String :=
  let g2w (i : Nat) (Q : Toy) : Facts := (List.range 8).map fun j =>
    ((.vk, i + j), wordFrom (toyG2.toEip Q).data.toList (32 * j))
  let σ := storeOf (pairF toyCodec p k ++ g2w 16 (.ofAdd 1) ++ g2w 24 (Multiplicative.ofAdd (-τ)))
  let good : Bool := (show Fr r from Multiplicative.toAdd k.lhs) * τ = Multiplicative.toAdd k.rhs
  match semL (ctx p) {} (Oracle.ordinary toyPc) (verdictC p 40) V₀ σ, good with
  | .returned w _, true => if w = 1 then [] else ["verdict: the word"]
  | .reject, false => []
  | .returned _ _, false => ["verdict: accepts a false equation"]
  | _, _ => ["verdict: rejects a true equation"]

/-- **Controls**: statements that are false on purpose. Each must be found; the names of those that
    are not. One word is left out of an input relation, one slot out of a zone, one precompile fails. -/
def controls (H : Hash) : List String :=
  let g : Toy := .ofAdd 1
  let without (r : RegionName) (i : Nat) (fs : Facts) : Facts := fs.filter fun (k, _) => k ≠ (r, i)
  let found (n : String) (l : List String) := if l.isEmpty then [n ++ ": not found"] else []
  let fe := ((fEvalT p vk a.1 a.2.1).toOption).getD 0
  let fin := finalF toyCodec p (finalComT p vk a.1 a.2.1 a.2.2, vT p a.1 fe)
  let msm (inp : Facts) (z : Zone) (Pc : Precompiles) :=
    runBlock p a H "final MSM" inp (some fin) z (finalMsmC p 40) Pc
  let inp := msmInF p vk a fe
  let failing (ad : Nat) : Precompiles := fun b i => if b.toNat = ad then none else toyPc b i
  let k : PairIn Toy := ⟨.ofAdd 5, .ofAdd 7⟩
  let pin := pairInF toyCodec p g ((k.lhs, 3), (k.rhs, 4))
  let pout := pairF toyCodec p ⟨k.rhs, k.lhs * (gsmul 3 g)⁻¹ * gsmul 4 k.rhs⟩
  let pr (z : Zone) (Pc : Precompiles) (out : Facts) :=
    runBlock p a H "pairing inputs" pin (some out) z (pairingInputsC p 40) Pc
  (if (msm inp (finalMsmZ p) toyPc).isEmpty ∧ (pr (pairingInputsZ p) toyPc pout).isEmpty then []
    else ["the true statements"]) ++
  found "x4 left out" (msm (without .data (p.opening.ix .x4) inp) (finalMsmZ p) toyPc) ++
  -- the power of the linearized polynomial: a committed instance column has no pair, so its power is
  -- not read
  (let i := ((p.sets.find? (·.coms.contains none)).map (·.coms.idxOf none)).getD 0
   found "a power of x1 left out"
    (msm (without .data (p.opening.ix .x1Powers + i) inp) (finalMsmZ p) toyPc)) ++
  found "a word of f_com left out" (msm (without .data (p.opening.ix .fCom + 3) inp) (finalMsmZ p) toyPc) ++
  found "the last word of the frame of the MSM" (msm inp
    [(.msm, 0, 5 * p.opening.msmTerms - 1), (.data, p.opening.ix .finalCom, 4), (.data, p.opening.ix .v, 1)] toyPc) ++
  found "MSM fails" (msm inp (finalMsmZ p) (failing 0x0c)) ++
  found "ADD fails" (pr (pairingInputsZ p) (failing 0x0b) pout) ++
  found "the last word of the frame of the pairing inputs" (pr [(.pcs, 0, 8),
    (.data, p.opening.ix .pairingLhs, 4), (.data, p.opening.ix .pairingRhs, 4)] toyPc pout) ++
  found "x3·pi forgotten" (pr (pairingInputsZ p) toyPc (pairF toyCodec p ⟨k.rhs, k.lhs * (gsmul 3 g)⁻¹⟩)) ++
  found "modexp fails" (runBlock p a H "f_eval" (fEvalInF p vk a)
    (some (dF (p.opening.ix .fEval) fe)) (fEvalZ p) (fEvalC p 40) (failing 5))

/-! ### The inputs -/

/-- A pseudo-random number. -/
def rnd (seed i : Nat) : Fr r := frOfDigest (keccak256 (natToBytesBE (seed * 1000003 + i) 32))

/-- A pseudo-random typed input: every value independent of the others. -/
def argOfSeed (seed : Nat) : OpenArg Toy :=
  let P := p.protocol
  let l (o n : Nat) : List (Fr r) := (List.range n).map fun i => rnd seed (o + i)
  ({ pts := (l 1000 P.points.length).map .ofAdd, evals := l 3000 P.evals.length
     qEvals := l 6000 p.sets.length, user := l 7000 p.layout.userChallenges, theta := rnd seed 1
     beta := rnd seed 2, gamma := rnd seed 3, trash := rnd seed 4, y := rnd seed 5, x := rnd seed 6
     x1 := rnd seed 7, x2 := rnd seed 8, x3 := rnd seed 9, x4 := rnd seed 10 },
   { eval := rnd seed 11, buckets := l 8000 P.selectors.length }, (rnd seed 12, rnd seed 13))

/-- **The inputs tried**: a random one, and the edges. -/
def cases : List (String × OpenArg Toy) :=
  let a := argOfSeed p 1
  let withR (f : Reads (Fr r) Toy → Reads (Fr r) Toy) : OpenArg Toy := (f a.1, a.2)
  let i := ((p.sets.head?.bind (·.rots.head?)).getD 0)
  [("random", a), ("random 2", argOfSeed p 2), ("x = 0", withR fun q => { q with x := 0 }),
   ("x3 an opening point", withR fun q => { q with x3 := rotPoint vk q.x i }),
   ("x = 0, x3 = 0", withR fun q => { q with x := 0, x3 := 0 }),
   ("x1 = x2 = x4 = 0", withR fun q => { q with x1 := 0, x2 := 0, x4 := 0 }),
   ("identity points", withR fun q => { q with pts := q.pts.map fun _ => 1 }),
   ("zero scalars", ({ a.1 with evals := a.1.evals.map fun _ => 0, qEvals := a.1.qEvals.map fun _ => 0 },
      ⟨0, a.2.1.buckets.map fun _ => 0⟩, (0, 0)))]

/-- **Point sets that no recorded circuit has**, for the sub-blocks whose statements do not ask
    where the evaluations and commitments are: the rotation points, the powers of `x1`, `f_eval`. The
    sets of the plan are replaced; a set is a list of rotations and a number of polynomials. -/
def cornerPlans : List (String × Plan) :=
  let v (l : List (List Int × Nat)) : Plan :=
    { p with sets := l.map fun (rots, n) => ⟨rots, List.replicate n none⟩ }
  [("no set", v []), ("one polynomial at one rotation", v [([0], 1)]), ("only the rotation 7", v [([7], 2)]),
   ("only the rotation -7", v [([-7], 2)]), ("gaps, not in order", v [([5, -3], 2), ([2, 9, 0], 4), ([-1], 65)]),
   ("28 rotations", v [((List.range 28).map fun i => (i : Int) - 14, 3)]),
   ("nine sets", v ((List.range 9).map fun i => ([(i : Int)], 1)))]

/-- The three sub-blocks on the plans above. -/
def corners (H : Hash) : List String :=
  (cornerPlans p).flatMap fun (n, p) => [false, true].flatMap fun cut =>
    let p : Plan := { p with input := { p.input with
      render := { p.input.render with truncatedChallenges := cut } } }
    [false, true].flatMap fun hit =>
      let a := argOfSeed p 3
      let last := ((p.sets.getLast?.bind (·.rots.getLast?)).getD 0)
      let a : OpenArg Toy :=
        if hit then ({ a.1 with x3 := rotPoint vk a.1.x last }, a.2) else a
      let xin := dF (p.opening.ix .x) a.1.x ++
        [((.vk, 4), wd vk.domain.omega), ((.vk, 5), wd vk.domain.omegaInv)]
      let run := fun s i o z c => runBlock p a H s!"{n}, cut {cut}, x3 a point {hit}: {s}" i o z c toyPc
      run "rotations" xin (some (rotsF p vk a)) (rotationsZ p) (rotationsC p) ++
      run "x1 powers" (dF (p.opening.ix .x1) a.1.x1) (some (x1F p a)) (x1PowersZ p) (x1PowersC p) ++
      run "f_eval" (fEvalInF p vk a) ((fEvalT p vk a.1 a.2.1).toOption.map fun v =>
        dF (p.opening.ix .fEval) v) (fEvalZ p) (fEvalC p 0)

end Midfall.Corpus.OpeningCode

open Midfall Midfall.Corpus Midfall.Corpus.OpeningCode Midfall.Reference Midfall.Assumptions
  Midfall.Spec in
/-- See the module docstring. -/
def Midfall.Corpus.OpeningCode.main (args : List String) : IO UInt32 := do
  let short := args.contains "--short"
  let onlyCorners := args.contains "--corners"
  let root :: only := args.filter (!·.startsWith "--") | IO.eprintln "usage: StageOpeningCode <corpus/pin-outputs> [circuit …]"; return 2
  let mut bad := 0
  let mut done : List String := []
  for d in (← System.FilePath.readDir root).qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "generator_config.json").pathExists do continue
    unless only.isEmpty || only.contains d.fileName do continue
    let c ← try Case.read d.path catch e => pure (.error (toString e))
    match c with
    | .error e => bad := bad + (← notRead d.fileName e)
    | .ok c =>
      match planOf c.input with
      | .error e => IO.println s!"{c.name}: no plan, {repr e}"
      | .ok p =>
        done := c.name :: done
        let vk := keyOf p.input.vk
        let acc : Toy × Toy := (.ofAdd (rnd 9 1), .ofAdd (rnd 9 2))
        IO.println s!"{c.name}: sets {p.sets.map fun s => (s.rots.length, s.coms.length)}, rolled {
          p.opening.sets.map (·.rolled)}, terms {p.opening.msmTerms}, accumulator {p.acc.isSome}"
        if onlyCorners then
          let e := OpeningCode.corners p vk keccak256 ++ controls p vk (argOfSeed p 1) keccak256
          bad := bad + e.length
          IO.println s!"  corners and controls: {if e.isEmpty then "all hold" else s!"FALSE {e}"}"
          continue
        for (n, a) in cases p vk do
          if short ∧ ¬ ["random", "x3 an opening point", "identity points"].contains n then continue
          for (hn, H, acc) in [("", (keccak256 : Halo2.Hash), acc),
              (", alpha = 0, identities", (fun _ => 0), ((1 : Toy), (1 : Toy)))] do
            if hn ≠ "" ∧ ¬ (p.acc.isSome ∧ n = "random") then continue
            let e := circuit p vk a H acc
            bad := bad + e.length
            let k := Midfall.Proofs.Algebra.Stages.openingT p vk (Multiplicative.ofAdd (1 : ZMod r)) a.1 a.2.1 a.2.2
            IO.println s!"  {n}{hn}: {if e.isEmpty then "all hold" else s!"FALSE {e}"}; section {
              if k.isSome then "has a value" else "rejects"}"
        let τ : Fr r := rnd 9 3
        let L : Fr r := rnd 9 4
        let e := verdict p τ ⟨.ofAdd L, .ofAdd (L * τ)⟩ ++ verdict p τ ⟨.ofAdd L, .ofAdd (L * τ + 1)⟩ ++
          verdict p τ ⟨1, 1⟩ ++ verdict p τ ⟨1, .ofAdd 1⟩ ++ verdict p τ ⟨.ofAdd (L * τ), .ofAdd L⟩
        let ctl := controls p vk (argOfSeed p 1) keccak256
        bad := bad + e.length + ctl.length
        IO.println s!"  verdict: {if e.isEmpty then "all hold" else s!"FALSE {e}"}; controls: {
          if ctl.isEmpty then "all found" else s!"{ctl}"}"
        (← IO.getStdout).flush
  bad := bad + (← missing root only done (·.planned))
  IO.println s!"{done.length} circuits, {bad} failures"
  return if bad = 0 && !done.isEmpty then 0 else 1
