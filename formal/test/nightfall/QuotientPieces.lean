import Harness

/-!
# QuotientPieces: the quotient around the interpreter, and the linearization

## Purpose
The pieces of the deployed contract at lines 1314–1464 (the helper `q_pow5`, the comment, the
registers, the bucket and power loops), 1861–1955 and 1976–2147 (the native permutation and lookup
bodies), 2487–2494 and 2688–2784 (after the interpreter, and the linearization): printed from
the builders, compared, and checked. The code generated for this circuit that another part writes
(the identities computed inline, the bodies of the four native identities, the trash identities) is
read from the text and annotated when the test runs, and only checked here, so that the whole
quotient block can be checked in one run.

## Main definitions
* `nfNative`, `nfPerm`, `nfLookups`, `nfTails`, `nfLin`: the circuit's values, each with the lines
  it is read from.
* `oddPerm`, `oddLookups`: made-up arguments for the branches this circuit does not take, checked
  only.
* `Generated`, `generated`: the generated code read from the text.
* `layoutsAgree`: the interpreter's own layout gives its regions the addresses of the shared one.
* `quotientPieces`, `quotientChecks`: the comparisons and the check runs of this part.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Harness`. For the check only, the trash identities' calls of `q_pow5` are replaced by the
products the helper computes, because the annotator of `test/qvm/NativeBody.lean` does not read
calls.

## References
`test/nightfall/README.md`; `test/qvm/README.md`. V l.n is line n of the verifier.
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.QvmTest Midfall.Proofs.Coverage.Qvm

/-! ### The circuit's values -/

/-- The words every native body uses. -/
def nfNative : NativePlan where
  toMainMap := nightfallMap
  theta := 0x69a0                      -- `THETA_MPTR` (V l.94)
  beta := 0x69c0                       -- `BETA_MPTR` (V l.95)
  gamma := 0x69e0                      -- `GAMMA_MPTR` (V l.96)
  x := 0x6a40                          -- `X_MPTR` (V l.99)
  l0 := 0x6d60                         -- `L_0_MPTR` (V l.118)
  lLast := 0x6d20                      -- `L_LAST_MPTR` (V l.116)
  lBlind := 0x6d40                     -- `L_BLIND_MPTR` (V l.117)
  pow5 := true                         -- the helper is rendered (V l.1331)

/-- `n` words from the address `a`, `stride` bytes apart. -/
def words (a n : Nat) (stride : Nat := 0x20) : List EvalWord :=
  (List.range n).map fun i => .at (a + stride * i)

/-- The permutation argument: 18 columns in 6 sets of 3. -/
def nfPerm : PermPlan where
  vals := List.map some <|
    words 0x8a40 1 ++ words 0x8540 5 ++ words 0x8520 1 ++       -- V l.1873, 1875–1878, 1881
    [.sym "INSTANCE_EVAL_MPTR" 0x6d80] ++                     -- V l.1882 (value: l.119)
    words 0x8640 9 ++ words 0x8a20 1                            -- V l.1884–1887, 1890
  sigmas := words 0x8c60 18                                     -- V l.1892–1895
  zs := (List.range 6).map fun s =>                             -- V l.1899, 1906, 1913
    (.at (0x8ea0 + 0x60 * s), .at (0x8ec0 + 0x60 * s),          -- V l.1902, 1909
     if s < 5 then some (.at (0x8ee0 + 0x60 * s)) else none)    -- V l.1916
  chunk := 3                                                    -- V l.1871
  delta := 0x8634d0aa021aaf843cab354fabb0062f6502437c6a09c006c083479590189d7 -- V l.1862

/-- A query of fixed column `i` at the current row, in the word `a`. -/
def fx (i a : Nat) : NExpr := .col .fixed i 0 (.at a)
/-- A query of advice column `i` at the current row, in the word `a`. -/
def ad (i a : Nat) : NExpr := .col .advice i 0 (.at a)

/-- The 16 columns of the second lookup: `a_14`, `a_0` to `a_13`, `f_13` (V l.2048–2078). -/
def nfWide : List NExpr :=
  [ad 14 0x8a20] ++ (List.range 5).map (fun i => ad i (0x8540 + 0x20 * i)) ++
    (List.range 9).map (fun i => ad (5 + i) (0x8640 + 0x20 * i)) ++ [fx 13 0x8be0]

/-- The two lookups: a range check of four limbs at once, and a lookup of a whole row. -/
def nfLookups : List LookupPlan :=
  [{ m := .at 0x90c0, hs := [.at 0x90e0]                        -- V l.2035, 2026
     z := .at 0x9100, zNext := .at 0x9120                       -- V l.2033
     chunks := [(List.range 4).map fun i =>                     -- V l.1997
       [fx 10 0x8b80, ad (1 + i) (0x8560 + 0x20 * i)]]          -- V l.1994, 1999
     table := [fx 11 0x8ba0, fx 12 0x8bc0]                      -- V l.2028, 2030
     selector := fx 17 0x8c00 },                                -- V l.2027
   { m := .at 0x9140, hs := [.at 0x9160]                        -- V l.2141, 2085
     z := .at 0x9180, zNext := .at 0x91a0                       -- V l.2139
     chunks := [[nfWide]]                                       -- V l.2048–2079
     table := nfWide.map fun e =>                               -- V l.2086–2137
       .prod (.sum (.const 1) (.neg (fx 24 0x8c20))) e
     selector := .const 1 }]                                    -- V l.2086, 2138

/-- The buckets' last powers (V l.2696–2733): bucket `s` is at offset `32·s`, power `k` at
    `32·k`. -/
def nfTails : List SelTail :=
  [⟨0, 0x0600 / 32⟩, ⟨1, 0x05e0 / 32⟩, ⟨2, 0x0580 / 32⟩, ⟨3, 0x0520 / 32⟩, ⟨4, 0x04c0 / 32⟩,
   ⟨5, 0x0460 / 32⟩, ⟨6, 0x0400 / 32⟩, ⟨7, 0x03a0 / 32⟩, ⟨8, 0x0340 / 32⟩, ⟨9, 0x0280 / 32⟩]

/-- δ is `7^(2^32)`, which is `ff`'s definition of `DELTA` when 7 is the field's generator. -/
example : (List.range 32).foldl (fun a _ => a * a % frMod) 7 = nfPerm.delta := by decide

/-- `QUOTIENT_EVAL_MPTR` (V l.123). -/
def nfQuotEval : Nat := 0x6da0

/-- The linearization: `k` from V l.2762, `QUOTIENT_MPTR` from V l.124. -/
def nfLin : LinPlan := ⟨21, challengeMptr, nfNative.x, 0x6dc0⟩

/-! ### Made-up arguments -/

/-- **A permutation argument with the branches the deployed one does not take**: a simple selector
    among the columns, and a last set with fewer columns than the others. The words are any words of
    the evaluations. -/
def oddPerm : PermPlan where
  vals := [some (.at 0x8540), none, some (.at 0x8580), some (.at 0x8600)]
  sigmas := [.at 0x8c60, .at 0x8ce0, .at 0x8d60, .at 0x8de0]
  zs := [(.at 0x8ea0, .at 0x8ec0, some (.at 0x8ee0)), (.at 0x8f00, .at 0x8f20, none)]
  chunk := 3
  delta := nfPerm.delta

/-- **Lookups with the branches the deployed ones do not take**: two helpers; a chunk of two inputs,
    which is too short for a shared prefix, with a fifth power, coefficients, a constant and a
    simple selector; an empty chunk; a lookup without inputs and without table. -/
def oddLookups : List LookupPlan :=
  let a := ad 0 0x8540
  let p5 : NExpr := .prod (.prod (.prod (.prod a a) a) a) a
  [{ m := .at 0x90c0, hs := [.at 0x90e0, .at 0x9100], z := .at 0x9120, zNext := .at 0x9140
     chunks := [[[p5, .sum (.scaled p5 3) (.const 7)], [.neg (.prod a (fx 1 0x8ba0)), a]], []]
     table := [.selector 2, .sum a (.neg a)], selector := .selector 2 },
   { m := .at 0x9160, hs := [], z := .at 0x9180, zNext := .at 0x91a0, chunks := [], table := []
     selector := .const 0 }]

/-! ### Comparing -/

/-- The deployed quotient program, decoded from the payload. -/
def nfProg (d : Deployed) : Except String (List QInstr) :=
  decodeAll (d.pay.extract (progMptr - vkMptr) (progMptr - vkMptr + progLen)) progLen 0

/-- Splits lines at the lines that contain `m`, which are dropped. -/
def splitAt' (m : String) (ls : List String) : List (List String) :=
  ls.foldr (init := [[]]) fun l acc =>
    if (l.splitOn m).length > 1 then [] :: acc
    else match acc with
      | [] => [[l]]
      | a :: as => (l :: a) :: as

/-- **The quotient block with a marker for each generated part**, cut at the markers: every line of
    lines 1336–2742 that is not generated for the circuit. The two bodies written here are
    generated code too for the block's builder, and compared on their own. -/
def blockPieces (d : Deployed) : Except String (List Piece) := do
  let mark := [PCode.letE "GENERATED" (pd 0)]
  let b := quotientBlockPC (mkCfg d.pay) (← nfProg d)
    { inline := mark, native := fun _ => mark, trash := mark, tails := nfTails,
      quotEval := nfQuotEval }
  let parts := splitAt' "GENERATED" (linesL 12 (toCstL [b]))
  let ranges := [("comment and prologue", 1336, 1465),
    ("machine registers to arm 0x19", 1565, 1860),
    ("arm 0x19 to arm 0x1f", 1956, 1975), ("arm 0x1f to identity 0", 2148, 2168),
    ("identity 0 to 1", 2314, 2315), ("identity 1 to 2", 2365, 2366),
    ("identity 2 to 3", 2404, 2405), ("identity 3 to the trash identities", 2443, 2494),
    ("selector tails, stored value, end", 2688, 2742)]
  unless parts.length = ranges.length do
    throw s!"the block has {parts.length} parts, expected {ranges.length}"
  return (ranges.zip parts).map fun ((t, a, b), ls) =>
    { tag := "quotient block, " ++ t, first := a, last := b, text := "\n".intercalate ls }

/-- The comparisons of this part. -/
def quotientPieces (d : Deployed) : Except String (List Piece) := do
  let flat (tag : String) (a b : Nat) (c : List PCode) : Piece :=
    { tag, first := a, last := b, text := printFlat 24 (toCstL c) }
  return [piece "q_pow5 and the comment's first line" 1314 1335 12 (quotientHelpersC [qPow5PF])] ++
    (← blockPieces d) ++
    [flat "native permutation body" 1861 1955 (permBodyPC nfNative nfPerm),
     flat "native lookup body" 1976 2147 (lookupBodyPC nfNative nfLookups),
     piece "linearization, and the empty line after it" 2743 2784 12
       (toCstL [linearizationPC nfLin] ++ [.trivia .blank])]

/-! ### Checking -/

/-- **The interpreter's own layout and the shared one agree**: same address for each of its
    regions, and no region longer than the shared one. -/
def layoutsAgree (d : Deployed) (p : List QInstr) : Bool :=
  let L := qLayout (mkCfg d.pay) p
  let M := nightfallLayout d
  ([.vk, .data, .sel, .numer, .spow, .stack] : List RegionName).all fun r =>
    (L.region r).base == (M.region r).base && (L.region r).words == (M.region r).words

/-- The state after some code, if the check accepts it and it ends normally. -/
def stateAfter (d : Deployed) (S : SState) (c : List PCode) : Except String SState :=
  match checkL ⟨nightfallLayout d, []⟩ none S 0 (toACodeL c) with
  | .ok R => match R.nx with
      | some S => .ok S
      | none => .error "the code never ends normally"
  | .error e => .error s!"rejected: {(repr e).pretty.take 400}"

/-- `q_pow5(x)` replaced by the products it stands for. -/
def expandPow5 : List String → List String
  | "q_pow5" :: "(" :: x :: ")" :: ts =>
      let sq := ["mulmod", "(", x, ",", x, ",", "r", ")"]
      ["mulmod", "(", x, ",", "mulmod", "("] ++ sq ++ [","] ++ sq ++
        [",", "r", ")", ",", "r", ")"] ++ expandPow5 ts
  | t :: ts => t :: expandPow5 ts
  | [] => []

/-- The statements of lines `a … b`, annotated from the state `S`; an error if the annotated code
    does not erase to them. -/
def readLines (d : Deployed) (S : SState) (a b : Nat) : Except String (List PCode) := do
  let ts := expandPow5 (tokens (d.slice a b)) ++ ["}"]
  let (ss, rest) ← (stmts.run (constants (tokens d.src))).run ts
  unless rest.isEmpty do throw s!"lines {a}-{b}: text left over"
  let (c, _) ← annL (nightfallLayout d) ⟨S.ns, S.K⟩ ss
  unless YulSemantics.SyntaxEq.stmtsBeq (emitL (toACodeL c)) ss do
    throw s!"lines {a}-{b}: the annotated code is not the text's"
  return c

/-- **The generated code read from the text**: what part `steps` writes. -/
structure Generated where
  /-- The identities computed inline (V l.1466–1564). -/
  inline : List PCode
  /-- The bodies of `native_identity`'s cases (V l.2169–2442). -/
  ident : List (NK × List PCode)
  /-- The trash identities (V l.2495–2687). -/
  trash : List PCode

/-- Reads it. A native body is annotated in the state the interpreter's theorem gives it (`NB`),
    without the value of `q_pc`: no body may depend on where its instruction stands. -/
def generated (d : Deployed) (p : List QInstr) : Except String Generated := do
  let cfg := mkCfg d.pay
  let S ← stateAfter d (segStart []) (qRegsPC cfg progLen)
  let idents := (← nativeBodies d.src).filter fun b => b.1 ≠ .perm ∧ b.1 ≠ .lookup
  let ident ← idents.mapM fun (n, b) => do
    let T := NB (qLayout cfg p) cfg p (segStart []) n 0
    let (c, _) ← annL (nightfallLayout d) ⟨T.ns, T.K.filter (·.1 ≠ "q_pc")⟩ b
    unless YulSemantics.SyntaxEq.stmtsBeq (emitL (toACodeL c)) b do
      throw s!"native identity {repr n}: the annotated code is not the text's"
    return (n, c)
  return { inline := ← readLines d S 1466 1564, ident, trash := ← readLines d S 2495 2687 }

/-- The check runs of this part. -/
def quotientChecks (d : Deployed) : Except String (List CheckRun) := do
  let cfg := mkCfg d.pay
  let p ← nfProg d
  unless (encodeProg p).length = progLen do throw "the program's length is not the deployed one"
  unless layoutsAgree d p do throw "the interpreter's layout and the shared layout differ"
  let g ← generated d p
  let perm := permBodyPC nfNative nfPerm
  let lookup := lookupBodyPC nfNative nfLookups
  let native : NK → List PCode := fun
    | .perm => perm
    | .lookup => lookup
    | n => (g.ident.lookup n).getD []
  -- The interpreter's theorem starts from a state in which the buckets and the powers are written:
  -- what the prologue leaves, without its registers, which the theorem adds itself.
  let S1 ← stateAfter d (segStart []) (qRegsPC cfg progLen ++ qBucketsPC cfg progLen ++
    qPowersPC cfg progLen)
  let S0 : SState := { segStart [] with D := S1.D }
  let hyp := natAccB (qLayout cfg p) cfg p S0 [] native
  unless hyp do
    throw "natAccB is false: a native body does not satisfy the interpreter's hypothesis"
  let block := quotientBlockPC cfg p
    { inline := g.inline, native, trash := g.trash, tails := nfTails, quotEval := nfQuotEval }
  let run (tag : String) (start : SState) (code : List PCode) (accept : Bool := true) : CheckRun :=
    { tag, fns := [qPow5PF.sig], start, code, accept }
  let arm (n : NK) := NB (qLayout cfg p) cfg p S0 n 0
  return [run s!"prologue (natAccB on the six native bodies: {hyp}; the interpreter's layout \
        agrees with the shared one: {layoutsAgree d p})" (segStart []) (qProloguePC cfg progLen []),
    run "native permutation body, in the interpreter's scope" (arm .perm) perm,
    run "native lookup body, in the interpreter's scope" (arm .lookup) lookup,
    run "selector tails and stored value" S1 (qFinishPC cfg progLen nfTails nfQuotEval),
    run "linearization" (segStart []) [linearizationPC nfLin],
    run "made-up permutation body, other branches" (arm .perm) (permBodyPC nfNative oddPerm),
    run "made-up lookup body, other branches" (arm .lookup) (lookupBodyPC nfNative oddLookups),
    run "quotient block and linearization, whole, shared layout" (segStart [])
      [block, linearizationPC nfLin],
    run "tails before the powers of y are written" (← stateAfter d (segStart [])
        (qRegsPC cfg progLen ++ qBucketsPC cfg progLen))
      (qFinishPC cfg progLen nfTails nfQuotEval) false,
    run "permutation body with one permutation evaluation missing" (arm .perm)
      (permBodyPC nfNative { nfPerm with sigmas := nfPerm.sigmas.dropLast }) false,
    run "lookup body with its tables one word lower than the stack" (arm .lookup)
      (lookupBodyPC { nfNative with stack := stackMptr - 32 } nfLookups) false]

end Midfall.Nightfall
