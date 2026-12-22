import Midfall
import NativeBody

/-!
# StepsParse: reading generated identities from a verifier's text, as lists of steps

## Purpose
The compiler from gate expressions to steps (`Midfall.Ir.Qvm.QStep`) does not exist yet, so the
tests read the steps from the text of a generated contract when they run. This file is that
reader, for any output of the generator: the inline identities, the native identities, the trash
block, and the addresses they use. It is strict: a line that is not one of the forms, a name the
emitter does not give, an address other than the expected one, is an error. Nothing read is stored.

Printing the steps read and comparing with the text says that the steps can express every line.
It does not say that they are the right steps for the circuit.

## Main definitions
* `Line`, `linesOf`: a line of the file: its number and its tokens.
* `isName`, `parseArg`, `parseStep`: a name of the emitter, an operand, one step.
* `parseAdvance`, `parseSelFold`, `parseIdent`, `parseIdents`: an identity with its fold;
  identities up to the end of the lines. `parseTrash`: a trash argument.
* `Found`, `findInline`, `findNative`, `findTrash`: the three places, with their line numbers.
* `mapOf`: the memory map, from the contract's constants and the interpreter's prologue.
* `flatText`, `spliceCases`: the text of generated lines, and of the arms around them.
* `stepLayout`, `stepStart`: the layout of a map, and the state in which the identities run.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
The reader is not trusted: its result is printed again and compared with the lines it read.

## References
`Midfall/Ir/Blocks/Quotient/Steps.lean`; template `QuotientNumeratorBlock.yul` lines 139–147,
1117–1124, 1201–1205; `test/nightfall/README.md`.
-/
set_option autoImplicit false

namespace Midfall.StepsTest
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.QvmTest

/-! ### Lines and steps -/

/-- A line of a file: its number (from 1) and its tokens, comments dropped. -/
abbrev Line := Nat × List String

/-- The lines `a … b` of a file (1-based, inclusive), as tokens. -/
def linesOf (src : Array String) (a b : Nat) : List Line :=
  (List.range (b + 1 - a)).map fun i => (a + i, tokens (src.getD (a + i - 1) ""))

/-- The number of a temporary `varN`; `none` for any other name. -/
def varNo (s : String) : Option Nat := do
  let n ← (← s.dropPrefix? "var").toString.toNat?
  if qVar n = s then some n else none

/-- `s` is the name of a column's evaluation, as `qCol` writes it. -/
def isCol (s : String) : Bool :=
  match s.splitOn "_" with
  | [p, c] => ok p c (some 0)
  | [p, c, "next", k] => ok p c (k.toNat?.map Int.ofNat)
  | [p, c, "prev", k] => ok p c (k.toNat?.map fun n => - Int.ofNat n)
  | _ => false
where
  /-- The name built from the parts is `s`. -/
  ok (p c : String) (rot : Option Int) : Bool :=
    p ∈ ["f", "a", "i", "c"] && match c.toNat?, rot with
      | some c, some rot => qCol p c rot = s
      | _, _ => false

/-- `s` is a name the emitter gives. -/
def isName (s : String) : Bool := (varNo s).isSome || isCol s

/-- The operands of a seven-limb call, with the parenthesis that closes it. -/
def parseArgs : List String → Option (List QArg)
  | "mulmod" :: "(" :: a :: "," :: b :: "," :: "r" :: ")" :: rest =>
      if isName a && isName b then more (.prod a b) rest else none
  | a :: rest => if isName a then more (.nm a) rest else none
  | [] => none
where
  /-- What follows an operand: the end of the call, or a comma and more operands. -/
  more (a : QArg) : List String → Option (List QArg)
    | [")"] => some [a]
    | "," :: rest => (a :: ·) <$> parseArgs rest
    | _ => none

/-- **One step**, or `none` when the line has none of the forms. `cs` are the contract's constants,
    `tau` the names that may batch (`q_trash_tau` in the trash block). -/
def parseStep (cs : List (String × Nat)) (tau : List String) : List String → Option QStep
  | "let" :: x :: ":=" :: e => do
      guard (isName x)
      let s ← match e with
        | [v] => do return .const x (← number v) (if v = "0" then .dec else .hexMin)
        | ["mload", "(", p, ")"] => match number p with
            | some n => some (.load x n)
            | none => do return .load x (← cs.lookup p) (.name p)
        | ["addmod", "(", "0", ",", "sub", "(", "r", ",", a, ")", ",", "r", ")"] => some (.neg x a)
        | ["addmod", "(", "mulmod", "(", acc, ",", t, ",", "r", ")", ",", e, ",", "r", ")"] => do
            guard (t ∈ tau)
            return .fold x (if acc = "0" then none else some acc) t e
        | ["addmod", "(", a, ",", b, ",", "r", ")"] => some (.add x a b)
        | ["mulmod", "(", "mulmod", "(", a, ",", b, ",", "r", ")", ",", c, ",", "r", ")"] =>
            some (.mul x (.prod a b) c)
        | ["mulmod", "(", a, ",", b, ",", "r", ")"] => some (.mul x (.nm a) b)
        | ["q_pow5", "(", a, ")"] => some (.pow5 x a)
        | f :: "(" :: as => do
            guard (f ∈ ["q_limb7", "q_limb7_wide"])
            match ← parseArgs as with
            | [.nm a0, a1, a2, a3, a4, a5, a6] =>
                some (.limb7 (f = "q_limb7_wide") x a0 a1 a2 a3 a4 a5 a6)
            | _ => none
        | _ => none
      guard ((reads s).all isName)
      return s
  | _ => none
where
  /-- The names a step reads, except the batching challenge. -/
  reads : QStep → List String
    | .const .. | .load .. => []
    | .add _ a b => [a, b]
    | .mul _ (.nm a) b => [a, b]
    | .mul _ (.prod a b) c => [a, b, c]
    | .neg _ a | .pow5 _ a => [a]
    | .limb7 _ _ a0 .. => [a0]
    | .fold _ acc _ e => acc.toList ++ [e]

/-- An error at a line. -/
def errAt {α : Type} (what : String) : List Line → Except String α
  | (n, ts) :: _ => .error s!"line {n}: {what}, found `{" ".intercalate (ts.take 24)}`"
  | [] => .error s!"end of the lines: {what}"

/-- The lines after the first, whose tokens must be `ts`. -/
def expectLine (ts : List String) : List Line → Except String (List Line)
  | (n, us) :: ls => if us = ts then .ok ls else
      errAt s!"expected `{" ".intercalate ts}`" ((n, us) :: ls)
  | [] => errAt s!"expected `{" ".intercalate ts}`" []

/-- **Steps**, as many lines as have the form of one. The emitter numbers its temporaries in order
    (the seven-limb fusion leaves gaps): a number that does not increase is an error. -/
def parseSteps (cs : List (String × Nat)) (tau : List String) (last : Option Nat) :
    List Line → Except String (List QStep × List Line)
  | [] => .ok ([], [])
  | l :: ls => match parseStep cs tau l.2 with
      | none => .ok ([], l :: ls)
      | some s => do
          let last ← match varNo s.dst, last with
            | some n, some k => if k < n then pure (some n) else
                errAt "a temporary out of order" (l :: ls)
            | some n, none => pure (some n)
            | none, _ => pure last
          let (ss, rest) ← parseSteps cs tau last ls
          return (s :: ss, rest)

/-- A number equal to `n`, whatever its format; the comparison of the text checks the format. -/
def isNum (n : Nat) (s : String) : Bool := number s = some n

/-- An error at a line unless `b`. -/
def need (b : Bool) (what : String) (ls : List Line) : Except String Unit :=
  if b then .ok () else errAt what ls

/-- The multiplication of the main accumulator by `y`. -/
def parseAdvance (m : MainMap) : List Line → Except String (List Line)
  | (n, ["mstore", "(", a, ",", "mulmod", "(", "mload", "(", b, ")", ",", "y", ",", "r", ")",
      ")"]) :: rest =>
        if isNum m.numer a && isNum m.numer b then .ok rest
        else .error s!"line {n}: the main accumulator's address"
  | ls => errAt "one position of the batch" ls

/-- The bucket's fold, after its opening brace: the bucket and the gap. -/
def parseSelFold (m : MainMap) (ls : List Line) : Except String (QTarget × List Line) := do
  let (_, ["let", "q_selector_ptr", ":=", "add", "(", "SELECTOR_ACC_MPTR", ",", o, ")"]) :: ls' :=
      ls | errAt "a selector bucket" ls
  let some off := number o | errAt "an offset" ls
  need (off % 32 = 0) "a word offset" ls
  let ls ← expectLine ["let", "q_selector_acc", ":=", "mload", "(", "q_selector_ptr", ")"] ls'
  let (gap, ls) ← match ls with
    | (_, ["q_selector_acc", ":=", "mulmod", "(", "q_selector_acc", ",", "mload", "(", "add",
        "(", p, ",", g, ")", ")", ",", "r", ")"]) :: rest => do
          let some g := number g | errAt "the gap" ls
          need (isNum m.spow p && g % 32 = 0 && g ≠ 0) "the power of the gap" ls
          pure (g / 32, rest)
    | _ => pure (0, ls)
  let (_, ["mstore", "(", "q_selector_ptr", ",", "addmod", "(", "q_selector_acc", ",", "mload",
      "(", s, ")", ",", "r", ")", ")"]) :: rest := ls | errAt "the bucket's fold" ls
  need (isNum m.stack s) "the scratch address" ls
  return (.sel (off / 32) gap, ← expectLine ["}"] rest)

/-- **An identity**: its block, one position of the batch, then the fold into the main accumulator
    or into a bucket. The addresses must be those of `m`. -/
def parseIdent (cs : List (String × Nat)) (m : MainMap) (ls : List Line) :
    Except String (QIdent × List Line) := do
  let ls ← expectLine ["{"] ls
  let (steps, ls) ← parseSteps cs [] none ls
  let (_, ["mstore", "(", s, ",", res, ")"]) :: rest := ls
    | errAt "expected a step, or the store of the result" ls
  need (isNum m.stack s && isName res) "the store of the result" ls
  let ls ← expectLine ["}"] rest
  let ls ← parseAdvance m ls
  match ls with
  | (_, ["mstore", "(", a, ",", "addmod", "(", "mload", "(", b, ")", ",", "mload", "(", s, ")",
      ",", "r", ")", ")"]) :: rest => do
      need (isNum m.numer a && isNum m.numer b && isNum m.stack s) "the main fold" ls
      return ({ steps, res, target := .main }, rest)
  | _ => do
      let (target, ls) ← parseSelFold m (← expectLine ["{"] ls)
      return ({ steps, res, target }, ls)

/-- Identities, one after the other, to the end of the lines. -/
partial def parseIdents (cs : List (String × Nat)) (m : MainMap) (ls : List Line) :
    Except String (List QIdent) := do
  if ls.isEmpty then return []
  let (i, rest) ← parseIdent cs m ls
  return i :: (← parseIdents cs m rest)

/-- **A trash argument's block**, brace to brace. -/
def parseTrash (cs : List (String × Nat)) (m : MainMap) (ls : List Line) :
    Except String (QTrash × List Line) := do
  let ls ← expectLine ["{"] ls
  let (ss, ls) ← parseSteps cs ["q_trash_tau"] none ls
  let (_, ["let", "q_trash_one_minus_selector", ":=", "addmod", "(", "1", ",", "sub", "(", "r",
      ",", sel, ")", ",", "r", ")"]) :: ls' := ls | errAt "expected a step, or the selector" ls
  let (_, ["let", "q_trash_scaled", ":=", "mulmod", "(", "q_trash_one_minus_selector", ",",
      "mload", "(", p, ")", ",", "r", ")"]) :: ls := ls' | errAt "the trash evaluation" ls'
  let some ev := number p | errAt "the trash evaluation" ls'
  let (_, ["let", "q_trash_eval", ":=", "addmod", "(", comp, ",", "sub", "(", "r", ",",
      "q_trash_scaled", ")", ",", "r", ")"]) :: ls' := ls | errAt "the trash identity" ls
  need (isName sel && isName comp) "the names of the trash identity" ls
  let ls ← parseAdvance m ls'
  let (_, ["mstore", "(", a, ",", "addmod", "(", "mload", "(", b, ")", ",", "q_trash_eval", ",",
      "r", ")", ")"]) :: ls' := ls | errAt "the main fold" ls
  need (isNum m.numer a && isNum m.numer b) "the main fold" ls
  let ls ← expectLine ["}"] ls'
  return ({ steps := ss, comp, sel, evalP := ev }, ls)

/-! ### The three places -/

/-- Something read, and the lines it was read from. -/
structure Found (α : Type) where
  /-- The first line. -/
  first : Nat
  /-- The last line. -/
  last : Nat
  /-- What was read. -/
  val : α

/-- The number of the first line with this text, spaces around it ignored. -/
def lineWith (src : Array String) (s : String) : Option Nat :=
  (src.findIdx? fun l => l.trimAscii.toString = s).map (· + 1)

/-- **The inline identities**: from the blank line before their comment to the last line before the
    blank line that ends them. `none` when the contract has no inline identity. -/
def findInline (cs : List (String × Nat)) (m : MainMap) (src : Array String) :
    Except String (Option (Found (List QIdent))) := do
  let some a := lineWith src "// Direct inline prefix. These identities are generated as Yul"
    | return none
  -- entry `b` is the first empty line after the comment's three lines, so line `b` is the last one
  let some b := (List.range src.size).find? fun i => a + 2 ≤ i && src.getD i "" = ""
    | .error "no end of the inline identities"
  let is ← parseIdents cs m (linesOf src (a + 3) b)
  return if is.isEmpty then none else some ⟨a - 1, b, is⟩

/-- **The native identities**: the cases of the switch on `q_native_idx`, each without its `case`
    line and its closing brace. -/
partial def findNative (cs : List (String × Nat)) (m : MainMap) (src : Array String) :
    Except String (Option (List (Found QIdent))) := do
  let some a := lineWith src "switch q_native_idx" | return none
  let rec go (k : Nat) (ls : List Line) : Except String (List (Found QIdent)) := do
    match ls with
    | (_, ["default", "{", "revert", "(", "0", ",", "0", ")", "}"]) :: _ => return []
    | _ => do
        let ls ← expectLine ["case", toString k, "{"] ls
        let (i, rest) ← parseIdent cs m ls
        let some (first, _) := ls.head? | .error "an empty case"
        let some (last, _) := rest.head? | .error "an open case"
        return ⟨first, last - 1, i⟩ :: (← go (k + 1) (← expectLine ["}"] rest))
  return some (← go 0 (linesOf src (a + 1) src.size))

/-- **The trash block**, brace to brace. -/
partial def findTrash (cs : List (String × Nat)) (m : MainMap) (src : Array String) :
    Except String (Option (Found (List QTrash))) := do
  let some a := lineWith src "let q_trash_tau := mload(TRASH_CHALLENGE_MPTR)" | return none
  let rec go (ls : List Line) : Except String (List QTrash × Nat) := do
    match ls with
    | (n, ["}"]) :: _ => return ([], n)
    | _ => do
        let (t, rest) ← parseTrash cs m ls
        let (ts, n) ← go rest
        return (t :: ts, n)
  let _ ← expectLine ["{"] (linesOf src (a - 1) (a - 1))
  let (ts, b) ← go (linesOf src (a + 1) src.size)
  return some ⟨a - 1, b, ts⟩

/-! ### The memory map -/

/-- The first line that begins with the tokens `pre`: what follows them. -/
def after (src : Array String) (pre : List String) : Option (List String) :=
  src.findSome? fun l =>
    let l := l.trimAscii.toString
    if l.startsWith (pre.headD "") then
      let ts := tokens l
      if ts.take pre.length = pre then some (ts.drop pre.length) else none
    else none

/-- **The memory map of a verifier**: the named constants, the accumulator's address in the
    prologue, the bucket loop's bound, the power loop's base and bound, `q_sp`'s start. A contract
    without selectors has no bucket and no power. The external evaluator keeps its trace scratch
    below the key, so its generated memory is taken to end one word after the stack's base: no
    identity uses more. -/
def mapOf (cs : List (String × Nat)) (src : Array String) : Except String MainMap := do
  let con := fun n => match cs.lookup n with
    | some v => Except.ok v
    | none => .error s!"no constant {n}"
  let some prog := lineWith src "// Initialize A = 0 before scanning the identity stream."
    | .error "no start of the accumulator"
  let numer ← match tokens (src.getD prog "") with
    | ["mstore", "(", a, ",", "0", ")"] => match number a with
        | some a => pure a
        | none => .error "the accumulator's address"
    | _ => .error "the accumulator's start"
  let stack ← match (after src ["let", "q_sp", ":="]).bind fun ts => ts.head? >>= number with
    | some s => pure s
    | none => .error "no stack base"
  -- the bound in `for { let x := k } lt(x, bound) { … }`; 0 when the contract has no such loop
  let bound := fun x => ((after src ["for", "{", "let", x, ":="]).bind fun
    | _ :: "}" :: "lt" :: "(" :: _ :: "," :: b :: _ => number b
    | _ => none).getD 0
  let spow := (src.findSome? fun l =>
    if !(l.trimAscii.toString.startsWith "mstore(add(") then none else match tokens l with
      | ["mstore", "(", "add", "(", p, ",", "shl", "(", "5", ",", "q_y_power_i", ")", ")", ",",
          "q_y_power", ")"] => number p
      | _ => none).getD numer
  return { low := (cs.lookup "TRANSCRIPT_MPTR").getD 0x80
           frame := (cs.lookup "TRANSCRIPT_MPTR").getD 0x80
           vk := ← con "VK_MPTR", dataBase := ← con "CHALLENGE_MPTR"
           sel := ← con "SELECTOR_ACC_MPTR", nsel := bound "q_sel_zero_off" / 32
           numer, spow, npow := bound "q_y_power_i", stack
           top := max (← con "TRACE_U256_MPTR") (stack + 32) }

/-! ### Printing generated lines -/

/-- **The text of generated lines at indentation `ind`.** The template puts every line of a
    generated block at the same indentation, those inside braces too (`{%- for line in code_block %}
    {{ line }}`). The printer (`Midfall.Gen.Print`) indents what is inside braces and has no
    decoration for this layout; this function does what the template's loop does, on the printer's
    lines. -/
def flatText (ind : Nat) (cs : List PCode) : String :=
  "\n".intercalate <| (linesL ind (toCstL cs)).map fun l =>
    if l.isEmpty then l else sp ind ++ unindent l

/-- Puts `bodies[k]` after the line `case k {` of a printed text (for the arm whose bodies are
    generated lines). The lines `case k {` are those of the switch printed with empty bodies. -/
def spliceCases (text : String) (bodies : List String) : String :=
  "\n".intercalate <| (text.splitOn "\n").flatMap fun l =>
    match (List.range bodies.length).find? fun k => unindent l = s!"case {k} \{" with
    | some k => [l, bodies.getD k ""]
    | none => [l]

/-! ### Checking generated lines -/

/-- The layout of a memory map, without a read-only region (no step reads the key), or `none` when
    a region ends above `2^32`. -/
def stepLayout (m : MainMap) : Option Layout :=
  if h : m.table.all (fun p => decide (p.2.base + 32 * p.2.words < 2 ^ 32)) = true then
    some (Layout.ofRegions m.table none h) else none

/-- **The state in which the identities run.** `names` are the names in scope besides those of the
    main block, `known` the values known besides `r`'s. Meaningful: the words of `data` and the
    payload, the main accumulator, the buckets, the powers of `y` from the first on. Not
    meaningful: power 0, which the contract never writes, the scratch, the stack. -/
def stepStart (m : MainMap) (L : Layout) (names : List String) (known : List (String × Nat) := []) :
    SState :=
  { ns := names ++ ["success", "r", "vk", "shell_selector"]
    K := known.map (fun p => (p.1, BitVec.ofNat 256 p.2)) ++ [("r", BitVec.ofNat 256 frMod)]
    D := (((((DSet.all.kill m.low m.vk).kill m.sel m.top).write L "numer" 0 1).write L "sel" 0
      m.nsel).write L "spow" 1 (m.npow - 1))
    clean := true
    flags := [] }

/-- The names the quotient block declares before the inline identities, innermost first. -/
def prologueNames : List String := ["q_program_mptr", "q_const_mptr", "y"]

/-- The names in scope after the interpreter's registers, innermost first. -/
def registerNames : List String := ["q_has_top", "q_top", "q_sp", "q_end", "q_pc"] ++ prologueNames

end Midfall.StepsTest
