import Midfall.Ir.Blocks.Quotient.Records

/-!
# Midfall.Ir.Blocks.Quotient.Dispatch: the interpreter's switch and loop

## Purpose
The quotient interpreter's loop: one iteration fetches the opcode, advances the cursor and
switches on the opcode over the arms of the opcodes the program uses, and the `default` that
reverts. An iteration is annotated from the abstract state (`QAbs`) and the instruction; the text
does not depend on them, so every iteration erases to the same Yul (the check compares them).
Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `qOpsAll`, `qOps`: the opcodes in the order their arms are printed; those a program uses.
* `qPre`, `limbTrivia`, `qFmt`: the comment lines before each case.
* `qArmPC`: the arm of an opcode; `foldArgs`: the operands of a `fold_selector`.
* `fetchPC`: the opcode fetch.
* `iterPC`: one iteration.
* `qLoopPC`: the loop, one iteration per instruction of the program.

The loop prints (indented by 16)

```
for { } lt(q_pc, q_end) { } {
    // (four comment lines)
    let q_op := byte(0, mload(q_pc))
    q_pc := add(q_pc, 1)

    switch q_op
    // VM 0x05 PUSH_MEM_U16 (bytes): next two bytes are a short memory pointer.
    case 0x05 {
```

The cases are in the template's order (`qOpsAll`), not in the order of the opcodes. As the
template (`op_usage`), the builder prints only the arms the program uses: the deployed program's
eleven, for example. The comment about limbs stands before the first limb arm printed.

## Main statements
* `op_mem_all`, `op_mem`: every instruction's opcode has an arm; it is printed when the program has
  the instruction.
* `selSw_op`: the switch selects the instruction's arm.
* `iterPC_toACode`, `qLoopPC_toACode`: the iteration and the loop, decorations dropped (`rfl`).

## Proof strategy
`rfl`; `selSw_op`: the first case whose key is the opcode exists, and its arm is the opcode's.

## Assumptions
None. The generated bodies of the native arms are the parameter `nb`.

## References
SPEC §7.1, §9 ("Text"); PLAN §3 decisions 47 and 65; template `QuotientNumeratorBlock.yul` lines
343–351 (loop head, fetch), 753–768 and 888 (the comment before the limb arms), 1182–1186
(default); deployed contract lines 1608–2480.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

/-- **The opcodes the interpreter can have an arm for, in the order the arms are printed.** -/
def qOpsAll : List Nat :=
  [0x05, 0x06, 0x07, 0x08, 0x09, 0x0c, 0x0d, 0x10, 0x11, 0x13, 0x14, 0x15, 0x1c, 0x21, 0x19, 0x1f,
    0x1b, 0x0b]

/-- **The arms printed for a program**: the opcodes it uses, in the printed order (the template's
    `op_usage`). -/
def qOps (prog : List QInstr) : List Nat := qOpsAll.filter fun o => prog.any (·.op == o)

/-- The comment about limbs, before the first limb arm that is printed (template 753–768). -/
def limbTrivia : List Trivia :=
  [c' "Limb-aware opcodes are opt-in compact forms for",
   c' "structurally recognized non-SHA foreign-field shapes.",
   c' "Coefficients are indexes into q_const_mptr, which is",
   c' "generated from VK/program data, never from proof",
   c' "calldata.",
   c' "",
   c' "Rust source shape:",
   c' "  proofs/src/plonk/mod.rs::partially_evaluate_identities",
   c' "  circuits/src/field/foreign/util.rs::{sum_exprs,pair_wise_prod}",
   c' "  circuits/src/field/foreign/params.rs::{base_powers,double_base_powers}",
   c' "",
   c' "\"Foreign field\" means the circuit represents elements",
   c' "modulo another modulus m as 7 limbs in base",
   c' "2^LOG2_BASE. The verifier does not switch fields; it",
   c' "evaluates the lowered identity over BLS12-381 Fr, using",
   c' "Fr coefficients equal to base^i mod m or base^(i+j) mod m."]

/-- The comment lines before the arm of an opcode, and before the default (any other number). -/
def qPre : Nat → List Trivia
  | 0x05 => [c' "VM 0x05 PUSH_MEM_U16 (bytes): next two bytes are a short memory pointer."]
  | 0x06 => [c' "VM 0x06 ADD: pop one spilled stack word and add it to q_top."]
  | 0x07 => [c' "VM 0x07 MUL: pop one spilled stack word and multiply it by q_top."]
  | 0x08 => [c' "VM 0x08 NEG: replace q_top with its Fr negation."]
  | 0x09 => [c' "VM 0x09 PUSH_CONST_U8 (bytes): next byte is a constant-table slot."]
  | 0x0c => [c' "VM 0x0c ADD_CONST_U8: add a small constant-table slot into q_top."]
  | 0x0d => [c' "VM 0x0d MUL_CONST_U8: multiply q_top by a small constant-table slot."]
  | 0x10 => [c' "VM 0x10 ADD_MEM_U16: add a short memory load into q_top."]
  | 0x11 => [c' "VM 0x11 MUL_MEM_U16: multiply q_top by a short memory load."]
  | 0x13 => [c' "VM 0x13 ADD_MUL_CONST_U8_MEM_U16: fused q_top += mem * const."]
  | 0x14 => [c' "VM 0x14 ADD_MUL_MEM_MEM: fused q_top += lhs * rhs."]
  | 0x15 => [c' "VM 0x15 RUN_ADD_MUL_MEM_MEM_CONST_U8: byte-only loop over fused 0x12 payloads."]
  | 0x1c => [c' "VM 0x1c LIN7: byte-only 7-term foreign-field linear form."]
  | 0x21 => [c' <| "VM 0x21 MODARITH7: byte-only fused affine 7-limb " ++
      "foreign-field/ECC identity."]
  | 0x19 => [c' "Native permutation callback. It evaluates the",
      c' "permutation identities from permutation.rs at this exact",
      c' "VM position, preserving the Rust identity order while",
      c' "avoiding a large interpreted product loop.",
      c' "VM 0x19 NATIVE_PERMUTATION: marker for the generated permutation callback."]
  | 0x1f => [c' "Native lookup callback. This whole-family opcode",
      c' "evaluates the LogUp boundary, helper-chunk, and",
      c' "accumulator identities at this VM position, preserving",
      c' "the Rust y-batch order while avoiding many interpreted",
      c' "product-loop opcodes.",
      c' "VM 0x1f NATIVE_LOOKUP: marker for the generated LogUp lookup callback."]
  | 0x1b => [c' "Native callbacks are generated only for the heaviest",
      c' "recognized Midfall gate identities. All other gate and",
      c' "non-native identity arithmetic remains in",
      c' "the compact q_program VM above, preserving the Rust",
      c' "`partially_evaluate_identities` order.",
      c' "VM 0x1b NATIVE_IDENTITY: marker for generated heavy-gate callbacks."]
  | 0x0b => [c' "VM 0x0b FOLD_SELECTOR: consume q_top into one simple-selector bucket."]
  | _ => [c' "Invalid generated bytecode should fail closed. 0x1a intentionally lands here."]

/-- The opcodes whose arm stands under the comment about limbs. -/
def isLimb (o : Nat) : Bool := o == 0x1c || o == 0x21

/-- How the cases are written, for the arms `ops`: the comment lines before each, and before the
    default (index `ops.length`). -/
def qFmt (ops : List Nat) (j : Nat) : CaseFmt where
  pre := (if isLimb (ops.getD j 0) && !(ops.take j).any isLimb then limbTrivia else []) ++
    qPre (ops.getD j 0)

/-- Every instruction's opcode has an arm. -/
theorem op_mem_all (i : QInstr) : i.op ∈ qOpsAll := by
  cases i with
  | native n => cases n <;> simp [QInstr.op, NK.op, qOpsAll]
  | _ => simp [QInstr.op, qOpsAll]

/-- **The arm of every instruction of the program is printed.** -/
theorem op_mem {prog : List QInstr} {i : QInstr} (h : i ∈ prog) : i.op ∈ qOps prog :=
  List.mem_filter.mpr ⟨op_mem_all i, List.any_eq_true.mpr ⟨i, h, by simp⟩⟩

/-- An opcode is one byte. -/
theorem op_lt (i : QInstr) : i.op < 256 := by
  have h : ∀ o ∈ qOpsAll, o < 256 := by decide
  exact h _ (op_mem_all i)

/-- **The switch selects the instruction's arm**: when the opcodes `ops` (one byte each) contain
    `o`, the first case whose key is `o` is that of `o`. -/
theorem selSw_op {ops : List Nat} (hops : ∀ x ∈ ops, x < 256) {o : Nat} (ho : o ∈ ops) :
    ops.getD (selSw ops.length (ops.getD · 0) (BitVec.ofNat 256 o)) 0 = o := by
  -- Strategy: some index has the key `o`, so the search succeeds; what it finds has that key, and
  -- words below 256 are equal only when the numbers are.
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
  have e : ∀ k (hk : k < ops.length), ops.getD k 0 = ops[k] := fun k hk => by
    simp [List.getD_eq_getElem?_getD, hk]
  cases hf : (List.range ops.length).find? fun k =>
      decide (BitVec.ofNat 256 (ops.getD k 0) = BitVec.ofNat 256 ops[j]) with
  | none =>
      have := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
      exact absurd (by rw [e j hj]; exact decide_eq_true rfl) this
  | some k =>
      have hk : k < ops.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have h := List.find?_some hf
      simp only [selSw, hf, Option.getD_some]
      simp only [e k hk, decide_eq_true_eq] at h ⊢
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (hops _ (List.getElem_mem hk))
        (by decide : 256 < 2 ^ 256)), Nat.mod_eq_of_lt (Nat.lt_trans
        (hops _ (List.getElem_mem hj)) (by decide : 256 < 2 ^ 256))] using this

/-- The printed opcodes are one byte each. -/
theorem qOps_lt (prog : List QInstr) : ∀ x ∈ qOps prog, x < 256 := by
  have h : ∀ o ∈ qOpsAll, o < 256 := by decide
  exact fun x hx => h x (List.mem_filter.mp hx).1

/-- The bucket and the power of a `fold_selector` (0 for any other instruction). -/
def foldArgs : QInstr → Nat × Nat
  | .foldSelector idx gap => (idx, gap)
  | _ => (0, 0)

section
variable (cfg : QCfg) (len : Nat) (ro : Rom) (nb : NK → List PCode) (ops : List Nat)

/-- **The arm of an opcode**, in an iteration at abstract state `a`, instruction `i`: the arm of
    `i`'s opcode is annotated from `i`, the others carry default annotations (they are never
    checked). Any number that is no opcode gives the `default`, which reverts. -/
def qArmPC (a : QAbs) (i : QInstr) : Nat → List PCode
  | 0x05 => pushMemU16PC cfg len a.depth (match i with | .pushMem p => p | _ => 0)
  | 0x06 => popPC .addmod [c' "The safety validator guarantees a spilled operand",
      c' "exists before ADD. q_top is the right operand."] a.depth
  | 0x07 => popPC .mulmod [c' "Same stack contract as ADD, with multiplication",
      c' "reduced directly modulo Fr."] a.depth
  | 0x08 => negPC
  | 0x09 => pushConstU8PC cfg a.depth (match i with | .pushConstU8 c => c | _ => 0)
  | 0x0c => constU8PC cfg .addmod [c' "Accumulator opcode: mutates q_top in place instead",
      c' "of pushing a new stack value."] (match i with | .addConstU8 c => c | _ => 0)
  | 0x0d => constU8PC cfg .mulmod [c' "One-byte constant-index multiply, used by short",
      c' "affine chains after an initial PUSH."] (match i with | .mulConstU8 c => c | _ => 0)
  | 0x10 => memU16PC cfg len .addmod [c' "Operand layout: u16 pointer. The pointed word is an",
      c' "already range-checked Fr scalar in verifier memory."]
      (match i with | .addMemU16 p => p | _ => 0)
  | 0x11 => memU16PC cfg len .mulmod [c' "In-place multiply by a planned memory word."]
      (match i with | .mulMemU16 p => p | _ => 0)
  | 0x13 => addConstMemPC cfg len ro (a.off + 1)
      (match i with | .addConstMem p c => (p, c) | _ => (0, 0))
  | 0x14 => addProdPC cfg len ro (a.off + 1)
      (match i with | .addProd p q => (p, q) | _ => (0, 0))
  | 0x15 => runPC cfg len ro (a.off + 1) (match i with | .runProdConst ts => ts | _ => [])
  | 0x1c => lin7PC cfg len ro (a.off + 1) a.depth (match i with | .lin7 ts => ts | _ => [])
  | 0x21 => modarith7PC cfg len ro a.off a.depth
      (match i with | .modarith7 m => m | _ => ⟨none, none, [], [], [], [], []⟩)
  | 0x19 => nativePermPC cfg len (nb .perm)
  | 0x1f => nativeLookupPC cfg len (nb .lookup)
  | 0x1b => nativeIdentPC cfg len nb (match i with | .native (.ident k) => k | _ => 0)
  | 0x0b => foldSelectorPC cfg len (foldArgs i).1 (foldArgs i).2
  | _ => [.revert0]

/-- **The opcode fetch**: the byte at the cursor, then the cursor advanced by one. -/
def fetchPC (op : Nat) : List PCode :=
  [.pre [c' "The bytecode table is byte-addressed, but EVM memory",
         c' "loads whole words. `byte(0, mload(q_pc))` extracts the",
         c' "opcode at the current byte cursor; each case advances",
         c' "q_pc by exactly its operand width."]
     (.letE "q_op" (.rom .byte0 (pv "q_pc") op)),
   advPC 1]

/-- **One iteration** at abstract state `a`, instruction `i`, with the arms of the opcodes `ops`:
    the fetch, then the switch, whose case `j` is the arm of `ops[j]`. -/
def iterPC (a : QAbs) (i : QInstr) : List PCode :=
  fetchPC i.op ++
  [.pre [.blank] (.switch (pv "q_op") ops.length (ops.getD · 0)
    (fun j => qArmPC cfg len ro nb a i (ops.getD j 0)) (qFmt ops))]

/-- An iteration, decorations dropped. -/
theorem iterPC_toACode (a : QAbs) (i : QInstr) : toACodeL (iterPC cfg len ro nb ops a i) =
    [.letE "q_op" (.rom .byte0 (av "q_pc") i.op), .assign "q_pc" (aadd (av "q_pc") (al 1)),
     .switch (av "q_op") ops.length (ops.getD · 0)
       (fun j => toACodeL (qArmPC cfg len ro nb a i (ops.getD j 0)))] := rfl

end

/-- **The interpreter loop**: `for { } lt(q_pc, q_end) { } { … }`, one iteration per instruction,
    iteration `j` annotated by the abstract state before instruction `j`; the arms are those of the
    opcodes the program uses. -/
def qLoopPC (cfg : QCfg) (prog : List QInstr) (nb : NK → List PCode) : PCode :=
  let len := (encodeProg prog).length
  let ro := qRom cfg prog
  let ops := qOps prog
  .forN prog.length [] (.op2 .lt (pv "q_pc") (pv "q_end")) (fun _ => [])
    (fun j => iterPC cfg len ro nb ops (absAt prog j) (prog.getD j .neg)) .lineSp

/-- **The loop, decorations dropped.** -/
theorem qLoopPC_toACode (cfg : QCfg) (prog : List QInstr) (nb : NK → List PCode) :
    (qLoopPC cfg prog nb).toACode =
      .forN prog.length [] (.op2 .lt (av "q_pc") (av "q_end")) (fun _ => [])
        (fun j => toACodeL (iterPC cfg (encodeProg prog).length (qRom cfg prog) nb (qOps prog)
          (absAt prog j) (prog.getD j .neg))) := rfl

end Midfall.Ir.Qvm
