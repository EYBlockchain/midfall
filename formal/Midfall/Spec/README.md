# `Midfall/Spec`: the objects the statements speak of, and the named assumptions

Definitions only, plus sanity lemmas. The statements themselves are in `Midfall/Statements.lean`,
which is the place to start. Design: `docs/SPEC.md` §2, §9.1, §12.

| File | Contents |
| --- | --- |
| `Input.lean` | What the generator reads (`GenInput`, render options with the layout mode `pin`/`raised`, configuration, SRS) and what its bytes mean (`Decodes`) |
| `Shell.lean` | What it returns (`Artifacts`); the Solidity shell model, the layout guard, a call and its start state, `Linked`; the contract's two verdicts (`Contract.Accepts`, `Contract.AcceptsDespiteFailures`) |
| `Verdict.lean` | The generated code's meaning read as a verdict (`Meaning.Accepts`), from the state the shell hands to the generated code |
| `Precompiles.lean` | `HonestPrecompiles`: the precompile function is the byte-level EIP-2537/EIP-198 model of `Externals.lean` |
| `Setting.lean` | `Setting`: the groups, formats, key and setup that a statement is about; `Setting.Faithful`: **the six assumptions about the world**, in one list; the three events and Rust's verdict in a setting |
| `Supported.lean` | `Supported`: the inputs on which the generator must succeed, 24 conditions, each with its reason, and the named bounds; one condition, `compiler`, runs the generator |
| `Quotient.lean` | `QuotientReadable`: the conditions of `Supported` on the polynomials of the quotient, readable on the expressions |
| `Schedule.lean` | The opening queries of a key, its number of point sets, and the conditions `PointSetsFixed` and `CountsAgree` |
| `Accumulator.lean` | `AccSupported`: the accumulator encodings of version 1 |
| `Text.lean` | The trusted reader of the two printed texts (`readVerifier`, `readKey`), the tokens a Yul tree is written with (`tokensOf`), and `Printed`, what they say together |
| `Exclusions.lean` | `Excluded`: the three events on which the contract and the Rust verifier are known to disagree |
| `Externals.lean` | The byte-level model of the precompiles the verifier calls |
| `Assumptions/` | Named assumptions: `Eip2537.Holds`, the G1 codec laws, the pairing, the moduli |

Reading order: `Input`, `Setting`, `Shell`, `Text`, `Verdict`, `Precompiles`, `Exclusions`, `Supported` (with
`Quotient` and `Schedule`), then
`Externals` and `Assumptions/` as needed.
