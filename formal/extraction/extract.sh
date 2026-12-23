#!/bin/zsh
# extract.sh WORK [OUT]: translates the patched verifier in WORK (made by apply.sh) into Lean.
#
#   1. Charon reads the crate `midnight-proofs` of WORK/rust with the features of the corpus
#      helper and Nightfall (`truncated-challenges`, `keccak-transcript`, the default
#      `committed-instances`) and writes WORK/Extracted.llbc. It starts from the verifier's four
#      parts and follows what they call:
#        * `prepare_owned`, the pinned body of `prepare` on owned columns (patch 03);
#        * the KZG scheme's `multi_prepare`, the opening argument;
#        * the transcript's `init_from_bytes`, `read`, `common`, `squeeze_challenge` and
#          `assert_empty` (`CircuitTranscript`), which `prepare_owned` reaches only through its
#          `Transcript` bound;
#        * `DualMSM`'s `Guard::verify`, the pairing check (patch 05).
#   2. Aeneas translates that file into Lean in OUT (default WORK/lean): `Types.lean`,
#      `Funs.lean`, and the templates `TypesExternal_Template.lean` and
#      `FunsExternal_Template.lean`, which declare as axioms what Aeneas has no model of. The
#      file is named `Extracted.llbc` so that the modules are `Extracted.*`.
#   3. It prints the number of errors and of `sorry`, and the axioms of the templates, and
#      fails if there is any error or `sorry`.
#
# Opaque to Charon (their bodies are not translated, only their signatures):
#   * `crate::circuit` and `crate::dev`: the prover's layouter and the cost model. The verifier
#     reaches them only through trait bounds.
#   * every `Debug` impl: Aeneas refuses the formatter's borrows, and no verifier result
#     depends on a `Debug` impl.
#   * `poly::kzg::msm::msm_specific`, the multi-scalar multiplication: its body is the curve
#     crate's code, which Charon does not read; a model (a sum) in Lean (EXTRACTION-PLAN §4).
#   * `poly::kzg::pi_label`, which builds the label `"π"`: Aeneas refuses non-ASCII text
#     ("non-ASCII chars … unsupported"); its model is `Custom "π"` (patch 05, K8).
#
# Tools: formal/.toolchain/aeneas-6aaefc2 (Aeneas nightly-2026.12.23-6aaefc2 with Charon 0.1.343)
# and its Rust, formal/.toolchain/rustup-charon (nightly-2026-11-25). See README.md.
set -e
W=${1:?usage: extract.sh WORK [OUT]}
W=${W:A}
OUT=${2:-$W/lean}
OUT=${OUT:A}
HERE=${0:A:h}
T=$HERE/../.toolchain
A=$T/aeneas-6aaefc2
[ -x $A/charon ] && [ -x $A/aeneas ] || { echo "no Aeneas in $A (see README.md)"; exit 2; }

export RUSTUP_HOME=$T/rustup-charon CARGO_HOME=$T/cargo-home CARGO_NET_OFFLINE=true
export CARGO_TARGET_DIR=$W/target-charon
cd $W/rust/proofs
$A/charon cargo --preset=aeneas \
  --start-from crate::plonk::verifier::prepare_owned \
  --start-from '{impl crate::poly::commitment::PolynomialCommitmentScheme for crate::poly::kzg::KZGCommitmentScheme<_>}::multi_prepare' \
  --start-from '{impl crate::transcript::Transcript for crate::transcript::CircuitTranscript<_>}::init_from_bytes' \
  --start-from '{impl crate::transcript::Transcript for crate::transcript::CircuitTranscript<_>}::read' \
  --start-from '{impl crate::transcript::Transcript for crate::transcript::CircuitTranscript<_>}::common' \
  --start-from '{impl crate::transcript::Transcript for crate::transcript::CircuitTranscript<_>}::squeeze_challenge' \
  --start-from '{impl crate::transcript::Transcript for crate::transcript::CircuitTranscript<_>}::assert_empty' \
  --start-from '{impl crate::poly::commitment::Guard for crate::poly::kzg::msm::DualMSM<_>}::verify' \
  --opaque crate::circuit --opaque crate::dev --opaque '{impl core::fmt::Debug for _}' \
  --opaque crate::poly::kzg::msm::msm_specific --opaque crate::poly::kzg::pi_label \
  --dest-file $W/Extracted.llbc -- --offline --features truncated-challenges,keccak-transcript --lib \
  > $W/charon.log 2>&1 || { echo "Charon failed: see $W/charon.log"; grep -E '^error' $W/charon.log | head -5; exit 1; }

rm -rf "${OUT:?}"
$A/aeneas -backend lean -no-progress-bar -namespace Extracted -split-files -dest $OUT $W/Extracted.llbc 2>&1 \
  | sed 's/\x1b\[[0-9;]*m//g' > $W/aeneas.log
errors=$(grep -c '^\[Error\]' $W/aeneas.log || true)
sorries=$(cat $OUT/*.lean | grep -c 'sorry' || true)
echo "Aeneas: $errors errors, $sorries sorry (log: $W/aeneas.log, Lean: $OUT)"
echo "Axioms:"
grep -h '^axiom' $OUT/*_Template.lean | awk '{print "  " $2}'
[ "$errors" = 0 ] && [ "$sorries" = 0 ]
