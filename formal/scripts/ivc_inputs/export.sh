#!/usr/bin/env bash
# Produce fresh native F2 inputs in a new directory. Public test setup only.
set -euo pipefail
if [ "$#" -ne 1 ]; then
  echo 'usage: export.sh NEW-DIRECTORY' >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
rev=e4a2f045556218f24848a935c125a9a2f1d714df
work=$(mktemp -d "${TMPDIR:-/tmp}/midfall-f2.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir -- "$1"
export IVC_OUTPUT_DIR
IVC_OUTPUT_DIR=$(cd "$1" && pwd)
git -C "$root" archive "$rev" Cargo.toml LICENSE third_party curves proofs zkir circuits zk_stdlib aggregation |
  tar -xf - -C "$work"
python3 "$here/make.py" "$work"
cp "$here/test-srs.lock" "$work/Cargo.lock"
cd "$work"
export RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-4}
export RUST_MIN_STACK=${RUST_MIN_STACK:-33554432}
cargo test --locked --release -p halo2_solidity_verifier \
  --features evm,truncated-challenges,in-circuit-fewer-point-sets \
  --test ivc_source_inputs -- source_inputs --exact --nocapture 2>&1 | tee "$work/native.log"
python3 "$here/check.py" "$IVC_OUTPUT_DIR" --record "$work/native.log"
