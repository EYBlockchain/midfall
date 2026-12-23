#!/bin/zsh
# run.sh TREE WORK [KEY...]: stage 4 of docs/EXTRACTION-PLAN.md, the Rust test of the patches.
#
# The program of this folder is the corpus helper (corpus/pin-outputs/helper) with one mode more,
# `recheck KEY_DIR CALLS_JSON` (src/recheck.rs says what it does and lists every change to the
# helper). It computes Rust's `proof` verdict of every recorded call of corpus/plain-proofs and
# corpus/accumulator-proofs again and compares it with the recorded one.
#
# This script builds the program against the Rust workspace TREE and runs it on every key (or on
# the KEYs given, by name, e.g. `poseidon`):
#
#   TREE = a copy of the pin 33281c58 (git archive of the workspace, with
#          corpus/pin-outputs/Cargo.lock.pin-workspace as its Cargo.lock): the control, which must
#          reproduce every recorded verdict;
#   TREE = WORK2/rust of `apply.sh WORK2`: the patched copy, which must give the same verdicts.
#
# WORK gets the crate (WORK/crate: Cargo.toml from Cargo.toml.txt with PIN_TREE := TREE,
# Cargo.lock from Cargo.lock.txt, src), its own target folder (WORK/target) and one output per key
# (WORK/out/KEY.txt, one line per call, then the summary; WORK/out/KEY.err, stderr). Use one WORK
# per TREE. The script prints each key's summary and a total, and exits with 0 only if every
# verdict and every key is the recorded one.
#
# The build: Rust 1.90.0 (the pin's), `--release --locked --offline`, the crates of
# .toolchain/cargo-home, at most JOBS (default 4) jobs; the features are the helper's default,
# Nightfall's build. The real crates are not changed: TREE is only read.
set -e
D=${0:A:h}; F=${D:h:h}
TREE=${1:?usage: run.sh TREE WORK [KEY...]}; W=${2:?usage: run.sh TREE WORK [KEY...]}; shift 2
TREE=${TREE:A}; mkdir -p $W; W=${W:A}
[ -d $TREE/proofs/src/plonk ] || { echo "$TREE is not the Rust workspace of the pin"; exit 1; }

# the crate; a file is written only when it changes, so that cargo rebuilds nothing for nothing
C=$W/crate; mkdir -p $C
sed "s|PIN_TREE|$TREE|g" $D/Cargo.toml.txt > $W/Cargo.toml.new
cmp -s $W/Cargo.toml.new $C/Cargo.toml || cp $W/Cargo.toml.new $C/Cargo.toml; rm $W/Cargo.toml.new
cmp -s $D/Cargo.lock.txt $C/Cargo.lock || cp $D/Cargo.lock.txt $C/Cargo.lock
rsync -a --delete $D/src/ $C/src/

export CARGO_HOME=$F/.toolchain/cargo-home CARGO_TARGET_DIR=$W/target CARGO_NET_OFFLINE=true
(cd $C && cargo +1.90.0 build --release --locked --offline -j ${JOBS:-4})
B=$W/target/release/extraction-rusttest

(( $# )) || set -- $F/corpus/plain-proofs/*.json(:t:r) $F/corpus/accumulator-proofs/*.json(:t:r)
mkdir -p $W/out
failed=()
for k in $@; do
  j=$F/corpus/plain-proofs/$k.json; [ -e $j ] || j=$F/corpus/accumulator-proofs/$k.json
  [ -e $j ] || { echo "no recorded calls for $k"; failed+=($k); continue }
  t=$SECONDS
  $B recheck $F/corpus/pin-outputs/$k $j > $W/out/$k.txt 2> $W/out/$k.err || failed+=($k)
  echo "$(tail -1 $W/out/$k.txt) ($((SECONDS - t)) s)"
done
cat $W/out/${^@}.txt | awk '/^SUMMARY/ { n += $3; e += $5; d += $7 }
  END { printf "TOTAL against %s: %d calls, %d equal, %d different\n", tree, n, e, d }' tree=$TREE
(( ${#failed} == 0 )) || { echo "FAILED: $failed"; exit 1 }
