#!/bin/sh
# usage: run.sh k join rd   — times `decide +kernel` of the check of a synthetic program
cd "$(dirname "$0")/.."
f=Bench/K_$1_$2_$3.lean
printf 'import Proto.Code.Synth\nopen Proto.AC\nexample : synChk %s 10 %s %s = true := by decide +kernel\n' $1 $2 $3 > $f
/usr/bin/time -l lake env lean $f 2>&1 | grep -E "error|real|maximum resident" | tr '\n' ' '
echo " <- k=$1 join=$2 rd=$3"
rm $f
