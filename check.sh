#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake build 2>&1 | tee "$log"
for th in AC.many AL.lift apex_local apex_finite apex_bound apex_decimal apex_liminf; do
  if ! grep -Fq "'OddAdditive.$th' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log"; then
    echo "Unexpected or absent axiom report for $th" >&2
    exit 1
  fi
done
lake env bash -ec 'for m in OddAdditive ApexCount ApexLift ApexRate ApexBound ApexAll; do
  echo "Checking $m"
  leanchecker -v "$m"
done'
echo "All seven axiom reports and six module replays passed."
