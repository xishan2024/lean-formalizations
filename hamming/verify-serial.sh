#!/usr/bin/env bash
set -euo pipefail
while IFS= read -r src; do
  out=".lake/build/lib/lean/${src%.lean}.olean"
  mkdir -p "$(dirname "$out")"
  printf '%s\n' "$src"
  lake env lean -o "$out" "$src"
done < verification/module-order.txt
lake env lean -o .lake/build/lib/lean/QuantumFormalizations.olean QuantumFormalizations.lean
printf '%s\n' \
  'import QuantumFormalizations' \
  '#check QuantumFormalizations.HammingBound.rains_binary_length' \
  '#check QuantumFormalizations.HammingBound.physicalCode_hamming' \
  '#print axioms QuantumFormalizations.HammingBound.rains_binary_length' \
  '#print axioms QuantumFormalizations.HammingBound.physicalCode_hamming' |
  lake env lean --stdin
