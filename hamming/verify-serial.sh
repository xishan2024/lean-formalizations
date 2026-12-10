#!/usr/bin/env bash
set -euo pipefail
while IFS= read -r src; do
  out=".lake/build/lib/lean/${src%.lean}.olean"
  mkdir -p "$(dirname "$out")"
  printf '%s\n' "$src"
  lake env lean -o "$out" "$src"
done < verification/module-order.txt
lake env lean QuantumFormalizations.lean
