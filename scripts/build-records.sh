#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
project=${1:?usage: bash scripts/build-records.sh crss|hamming|werner}
case "$project" in crss|hamming|werner) ;; *) exit 2 ;; esac
cd "$repo/$project"

mkdir -p .lake verification
build=$(mktemp -d "$PWD/.lake/records.XXXXXX")
trap 'rm -rf -- "$build"' EXIT
project_olean=$(realpath -m "$PWD/.lake/build/lib/lean")
lean_bin=$(env -u LEAN_PATH lake env sh -c 'command -v lean')
lake_path=$(env -u LEAN_PATH lake env printenv LEAN_PATH)
IFS=: read -ra entries <<< "$lake_path"
export LEAN_PATH="$build"
for entry in "${entries[@]}"; do
    [[ -n "$entry" ]] || continue
    entry=$(realpath -m "$entry")
    [[ "$entry" != "$project_olean" ]] || continue
    LEAN_PATH+=":$entry"
done

(
    printf 'Project: %s\nSource commit: %s\n' "$project" "$(git rev-parse HEAD)"
    "$lean_bin" --version
    total=$(wc -l < verification/module-order.txt)
    i=0
    while IFS= read -r file; do
        i=$((i + 1))
        out="$build/${file%.lean}.olean"
        mkdir -p -- "$(dirname -- "$out")"
        printf '[%s/%s] %s\n' "$i" "$((total+1))" "$file"
        "$lean_bin" -o "$out" "$file"
    done < verification/module-order.txt
    printf '[%s/%s] QuantumFormalizations.lean\n' "$((total+1))" "$((total+1))"
    "$lean_bin" -o "$build/QuantumFormalizations.olean" QuantumFormalizations.lean
    printf 'Build complete.\n'
) 2>&1 | tee verification/build.log

(
    printf 'Project: %s\nSource commit: %s\n' "$project" "$(git rev-parse HEAD)"
    "$lean_bin" verification/axioms.lean
) 2>&1 | tee verification/axioms.log
