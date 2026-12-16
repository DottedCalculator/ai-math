#!/usr/bin/env bash
# Run from anywhere. Requires Lean/Lake as pinned in lean-toolchain, tar and xz.
set -euo pipefail
cd "$(dirname "$0")/.."
if command -v sha256sum >/dev/null; then
  sha256sum -c vendor/SHA256SUMS
else
  shasum -a 256 -c vendor/SHA256SUMS
fi
mkdir -p .lake/upstream
tar -xJf vendor/sources.tar.xz -C .lake/upstream
if [[ ${1:-} != --skip-cache ]]; then
  lake exe cache get
fi
lake build Goldbach Analytic Verified Applications SharedPairs ReflectedStrings ThreePairs CheckGoldbach CheckThreePairs
lake env lean Audit.lean | tee .lake/audit.log
python3 scripts/check_audit.py
