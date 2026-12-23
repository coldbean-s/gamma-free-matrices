#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake build GammaFree
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
if [[ "${1-}" == "--with-cpp" ]]; then
    python3 tests/crosscheck.py
fi
