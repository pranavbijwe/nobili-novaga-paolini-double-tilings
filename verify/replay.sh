#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1
export MKL_NUM_THREADS=1
python3 verify/verify_nobili.py
python3 verify/audit_lean.py lean/NobiliDoubleTilings.lean --strict-warnings --require-autoimplicit-false
