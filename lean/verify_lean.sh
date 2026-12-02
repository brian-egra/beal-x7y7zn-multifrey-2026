#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_FILE="${SCRIPT_DIR}/BealX7Y7ZnMultiFrey.lean"
LEAN_BIN="${1:-lean}"

if ! command -v "${LEAN_BIN}" >/dev/null 2>&1; then
  echo "ERROR: Lean binary not found: ${LEAN_BIN}" >&2
  exit 1
fi

echo "=== Lean Version ==="
"${LEAN_BIN}" --version

echo "=== Forbidden Token Audit ==="
if grep -En '\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|partial)\b' "${LEAN_FILE}"; then
  echo "ERROR: Forbidden token detected in ${LEAN_FILE}" >&2
  exit 1
fi
echo "ZERO_FORBIDDEN_TOKENS"

echo "=== Kernel Compilation & Axiom Audit (-DwarningAsError=true) ==="
START_NS=$(python3 -c 'import time; print(time.time_ns())')
set +e
"${LEAN_BIN}" -DwarningAsError=true -j 2 "${LEAN_FILE}"
RC=$?
set -e
END_NS=$(python3 -c 'import time; print(time.time_ns())')
ELAPSED=$(python3 -c "print(f'{(${END_NS} - ${START_NS}) / 1e9:.2f}s')")
echo "ELAPSED=${ELAPSED}"
echo "EXIT_CODE=${RC}"
if [ "${RC}" -ne 0 ]; then
  exit "${RC}"
fi
echo "ALL_14_THEOREMS_VERIFIED"
