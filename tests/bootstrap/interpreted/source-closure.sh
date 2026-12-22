#!/usr/bin/env sh
# Ordered source-closure packing and refusal. The checks live in the xtask
# source-closure tests; this gate runs them.
set -eu

TEST_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
OMEGA_REPO_ROOT=$(CDPATH= cd -- "$TEST_DIR/../../.." && pwd -P)
cd "$OMEGA_REPO_ROOT"

if [ -n "${OMEGA_BIN:-}" ]; then
  omega_bin=$OMEGA_BIN
elif [ -x "$OMEGA_REPO_ROOT/target/release/omega" ]; then
  omega_bin="$OMEGA_REPO_ROOT/target/release/omega"
elif [ -x "$OMEGA_REPO_ROOT/target/release/omega.exe" ]; then
  omega_bin="$OMEGA_REPO_ROOT/target/release/omega.exe"
elif command -v omega >/dev/null 2>&1; then
  omega_bin=$(command -v omega)
else
  echo "source closure: omega is required to run the tests" >&2
  exit 2
fi

OMEGA_LIBRARY_ROOT="${OMEGA_LIBRARY_ROOT:-$OMEGA_REPO_ROOT/source/library}"
export OMEGA_LIBRARY_ROOT

"$omega_bin" run --tests --exclude-tag host tools/xtask/build.omg < /dev/null
