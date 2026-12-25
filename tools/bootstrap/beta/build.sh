#!/usr/bin/env sh
# Compile a Beta source to a raw Alpha tape.
set -e
OMEGA_GATE_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
if [ -z "${OMEGA_REPO_ROOT:-}" ]; then
  OMEGA_REPO_ROOT=$OMEGA_GATE_DIR
  while [ ! -f "$OMEGA_REPO_ROOT/tools/bootstrap/paths.sh" ]; do
    OMEGA_PATH_PARENT=$(dirname -- "$OMEGA_REPO_ROOT")
    if [ "$OMEGA_PATH_PARENT" = "$OMEGA_REPO_ROOT" ]; then
      echo "bootstrap paths: cannot find repository root from $OMEGA_GATE_DIR" >&2
      exit 2
    fi
    OMEGA_REPO_ROOT=$OMEGA_PATH_PARENT
  done
  unset OMEGA_PATH_PARENT
fi
. "$OMEGA_REPO_ROOT/tools/bootstrap/paths.sh" || exit $?
. "$OMEGA_REPO_ROOT/tools/bootstrap/beta/artifact_env.sh"

# The materialized compiler runs inside the audited Alpha container. Hosts
# that cannot exec the selected container refuse (exit 2) rather than crash on
# the exec below; the audited host matrix lives in seed_env.sh.
require_seed_execution_host "Beta build"

BUILD_DIR="$OMEGA_REPO_ROOT/build/tools/beta"
mkdir -p "$BUILD_DIR"
require_beta_compiler_identity

SRC=${1:-$OMEGA_REPO_ROOT/tests/bootstrap/interpreted/beta/compiler/examples/multiply.beta}
NAME=$(basename "$SRC" .beta)
TAPE="$BUILD_DIR/$NAME.tape"
TEMP_TAPE="$TAPE.tmp.$$"
trap 'rm -f -- "$TEMP_TAPE"' EXIT HUP INT TERM

# 1. .beta source -> Alpha bytecode, via the Beta compiler running on the seed
run_alpha "$OMEGA_PATH_BETA_COMPILER_TAPE" < "$SRC" > "$TEMP_TAPE"
mv "$TEMP_TAPE" "$TAPE"
TLEN=$(wc -c < "$TAPE")
echo "built $TAPE ($TLEN bytes)"
