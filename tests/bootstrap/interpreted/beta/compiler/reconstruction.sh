#!/usr/bin/env sh
# Verify that Beta reconstructs its direct Alpha implementation. The assembler
# assembles its own `beta_compiler.beta` source and must reproduce both the
# canonical raw tape and the tape embedded in the current host container. No
# Rust or host assembler participates.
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

# The reconstructed compiler runs inside the audited Alpha container. Hosts
# that cannot exec the selected container refuse (exit 2) rather than crash
# on the exec below; the audited host matrix lives in seed_env.sh.
require_seed_execution_host "Beta compiler reconstruction"

TMP=$(mktemp -d)
trap 'rm -rf -- "$TMP"' EXIT
require_beta_compiler_identity

run_alpha "$OMEGA_PATH_BETA_COMPILER_TAPE" < "$OMEGA_PATH_BETA_COMPILER_SOURCE" > "$TMP/compiler.tape"
L=$(wc -c < "$TMP/compiler.tape")

if ! cmp -s "$TMP/compiler.tape" "$OMEGA_PATH_BETA_COMPILER_TAPE"; then
    echo "FAIL: beta_compiler.beta does not reproduce beta_compiler_bytecode.tape" >&2
    exit 1
fi

echo "reconstruction — Beta reconstructs its direct Alpha tape byte-identically"
