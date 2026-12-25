#!/usr/bin/env sh
set -eu

GATE_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
GATE_ENVS=beta/artifact_env.sh
. "$GATE_DIR/../../../support/gate_env.sh" || exit $?

require_seed_execution_host "Beta word prefix"
WORD_PREFIX_BIN=$(ensure_bootstrap_tool word_prefix "$GATE_DIR/word_prefix") || exit $?

PREFIX_TMP=$(mktemp -d)
trap 'rm -rf -- "$PREFIX_TMP"' EXIT HUP INT TERM
require_beta_compiler_identity
require_alpha_seed_identity "$OMEGA_PATH_ALPHA/$ALPHA_SEED"
alpha_frame "$OMEGA_PATH_BETA_COMPILER_TAPE" > "$PREFIX_TMP/header"
"$WORD_PREFIX_BIN" "$OMEGA_PATH_ALPHA/$ALPHA_SEED" < "$PREFIX_TMP/header"
