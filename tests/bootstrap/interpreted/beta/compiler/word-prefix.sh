#!/usr/bin/env sh
set -eu

GATE_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
GATE_ENVS=beta/artifact_env.sh
. "$GATE_DIR/../../../support/gate_env.sh" || exit $?

require_seed_execution_host "Beta word prefix"
WORD_PREFIX_BIN=$(ensure_bootstrap_tool word_prefix "$GATE_DIR/word_prefix") || exit $?

PREFIX_TMP=$(mktemp -d)
trap 'rm -rf -- "$PREFIX_TMP"' EXIT HUP INT TERM
materialize_beta_compiler "$PREFIX_TMP/compiler" >/dev/null
"$WORD_PREFIX_BIN" "$PREFIX_TMP/compiler"
