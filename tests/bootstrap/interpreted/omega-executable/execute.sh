#!/usr/bin/env sh
set -eu
. "$OMEGA_REPO_ROOT/tools/bootstrap/paths.sh"
. "$OMEGA_REPO_ROOT/tools/bootstrap/alpha/seed_env.sh"

require_seed_execution_host "Omega executable"

run_alpha "$1/program.tape"
