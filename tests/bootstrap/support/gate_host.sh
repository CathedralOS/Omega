# Shared host preamble for the owner-local run.sh gates: with
# GATE_LABEL set to the gate's display name, require a seed-capable host.
# Sourced after gate_env.sh (and after any argument parsing the gate does
# before checking its host).
require_seed_execution_host "$GATE_LABEL"
