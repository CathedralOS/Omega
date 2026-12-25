#!/usr/bin/env sh
# Materialize the canonical Delta-authored Epsilon evaluator closure.
# Source tools/bootstrap/paths.sh first.

[ -n "${OMEGA_PATH_EPSILON_EVALUATOR_SOURCES:-}" ] && [ -n "${OMEGA_PATH_ALPHA:-}" ] || {
  echo "Epsilon evaluator: source tools/bootstrap/paths.sh first" >&2
  return 2 2>/dev/null || exit 2
}

. "$OMEGA_REPO_ROOT/tools/bootstrap/alpha/seed_env.sh"

# Bind the evaluator bytes and the inventory used for replay offsets.
EPSILON_EVALUATOR_MANIFEST_SIZE=4840
EPSILON_EVALUATOR_MANIFEST_SHA256=db8e48aedd8f93ee0d54b3314717fba74f9f9dcfa1eac4eda247e91947755f0a
EPSILON_EVALUATOR_PACKED_SIZE=649197
EPSILON_EVALUATOR_PACKED_SHA256=402b74d5694ff8557f178772642fec04993506191dfea7c3ec539fb71fff1e6e

# Receipt with the diagnostic execution adapter.
EPSILON_EVALUATOR_RECEIPT_SIZE=736768
EPSILON_EVALUATOR_RECEIPT_SHA256=2557b81c5466a0ad381161d5c6478a1536499e748d94a05cbd9d3f0d0d8abffb
# The executable gate checks its profile 2 construction receipt directly
# in gate_lib/identity.omg (require_receipt_identity).

# Append bootstrap/epsilon/interpreter.delta to the packed interpreter source
# and compile through Delta with its bound support. The resulting evaluator
# accepts the EEREQ envelope and publishes observations or EEOUT refusals.
# The entry sits beside the language directory so its digest and the
# interpreter manifest can each be checked independently.
# See bootstrap/epsilon/language/EVALUATOR_ENTRY.md.
EPSILON_EVALUATOR_ENTRY_SIZE=6359
EPSILON_EVALUATOR_ENTRY_SHA256=0c1ef9b9517385eecf1c0a0b6b422f518b4bf3d6f9a4dc81de224219f1b422cc
EPSILON_EVALUATOR_ENTRY_RECEIPT_SIZE=744175
EPSILON_EVALUATOR_ENTRY_RECEIPT_SHA256=9e6372379a6a9fa96fec41965b209c456f58732ea30de0c8330ebb29343fee6a

require_epsilon_evaluator_identity() {
  require_bound_identity "epsilon_compiler.delta.sources" \
    "$OMEGA_PATH_EPSILON_EVALUATOR_SOURCES" \
    "$EPSILON_EVALUATOR_MANIFEST_SIZE" "$EPSILON_EVALUATOR_MANIFEST_SHA256" \
    "bootstrap/epsilon/language/README.md" || return $?
  require_packed_closure_identity "$OMEGA_PATH_EPSILON_EVALUATOR_SOURCES" evaluator.delta \
    "$EPSILON_EVALUATOR_PACKED_SIZE" "$EPSILON_EVALUATOR_PACKED_SHA256" \
    "bootstrap/epsilon/language/README.md" "canonical Epsilon evaluator closure" "Epsilon source closure"
}

# Check the reconstructed receipt with the diagnostic driver.
require_epsilon_evaluator_receipt_identity() {
  require_bound_identity "Epsilon evaluator receipt" "$1" \
    "$EPSILON_EVALUATOR_RECEIPT_SIZE" "$EPSILON_EVALUATOR_RECEIPT_SHA256" \
    "bootstrap/epsilon/language/EVALUATOR_PROFILE.md"
}

# The canonical EEREQ entry is appended separately after packing.
require_epsilon_evaluator_entry_identity() {
  require_bound_identity "interpreter.delta" \
    "${OMEGA_PATH_EPSILON_EVALUATOR_ENTRY:-$OMEGA_REPO_ROOT/bootstrap/epsilon/interpreter.delta}" \
    "$EPSILON_EVALUATOR_ENTRY_SIZE" "$EPSILON_EVALUATOR_ENTRY_SHA256" \
    "bootstrap/epsilon/language/EVALUATOR_ENTRY.md"
}

# Check the reconstructed receipt with the canonical EEREQ entry.
require_epsilon_evaluator_entry_receipt_identity() {
  require_bound_identity "Epsilon evaluator canonical receipt" "$1" \
    "$EPSILON_EVALUATOR_ENTRY_RECEIPT_SIZE" \
    "$EPSILON_EVALUATOR_ENTRY_RECEIPT_SHA256" \
    "bootstrap/epsilon/language/EVALUATOR_ENTRY.md"
}

# materialize_epsilon_evaluator DEST : write the canonical packed evaluator
# Delta source to DEST after the bound identity check. source-closure
# checks every member row and writes atomically; a changed member refuses
# before DEST is written.
materialize_epsilon_evaluator() {
  EPSILON_EVALUATOR_DEST=$1
  require_epsilon_evaluator_identity || return $?
  bootstrap_xtask source-closure \
    "$OMEGA_PATH_EPSILON_EVALUATOR_SOURCES" "$EPSILON_EVALUATOR_DEST"
}
