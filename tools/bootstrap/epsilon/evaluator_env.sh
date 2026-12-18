#!/usr/bin/env sh
# Materialize the canonical Delta-authored Epsilon evaluator closure.
# Source tools/bootstrap/paths.sh first.

[ -n "${OMEGA_PATH_EPSILON_EVALUATOR_SOURCES:-}" ] && [ -n "${OMEGA_PATH_ALPHA:-}" ] || {
  echo "Epsilon evaluator: source tools/bootstrap/paths.sh first" >&2
  return 2 2>/dev/null || exit 2
}

. "$OMEGA_REPO_ROOT/tools/bootstrap/alpha/seed_env.sh"

# Bound Delta-to-Epsilon edge subject. The evaluator is not a tape:
# epsilon_compiler.delta.sources is the ordered source authority whose
# DeltaSourceClosureV1 rows bind every member length, digest, and path, and
# repacking it reproduces the packed evaluator bytes pinned in
# bootstrap/epsilon/interpreter/README.md ("Exact source closure"). A digest here is an
# identity check that the bytes being materialized are the bound ones; it is
# not a proof that the evaluator implements Epsilon. Changing a member or the
# manifest invalidates the dependent evidence and must update every record.
EPSILON_EVALUATOR_MANIFEST_SIZE=16915
EPSILON_EVALUATOR_MANIFEST_SHA256=9f44c3b20abadf40e6dbe28ef8447a9e23dbe436cfa3b3e45317ed5206e9bf2e
EPSILON_EVALUATOR_PACKED_SIZE=619996
EPSILON_EVALUATOR_PACKED_SHA256=e0caf5bb6425ed65dfd5ada275769fe44b48693b08dce321afd76f5d5c55ebf0

# The interpreted Omega executable gate appends its private driver to the
# evaluator closure. These pins bind that diagnostic entry and its reconstructed
# Gamma receipt. The canonical EEREQ entry below has a different contract.
EPSILON_EXECUTION_DRIVER_SIZE=2150
EPSILON_EXECUTION_DRIVER_SHA256=ab79416b4278d3b132a4fd432485f1b90e868c0549af96e604e2e8da570d1baa
EPSILON_EVALUATOR_RECEIPT_SIZE=700468
EPSILON_EVALUATOR_RECEIPT_SHA256=a1001c6266f202b9c52549179f04ddee4271031d99e63bd5b89fba3d860af427
# Same diagnostic driver compiled under DCREQ profile 2 (ConstructionBytesV1,
# 8 MiB application input cap) for compiler-sized (>4 MiB) Omega D customers.
EPSILON_CONSTRUCTION_RECEIPT_SIZE=701308
EPSILON_CONSTRUCTION_RECEIPT_SHA256=bb34b0e397547251176936ac39bd1f275cb67ccbb33df56215d719eba5336ce5

# Append bootstrap/epsilon/interpreter.delta to the packed interpreter source
# and compile through Delta with its bound support. The resulting evaluator
# accepts the EEREQ envelope and publishes observations or EEOUT refusals.
# The entry sits beside the interpreter directory so its digest and the
# interpreter manifest can each be checked independently.
# See bootstrap/epsilon/interpreter/EVALUATOR_ENTRY.md.
EPSILON_EVALUATOR_ENTRY_SIZE=6359
EPSILON_EVALUATOR_ENTRY_SHA256=32b9a6de4fea9e729e59ff5722ab14021ec926f4a415e1bedb31298b25be3352
EPSILON_EVALUATOR_ENTRY_RECEIPT_SIZE=707877
EPSILON_EVALUATOR_ENTRY_RECEIPT_SHA256=819fca0cbc8314c52c508d22c44bfcb86e78dc274fc694fe6d000aa4bd5b7901

# Bound gate-local driver entries packed on top of the bound Epsilon member
# closure. checking's checking_driver.delta and array-storage's
# invariants.delta are single-file drivers appended after the packed
# evaluator; checking-invariants, runtime-invariants, runtime-references, and
# source-views instead repack a gate-owned controls closure manifest and
# append the packed bytes, so each binds its manifest and the packed bytes it
# reproduces. The identical pins in each gate's {README.md,run.sh} or gate.py
# are records of these same subjects, not independent identities. A digest
# here is an identity check on the driver or controls bytes; it is not a
# proof of the gate's judgment. Changing a driver or a controls member
# changes the packed subject and must update every record together.
EPSILON_CHECKING_DRIVER_SIZE=944
EPSILON_CHECKING_DRIVER_SHA256=d6a066af55a4e1b6b95e825120b632b177b774a4eab68a6d366d8d18a4c55e5d
EPSILON_ARRAY_STORAGE_DRIVER_SIZE=9044
EPSILON_ARRAY_STORAGE_DRIVER_SHA256=e5b3d4061a4155ec099b6208bd43ef4e1286da50033cd2f645f398e292ec548f
EPSILON_CHECKING_INVARIANTS_CONTROLS_MANIFEST_SIZE=488
EPSILON_CHECKING_INVARIANTS_CONTROLS_MANIFEST_SHA256=f27a9eb49463e23a1aa69d5e9ce367e557535d03d29222c53d66690d6d927496
EPSILON_CHECKING_INVARIANTS_CONTROLS_PACKED_SIZE=3230
EPSILON_CHECKING_INVARIANTS_CONTROLS_PACKED_SHA256=fda3538d2b00173a9203b38efb887470db9d139da5432260d980b327166c5f83
EPSILON_RUNTIME_INVARIANTS_CONTROLS_MANIFEST_SIZE=962
EPSILON_RUNTIME_INVARIANTS_CONTROLS_MANIFEST_SHA256=772ac96a11bd2961b249c286f7329e69d474474bac403e0ef0a5239765bcb296
EPSILON_RUNTIME_INVARIANTS_CONTROLS_PACKED_SIZE=13753
EPSILON_RUNTIME_INVARIANTS_CONTROLS_PACKED_SHA256=3506e8777456161f03a41d1a834a4788bc725a5a85f0dc5c1f72e595cee1ab08
EPSILON_RUNTIME_REFERENCES_CONTROLS_MANIFEST_SIZE=808
EPSILON_RUNTIME_REFERENCES_CONTROLS_MANIFEST_SHA256=14f0953f007df9fd9cfcfcfc9567c45cb94488fb728f5c6a4418a25ac9d4f61c
EPSILON_RUNTIME_REFERENCES_CONTROLS_PACKED_SIZE=24886
EPSILON_RUNTIME_REFERENCES_CONTROLS_PACKED_SHA256=d80bc13dcbba2faa9bcb338c7808db3c2e8e104a54e5a7e46fa5648be9911712
EPSILON_SOURCE_VIEWS_CONTROLS_MANIFEST_SIZE=641
EPSILON_SOURCE_VIEWS_CONTROLS_MANIFEST_SHA256=309ca5d9b8a2c563dd4db16383d7c1d8b5708049884520e978624fd7ef59de16
EPSILON_SOURCE_VIEWS_CONTROLS_PACKED_SIZE=5687
EPSILON_SOURCE_VIEWS_CONTROLS_PACKED_SHA256=24c2a9e1a391b91fe670f209108651751624110d6dc5c284e0d997fe58bbfcb0

# require_epsilon_evaluator_identity : the canonical manifest is the bound
# file and repacking it reproduces exactly the bound evaluator closure.
# Every materialization runs it; tests may call it directly. bootstrap_sha256
# and require_bound_identity live in alpha/seed_env.sh. Repacking needs
# the built xtask binary; without it the closure identity cannot be
# established and the check refuses rather than skipping.
require_epsilon_evaluator_identity() {
  require_bound_identity "epsilon_compiler.delta.sources" \
    "$OMEGA_PATH_EPSILON_EVALUATOR_SOURCES" \
    "$EPSILON_EVALUATOR_MANIFEST_SIZE" "$EPSILON_EVALUATOR_MANIFEST_SHA256" \
    "bootstrap/epsilon/interpreter/README.md" || return $?
  require_packed_closure_identity "$OMEGA_PATH_EPSILON_EVALUATOR_SOURCES" evaluator.delta \
    "$EPSILON_EVALUATOR_PACKED_SIZE" "$EPSILON_EVALUATOR_PACKED_SHA256" \
    "bootstrap/epsilon/interpreter/README.md" "canonical Epsilon evaluator closure" "Epsilon source closure"
}

# Check the interpreted Omega executable gate's private framing adapter.
require_epsilon_execution_driver_identity() {
  require_bound_identity "execution_driver.delta" \
    "$OMEGA_PATH_EPSILON_EXECUTION_DRIVER" \
    "$EPSILON_EXECUTION_DRIVER_SIZE" "$EPSILON_EXECUTION_DRIVER_SHA256" \
    "tests/bootstrap/interpreted/omega-executable/README.md"
}

# require_epsilon_evaluator_receipt_identity RECEIPT : the receipt a caller
# reconstructed by executing the bound Delta compiler over the bound
# evaluator, bound driver, and bound support section is exactly the bound
# obligation. The check executes nothing; a divergent reconstruction is
# refused before the caller could consume it.
require_epsilon_evaluator_receipt_identity() {
  require_bound_identity "Epsilon evaluator receipt" "$1" \
    "$EPSILON_EVALUATOR_RECEIPT_SIZE" "$EPSILON_EVALUATOR_RECEIPT_SHA256" \
    "tests/bootstrap/interpreted/omega-executable/README.md"
}

# require_epsilon_evaluator_entry_identity : the canonical section-11 entry
# appended after the packed evaluator to form the canonical Delta subject is
# the bound file. The entry is a separate input to the DCREQ subject, so
# consumers that frame evaluator+entry requests run this before compiling;
# tests may call it directly. It is not part of the source closure and does
# not run during materialization.
require_epsilon_evaluator_entry_identity() {
  require_bound_identity "interpreter.delta" \
    "${OMEGA_PATH_EPSILON_EVALUATOR_ENTRY:-$OMEGA_REPO_ROOT/bootstrap/epsilon/interpreter.delta}" \
    "$EPSILON_EVALUATOR_ENTRY_SIZE" "$EPSILON_EVALUATOR_ENTRY_SHA256" \
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/evaluator-entry/README.md"
}

# require_epsilon_evaluator_entry_receipt_identity RECEIPT : the canonical
# receipt a caller reconstructed by executing the bound Delta compiler over
# the bound evaluator, bound entry, and bound support section is exactly the
# bound obligation. The check executes nothing; a divergent reconstruction is
# refused before the caller could consume it.
require_epsilon_evaluator_entry_receipt_identity() {
  require_bound_identity "Epsilon evaluator canonical receipt" "$1" \
    "$EPSILON_EVALUATOR_ENTRY_RECEIPT_SIZE" \
    "$EPSILON_EVALUATOR_ENTRY_RECEIPT_SHA256" \
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/evaluator-entry/README.md"
}

# require_epsilon_checking_driver_identity : the checking gate's
# checking_driver.delta appended after the packed evaluator is the bound
# file. Same contract as require_epsilon_execution_driver_identity.
require_epsilon_checking_driver_identity() {
  require_bound_identity "checking_driver.delta" \
    "$OMEGA_PATH_EPSILON_CHECKING_DRIVER" \
    "$EPSILON_CHECKING_DRIVER_SIZE" "$EPSILON_CHECKING_DRIVER_SHA256" \
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/checking/README.md"
}

# require_epsilon_array_storage_driver_identity : the array-storage gate's
# invariants.delta driver appended after the packed evaluator is the bound
# file. Same contract.
require_epsilon_array_storage_driver_identity() {
  require_bound_identity "invariants.delta" \
    "$OMEGA_PATH_EPSILON_ARRAY_STORAGE_DRIVER" \
    "$EPSILON_ARRAY_STORAGE_DRIVER_SIZE" \
    "$EPSILON_ARRAY_STORAGE_DRIVER_SHA256" \
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/array-storage/README.md"
}

# require_epsilon_controls_identity LABEL SOURCES MANIFEST_SIZE
#   MANIFEST_SHA256 PACKED_SIZE PACKED_SHA256 RECORD : a gate-owned controls
#   closure's manifest is the bound file and repacking it reproduces the
#   bound packed driver bytes. Shared by the checking-invariants,
#   runtime-invariants, runtime-references, and source-views controls.
#   Repacking needs the built xtask binary; without it the check refuses rather than
#   skipping.
require_epsilon_controls_identity() {
  EPSILON_CONTROLS_LABEL=$1
  EPSILON_CONTROLS_SOURCES=$2
  EPSILON_CONTROLS_MANIFEST_SIZE=$3
  EPSILON_CONTROLS_MANIFEST_SHA256=$4
  EPSILON_CONTROLS_PACKED_SIZE=$5
  EPSILON_CONTROLS_PACKED_SHA256=$6
  EPSILON_CONTROLS_RECORD=$7
  require_bound_identity "$EPSILON_CONTROLS_LABEL manifest" \
    "$EPSILON_CONTROLS_SOURCES" \
    "$EPSILON_CONTROLS_MANIFEST_SIZE" "$EPSILON_CONTROLS_MANIFEST_SHA256" \
    "$EPSILON_CONTROLS_RECORD" || return $?
  require_packed_closure_identity "$EPSILON_CONTROLS_SOURCES" controls.delta \
    "$EPSILON_CONTROLS_PACKED_SIZE" "$EPSILON_CONTROLS_PACKED_SHA256" \
    "$EPSILON_CONTROLS_RECORD" "$EPSILON_CONTROLS_LABEL packed controls" "$EPSILON_CONTROLS_LABEL controls"
}

# require_epsilon_checking_invariants_controls_identity : the
# checking-invariants gate's packed controls suffix is the bound closure.
require_epsilon_checking_invariants_controls_identity() {
  require_epsilon_controls_identity "checking-invariants" \
    "$OMEGA_PATH_EPSILON_CHECKING_INVARIANTS_CONTROLS_SOURCES" \
    "$EPSILON_CHECKING_INVARIANTS_CONTROLS_MANIFEST_SIZE" \
    "$EPSILON_CHECKING_INVARIANTS_CONTROLS_MANIFEST_SHA256" \
    "$EPSILON_CHECKING_INVARIANTS_CONTROLS_PACKED_SIZE" \
    "$EPSILON_CHECKING_INVARIANTS_CONTROLS_PACKED_SHA256" \
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/checking-invariants/README.md"
}

# require_epsilon_runtime_invariants_controls_identity : the
# runtime-invariants gate's packed controls suffix is the bound closure.
require_epsilon_runtime_invariants_controls_identity() {
  require_epsilon_controls_identity "runtime-invariants" \
    "$OMEGA_PATH_EPSILON_RUNTIME_INVARIANTS_CONTROLS_SOURCES" \
    "$EPSILON_RUNTIME_INVARIANTS_CONTROLS_MANIFEST_SIZE" \
    "$EPSILON_RUNTIME_INVARIANTS_CONTROLS_MANIFEST_SHA256" \
    "$EPSILON_RUNTIME_INVARIANTS_CONTROLS_PACKED_SIZE" \
    "$EPSILON_RUNTIME_INVARIANTS_CONTROLS_PACKED_SHA256" \
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/runtime-invariants/README.md"
}

# require_epsilon_runtime_references_controls_identity : the
# runtime-references gate's packed controls suffix is the bound closure.
require_epsilon_runtime_references_controls_identity() {
  require_epsilon_controls_identity "runtime-references" \
    "$OMEGA_PATH_EPSILON_RUNTIME_REFERENCES_CONTROLS_SOURCES" \
    "$EPSILON_RUNTIME_REFERENCES_CONTROLS_MANIFEST_SIZE" \
    "$EPSILON_RUNTIME_REFERENCES_CONTROLS_MANIFEST_SHA256" \
    "$EPSILON_RUNTIME_REFERENCES_CONTROLS_PACKED_SIZE" \
    "$EPSILON_RUNTIME_REFERENCES_CONTROLS_PACKED_SHA256" \
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/runtime-references/README.md"
}

# require_epsilon_source_views_controls_identity : the source-views gate's
# packed controls suffix is the bound closure.
require_epsilon_source_views_controls_identity() {
  require_epsilon_controls_identity "source-views" \
    "$OMEGA_PATH_EPSILON_SOURCE_VIEWS_CONTROLS_SOURCES" \
    "$EPSILON_SOURCE_VIEWS_CONTROLS_MANIFEST_SIZE" \
    "$EPSILON_SOURCE_VIEWS_CONTROLS_MANIFEST_SHA256" \
    "$EPSILON_SOURCE_VIEWS_CONTROLS_PACKED_SIZE" \
    "$EPSILON_SOURCE_VIEWS_CONTROLS_PACKED_SHA256" \
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/source-views/README.md"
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
