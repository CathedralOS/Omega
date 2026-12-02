#!/usr/bin/env sh
# Materialize the canonical Epsilon-written Omega compiler D closure.
# Source tools/bootstrap/paths.sh first.

[ -n "${OMEGA_PATH_OMEGA_COMPILER_SOURCES:-}" ] && [ -n "${OMEGA_PATH_ALPHA:-}" ] || {
  echo "Omega compiler D: source tools/bootstrap/paths.sh first" >&2
  return 2 2>/dev/null || exit 2
}

. "$OMEGA_REPO_ROOT/tools/bootstrap/alpha/seed_env.sh"

# Bound Epsilon-to-Omega edge subject. D is not a tape:
# omega_compiler.epsilon.sources is the ordered source authority whose
# EpsilonSourceClosureV1 rows bind every member length, digest, and path, and
# repacking it reproduces the packed compiler bytes pinned in
# bootstrap/omega/compiler/README.md. A digest here is an identity check that the
# bytes being materialized are the bound ones; it is not a proof that D
# implements Omega. Changing a member or the manifest invalidates the
# dependent evidence and must update every record.
OMEGA_COMPILER_MANIFEST_SIZE=3249
OMEGA_COMPILER_MANIFEST_SHA256=2386ae60be36eff5b3e619b652aae9deeb792cfd3189f0870e75f88596ec7ec7
OMEGA_COMPILER_PACKED_SIZE=1245831
OMEGA_COMPILER_PACKED_SHA256=2e57b791ec966c15066d8fa1ffc2b42f860582e783f38b9cacd024ca7f13da7a

# Bound gate-local entries packed on top of the bound member bytes. Each
# omega-* gate appends its own customer entry after the packed D closure —
# the customer bytes are compiler plus entry — so the entries bind here the
# same way the staged-compiler development driver binds on the Delta edge:
# separate inputs from the canonical closure, never part of the manifested
# members. The identical pins in each gate's README and gate.py are records
# of these same subjects, not independent identities. A digest here is an
# identity check on the entry source; it is not a proof of the gate's
# judgment. Changing an entry changes the packed customer and must update
# every record together.
OMEGA_PARSER_ENTRY_SIZE=88204
OMEGA_PARSER_ENTRY_SHA256=6fd507bdf0cb9d9191120e618d122b7133dfa56f4f90231a0d3e964691a17cde
OMEGA_OUTCOME_ENTRY_SIZE=19680
OMEGA_OUTCOME_ENTRY_SHA256=a0e4422fc188eb1541a490a038e6c8836c3c150f7d261a9a6e27177170005f33
OMEGA_REQUEST_ENTRY_SIZE=4136
OMEGA_REQUEST_ENTRY_SHA256=1a911232790a85542aca3ae6ef8495949e320d664f651c7acea4868f6d34cc0e
OMEGA_REQUEST_FIXTURE_SIZE=135
OMEGA_REQUEST_FIXTURE_SHA256=3273ea92c9ebf7b1f7a6768bd8cf786706744c559c29d84ee738af1f7968f6fd
OMEGA_EXECUTABLE_MAIN_ENTRY_SIZE=1769
OMEGA_EXECUTABLE_MAIN_ENTRY_SHA256=7bb67d18feaa34424e2b05bb8b89e75f9a5868f29ae8a8d147f3efd509f397b7
OMEGA_EXECUTABLE_OCREQ_ENTRY_SIZE=19145
OMEGA_EXECUTABLE_OCREQ_ENTRY_SHA256=6dd7818b37a7395be6a5b6b4af9475039f42e34ff6542246e137a335270116d5
OMEGA_EXECUTABLE_CONTROLS_ENTRY_SIZE=3549
OMEGA_EXECUTABLE_CONTROLS_ENTRY_SHA256=105edd0b50916329af82dc4de814313bb1cd085917dfea08529c35c3786172ea
OMEGA_EXECUTABLE_CONTROLS_B_ENTRY_SIZE=2814
OMEGA_EXECUTABLE_CONTROLS_B_ENTRY_SHA256=8b8127a7c61b0f40a3d7a1a3befea3b688ce4fa409ceacb71a0e7de71820806b
OMEGA_EXECUTABLE_CONTROLS_C_ENTRY_SIZE=2844
OMEGA_EXECUTABLE_CONTROLS_C_ENTRY_SHA256=2e7709f98bae0b0ed2d17e2cf8aefa0a8890ec32e86f6d8fe4f124ca50d0ffee
OMEGA_EXECUTABLE_CONTROLS_D_ENTRY_SIZE=2862
OMEGA_EXECUTABLE_CONTROLS_D_ENTRY_SHA256=a60c7a91d75e9d82c2e60bf23e45883d85bd81f6ec9d7051f3ae3f3edfe05289
OMEGA_EXECUTABLE_CONTROLS_E_ENTRY_SIZE=2805
OMEGA_EXECUTABLE_CONTROLS_E_ENTRY_SHA256=2d374f13bb2765cdc2e121c2f9565370f9df06dba6c573b78daa9b3085a5482c
OMEGA_EXECUTABLE_CONTROLS_F_ENTRY_SIZE=4475
OMEGA_EXECUTABLE_CONTROLS_F_ENTRY_SHA256=663f9d86519833dd96b57369da72a9947cc8edd95eb60aa06769e4024ff9cf60
OMEGA_EXECUTABLE_CONTROLS_G_ENTRY_SIZE=3185
OMEGA_EXECUTABLE_CONTROLS_G_ENTRY_SHA256=11e2a47789f430af1fd3ad4fe539bf93aeeaf6ecf223ee8d4730115d570b412f
OMEGA_EXECUTABLE_CONTROLS_H_ENTRY_SIZE=4395
OMEGA_EXECUTABLE_CONTROLS_H_ENTRY_SHA256=6dccc973c608d783b8a6018c3d7a84c6a2c1f6515f730d93131a9da3f6184220
OMEGA_EXECUTABLE_CONTROLS_I_ENTRY_SIZE=3764
OMEGA_EXECUTABLE_CONTROLS_I_ENTRY_SHA256=2eec0d1ab7dc26c18644ab32012aa2e107662cbd70b657e404d3cd7d5058542f
OMEGA_EXECUTABLE_CONTROLS_J_ENTRY_SIZE=5595
OMEGA_EXECUTABLE_CONTROLS_J_ENTRY_SHA256=35d604e74d814551ef6119335c7a4fd94e4170fa37506192964b56d62f7a2e61

# D's OCREQ request entry: program.omg, the canonical Omega source the
# request names as D's compilation subject. The executable gate feeds it to
# the bound customer as sealed input after the packed compiler and entry
# bytes; other gates frame their own requests. Like the gate-local entries
# above it is a separate input from the manifested members, bound here so
# the canonical request's subject is an audited identity rather than a
# per-gate framing. The identical record lives in tools/bootstrap/README.md;
# the gate's own README record and run.sh/identity-gate wiring land with the
# omega-executable claim fence.
OMEGA_OCREQ_ENTRY_SIZE=180
OMEGA_OCREQ_ENTRY_SHA256=9cc2d065cf33e3a9de241d061f407665892f7171a431936a0e5ad9e5d3eeea85

# require_omega_compiler_identity : the canonical manifest is the bound file
# and repacking it reproduces exactly the bound D closure. Every
# materialization runs it; tests may call it directly. bootstrap_sha256 and
# require_bound_identity live in alpha/seed_env.sh. Repacking needs the built
# xtask binary; without it the closure identity cannot be established and the
# check refuses rather than skipping.
require_omega_compiler_identity() {
  require_bound_identity "omega_compiler.epsilon.sources" \
    "$OMEGA_PATH_OMEGA_COMPILER_SOURCES" \
    "$OMEGA_COMPILER_MANIFEST_SIZE" "$OMEGA_COMPILER_MANIFEST_SHA256" \
    "bootstrap/omega/compiler/README.md" || return $?
  require_packed_closure_identity "$OMEGA_PATH_OMEGA_COMPILER_SOURCES" compiler.epsilon \
    "$OMEGA_COMPILER_PACKED_SIZE" "$OMEGA_COMPILER_PACKED_SHA256" \
    "bootstrap/omega/compiler/README.md" "canonical Omega D closure" "Omega D source closure"
}

# materialize_omega_compiler DEST : write the canonical packed compiler D
# Epsilon source to DEST after the bound identity check. source-closure
# checks every member row and writes atomically; a changed member refuses
# before DEST is written.
materialize_omega_compiler() {
  OMEGA_COMPILER_DEST=$1
  require_omega_compiler_identity || return $?
  bootstrap_xtask source-closure \
    "$OMEGA_PATH_OMEGA_COMPILER_SOURCES" "$OMEGA_COMPILER_DEST"
}

# require_omega_parser_entry_identity : the parser gate's main.epsilon is
# the bound file. The entry is a separate input from the canonical closure
# and never part of the manifested members, so consumers that pack it run
# this before packing; tests may call it directly. It does not run during
# materialization.
require_omega_parser_entry_identity() {
  require_bound_identity "main.epsilon" \
    "$OMEGA_PATH_OMEGA_PARSER_ENTRY" "$OMEGA_PARSER_ENTRY_SIZE" \
    "$OMEGA_PARSER_ENTRY_SHA256" \
    "_recycling/tests/bootstrap/omega-parser/README.md"
}

# require_omega_outcome_entry_identity : the outcome gate's main.epsilon is
# the bound file. Same contract as require_omega_parser_entry_identity.
require_omega_outcome_entry_identity() {
  require_bound_identity "main.epsilon" \
    "$OMEGA_PATH_OMEGA_OUTCOME_ENTRY" "$OMEGA_OUTCOME_ENTRY_SIZE" \
    "$OMEGA_OUTCOME_ENTRY_SHA256" \
    "_recycling/tests/bootstrap/omega-outcome/README.md"
}

# require_omega_request_entry_identity : the request gate's main.epsilon is
# the bound file — the canonical OCREQ request entry, not an ad-hoc per-gate
# customer. Same contract as require_omega_parser_entry_identity.
require_omega_request_entry_identity() {
  require_bound_identity "main.epsilon" \
    "$OMEGA_PATH_OMEGA_REQUEST_ENTRY" "$OMEGA_REQUEST_ENTRY_SIZE" \
    "$OMEGA_REQUEST_ENTRY_SHA256" \
    "_recycling/tests/bootstrap/omega-request/README.md"
}

# require_omega_request_fixture_identity : the request gate's canonical
# sealed request is the bound byte stream. Same contract.
require_omega_request_fixture_identity() {
  require_bound_identity "request.bin" \
    "$OMEGA_PATH_OMEGA_REQUEST_FIXTURE" "$OMEGA_REQUEST_FIXTURE_SIZE" \
    "$OMEGA_REQUEST_FIXTURE_SHA256" \
    "_recycling/tests/bootstrap/omega-request/README.md"
}

# require_omega_executable_entries_identity : every entry the executable
# gate may select is the bound file. That gate's run.sh runs it before
# packing a customer; tests may call it directly. It is not part of the
# canonical closure and does not run during materialization. The bound set
# is enumerated here, not by scanning the directory, so an added or
# removed entry is a change to this record.
require_omega_executable_entries_identity() {
  for OMEGA_EXECUTABLE_ENTRY in \
    "main.epsilon $OMEGA_EXECUTABLE_MAIN_ENTRY_SIZE $OMEGA_EXECUTABLE_MAIN_ENTRY_SHA256" \
    "main_ocreq.epsilon $OMEGA_EXECUTABLE_OCREQ_ENTRY_SIZE $OMEGA_EXECUTABLE_OCREQ_ENTRY_SHA256" \
    "controls.epsilon $OMEGA_EXECUTABLE_CONTROLS_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_ENTRY_SHA256" \
    "controls_b.epsilon $OMEGA_EXECUTABLE_CONTROLS_B_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_B_ENTRY_SHA256" \
    "controls_c.epsilon $OMEGA_EXECUTABLE_CONTROLS_C_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_C_ENTRY_SHA256" \
    "controls_d.epsilon $OMEGA_EXECUTABLE_CONTROLS_D_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_D_ENTRY_SHA256" \
    "controls_e.epsilon $OMEGA_EXECUTABLE_CONTROLS_E_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_E_ENTRY_SHA256" \
    "controls_f.epsilon $OMEGA_EXECUTABLE_CONTROLS_F_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_F_ENTRY_SHA256" \
    "controls_g.epsilon $OMEGA_EXECUTABLE_CONTROLS_G_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_G_ENTRY_SHA256" \
    "controls_h.epsilon $OMEGA_EXECUTABLE_CONTROLS_H_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_H_ENTRY_SHA256" \
    "controls_i.epsilon $OMEGA_EXECUTABLE_CONTROLS_I_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_I_ENTRY_SHA256" \
    "controls_j.epsilon $OMEGA_EXECUTABLE_CONTROLS_J_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_J_ENTRY_SHA256"
  do
    set -- $OMEGA_EXECUTABLE_ENTRY
    require_bound_identity "$1" \
      "$OMEGA_PATH_OMEGA_EXECUTABLE_ENTRIES/$1" "$2" "$3" \
      "tests/bootstrap/interpreted/omega-executable/README.md" || return $?
  done
}

# require_omega_ocreq_entry_identity : the canonical OCREQ request entry —
# the Omega source D's request asks it to compile — is the bound file. The
# request entry is a separate input from the canonical closure and never
# part of the manifested members, so consumers that frame a request around
# it run this before packing; tests may call it directly. It is not part of
# the canonical closure and does not run during materialization. A digest
# here is an identity check on the request entry source; it is not a proof
# of the request's judgment.
require_omega_ocreq_entry_identity() {
  require_bound_identity "program.omg" \
    "$OMEGA_PATH_OMEGA_OCREQ_ENTRY" "$OMEGA_OCREQ_ENTRY_SIZE" \
    "$OMEGA_OCREQ_ENTRY_SHA256" \
    "tools/bootstrap/README.md"
}
