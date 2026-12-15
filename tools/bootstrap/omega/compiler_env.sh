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
# bootstrap/omega/compiler/REFERENCE.md. A digest here is an identity check that the
# bytes being materialized are the bound ones; it is not a proof that D
# implements Omega. Changing a member or the manifest invalidates the
# dependent evidence and must update every record.
OMEGA_COMPILER_MANIFEST_SIZE=14049
OMEGA_COMPILER_MANIFEST_SHA256=14fc302062ef61cad6ad66f66a836dd46db6014540557ada998c6955cf90ccde
OMEGA_COMPILER_PACKED_SIZE=3719923
OMEGA_COMPILER_PACKED_SHA256=cf953599d50ae0f349f347e3d9ab04b31c844582072035565fc20692e5a6e0b5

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
OMEGA_PARSER_ENTRY_SIZE=198120
OMEGA_PARSER_ENTRY_SHA256=7494b78f895e8b15a61cdc213f5c10038877105010b0899bea9e978675ee71dd
OMEGA_OUTCOME_ENTRY_SIZE=19720
OMEGA_OUTCOME_ENTRY_SHA256=d73f6c2f1b055119c3d401392d92a15ab60f304aa6b09d19553f0a8a42fe8482
OMEGA_REQUEST_ENTRY_SIZE=4140
OMEGA_REQUEST_ENTRY_SHA256=f52f3bbde080b673f402a5e3ba31168ff66903aefb93cc5ba7562dbe489b149f
OMEGA_REQUEST_FIXTURE_SIZE=135
OMEGA_REQUEST_FIXTURE_SHA256=3273ea92c9ebf7b1f7a6768bd8cf786706744c559c29d84ee738af1f7968f6fd
OMEGA_EXECUTABLE_MAIN_ENTRY_SIZE=1773
OMEGA_EXECUTABLE_MAIN_ENTRY_SHA256=b00055a485ceea91c7a9da3d2f67300781cd2b26f0622d6f06b4605b74d58610
OMEGA_EXECUTABLE_OCREQ_ENTRY_SIZE=19153
OMEGA_EXECUTABLE_OCREQ_ENTRY_SHA256=60bf9cecc88d541ed7772c5d20dc4c8327192479aa05a3cd0c7b56957e226538
OMEGA_EXECUTABLE_CONTROLS_ENTRY_SIZE=3565
OMEGA_EXECUTABLE_CONTROLS_ENTRY_SHA256=4cfbf5e948782e914c31b30655cf78ca79bb9353024261b61402b1bb0f6c6fac
OMEGA_EXECUTABLE_CONTROLS_B_ENTRY_SIZE=2830
OMEGA_EXECUTABLE_CONTROLS_B_ENTRY_SHA256=92beaa488636420bc7596f7415384839c3701c30d4bdbcdbe033b8c9166a3f07
OMEGA_EXECUTABLE_CONTROLS_C_ENTRY_SIZE=2860
OMEGA_EXECUTABLE_CONTROLS_C_ENTRY_SHA256=4e23cb403427b9e96c395315e7a1f9d167214669c0fce07faf66f92478b84399
OMEGA_EXECUTABLE_CONTROLS_D_ENTRY_SIZE=2878
OMEGA_EXECUTABLE_CONTROLS_D_ENTRY_SHA256=a75723d53d4366d8eba8b86ee9ce6401b01c82418cadb5f5fae64c1e2353dd08
OMEGA_EXECUTABLE_CONTROLS_E_ENTRY_SIZE=2821
OMEGA_EXECUTABLE_CONTROLS_E_ENTRY_SHA256=9a4d7838d911e30847c8cc22af663b3a03cb2482088dc528faee25b9400fa690
OMEGA_EXECUTABLE_CONTROLS_F_ENTRY_SIZE=4491
OMEGA_EXECUTABLE_CONTROLS_F_ENTRY_SHA256=cf7dd51f28fcd56a3f0e18733bc01990e9a1acc439023fa48e15a651d59cffe7
OMEGA_EXECUTABLE_CONTROLS_G_ENTRY_SIZE=3201
OMEGA_EXECUTABLE_CONTROLS_G_ENTRY_SHA256=74a92e41fca2c8c7faf5b593752ed276fa25434058fcd4bfcf9f591bf637c97a
OMEGA_EXECUTABLE_CONTROLS_H_ENTRY_SIZE=8390
OMEGA_EXECUTABLE_CONTROLS_H_ENTRY_SHA256=3b751d84fc3c60a1fe10b6c3377ab89f1e1cbdb7338b8e4cced79f6f2f06144d
OMEGA_EXECUTABLE_CONTROLS_I_ENTRY_SIZE=3780
OMEGA_EXECUTABLE_CONTROLS_I_ENTRY_SHA256=8db11826d19b81e865a0be017c65ab986608152fa3c502ab0bb16147c1238f8a
OMEGA_EXECUTABLE_CONTROLS_J_ENTRY_SIZE=5607
OMEGA_EXECUTABLE_CONTROLS_J_ENTRY_SHA256=5a003291395b9138a33b0dd491f5fbed88966b9ebdc7aa823a800c5ec5f952f2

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
    "bootstrap/omega/compiler/REFERENCE.md" || return $?
  require_packed_closure_identity "$OMEGA_PATH_OMEGA_COMPILER_SOURCES" compiler.epsilon \
    "$OMEGA_COMPILER_PACKED_SIZE" "$OMEGA_COMPILER_PACKED_SHA256" \
    "bootstrap/omega/compiler/REFERENCE.md" "canonical Omega D closure" "Omega D source closure"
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
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/omega-parser/README.md"
}

# require_omega_outcome_entry_identity : the outcome gate's main.epsilon is
# the bound file. Same contract as require_omega_parser_entry_identity.
require_omega_outcome_entry_identity() {
  require_bound_identity "main.epsilon" \
    "$OMEGA_PATH_OMEGA_OUTCOME_ENTRY" "$OMEGA_OUTCOME_ENTRY_SIZE" \
    "$OMEGA_OUTCOME_ENTRY_SHA256" \
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/omega-outcome/README.md"
}

# require_omega_request_entry_identity : the request gate's main.epsilon is
# the bound file — the canonical OCREQ request entry, not an ad-hoc per-gate
# customer. Same contract as require_omega_parser_entry_identity.
require_omega_request_entry_identity() {
  require_bound_identity "main.epsilon" \
    "$OMEGA_PATH_OMEGA_REQUEST_ENTRY" "$OMEGA_REQUEST_ENTRY_SIZE" \
    "$OMEGA_REQUEST_ENTRY_SHA256" \
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/omega-request/README.md"
}

# require_omega_request_fixture_identity : the request gate's canonical
# sealed request is the bound byte stream. Same contract.
require_omega_request_fixture_identity() {
  require_bound_identity "request.bin" \
    "$OMEGA_PATH_OMEGA_REQUEST_FIXTURE" "$OMEGA_REQUEST_FIXTURE_SIZE" \
    "$OMEGA_REQUEST_FIXTURE_SHA256" \
    "https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/omega-request/README.md"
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
    "matrix/controls.epsilon $OMEGA_EXECUTABLE_CONTROLS_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_ENTRY_SHA256" \
    "matrix/controls_b.epsilon $OMEGA_EXECUTABLE_CONTROLS_B_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_B_ENTRY_SHA256" \
    "matrix/controls_c.epsilon $OMEGA_EXECUTABLE_CONTROLS_C_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_C_ENTRY_SHA256" \
    "matrix/controls_d.epsilon $OMEGA_EXECUTABLE_CONTROLS_D_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_D_ENTRY_SHA256" \
    "matrix/controls_e.epsilon $OMEGA_EXECUTABLE_CONTROLS_E_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_E_ENTRY_SHA256" \
    "matrix/controls_f.epsilon $OMEGA_EXECUTABLE_CONTROLS_F_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_F_ENTRY_SHA256" \
    "matrix/controls_g.epsilon $OMEGA_EXECUTABLE_CONTROLS_G_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_G_ENTRY_SHA256" \
    "matrix/controls_h.epsilon $OMEGA_EXECUTABLE_CONTROLS_H_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_H_ENTRY_SHA256" \
    "matrix/controls_i.epsilon $OMEGA_EXECUTABLE_CONTROLS_I_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_I_ENTRY_SHA256" \
    "matrix/controls_j.epsilon $OMEGA_EXECUTABLE_CONTROLS_J_ENTRY_SIZE $OMEGA_EXECUTABLE_CONTROLS_J_ENTRY_SHA256"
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
