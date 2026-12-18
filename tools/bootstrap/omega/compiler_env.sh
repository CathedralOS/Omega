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
OMEGA_COMPILER_MANIFEST_SHA256=904757b89be770ba9eba05709fb2b89e468a1cca79239bb0f7a2e118ef325f62
OMEGA_COMPILER_PACKED_SIZE=4241093
OMEGA_COMPILER_PACKED_SHA256=c063e4fcdcc6462dd066c638211fbe7e9ddb90914bca0580a6633a5a11741ea6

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
OMEGA_PARSER_ENTRY_SIZE=197850
OMEGA_PARSER_ENTRY_SHA256=4ddff5eb35324dbaedeb1b3c87675bc79c53108ef04fc1783be1ccc50a2cff13
OMEGA_OUTCOME_ENTRY_SIZE=19712
OMEGA_OUTCOME_ENTRY_SHA256=55e2f17fa05f3ce88c62492218d6182df82a3149daa73e96fbfaaab8a7ef67a0
OMEGA_REQUEST_ENTRY_SIZE=4140
OMEGA_REQUEST_ENTRY_SHA256=f52f3bbde080b673f402a5e3ba31168ff66903aefb93cc5ba7562dbe489b149f
OMEGA_REQUEST_FIXTURE_SIZE=135
OMEGA_REQUEST_FIXTURE_SHA256=3273ea92c9ebf7b1f7a6768bd8cf786706744c559c29d84ee738af1f7968f6fd
OMEGA_EXECUTABLE_MAIN_ENTRY_SIZE=1769
OMEGA_EXECUTABLE_MAIN_ENTRY_SHA256=bace9f5a9c53b50e06a263717aaf52001f1da909c0ed4240faeea4a7f5480f0f
OMEGA_EXECUTABLE_OCREQ_ENTRY_SIZE=19141
OMEGA_EXECUTABLE_OCREQ_ENTRY_SHA256=090201d5057f5ff882546694094190c9789ea3f33d263969eef00cd0ffb6d299
OMEGA_EXECUTABLE_CONTROLS_ENTRY_SIZE=3561
OMEGA_EXECUTABLE_CONTROLS_ENTRY_SHA256=34b3d127ce2ac66d579e24f0bdc54c1de87e7353b4103bbdf446e0b4bbd807c8
OMEGA_EXECUTABLE_CONTROLS_B_ENTRY_SIZE=2826
OMEGA_EXECUTABLE_CONTROLS_B_ENTRY_SHA256=8da1f66e08d53eac3626ce4b32054b468d863b74ae98b10c3d677a210f9f861a
OMEGA_EXECUTABLE_CONTROLS_C_ENTRY_SIZE=2856
OMEGA_EXECUTABLE_CONTROLS_C_ENTRY_SHA256=4fa109fa4980fd28815ef66d112a2199f63b23a5c401f9c51e220389f84911a6
OMEGA_EXECUTABLE_CONTROLS_D_ENTRY_SIZE=2874
OMEGA_EXECUTABLE_CONTROLS_D_ENTRY_SHA256=2c9f887ad27ec4c44f711a421832cd1a8a606ea62c3f6c187b4bf00ca4d815ed
OMEGA_EXECUTABLE_CONTROLS_E_ENTRY_SIZE=2817
OMEGA_EXECUTABLE_CONTROLS_E_ENTRY_SHA256=3b849f35037467ec06a520029857d9d1ff0b6a69153259297cecbf70f5cbe148
OMEGA_EXECUTABLE_CONTROLS_F_ENTRY_SIZE=4487
OMEGA_EXECUTABLE_CONTROLS_F_ENTRY_SHA256=5b8cf40774b4363385833c5ab60526706df1453aee003d0fbe766fa8610d7d59
OMEGA_EXECUTABLE_CONTROLS_G_ENTRY_SIZE=3197
OMEGA_EXECUTABLE_CONTROLS_G_ENTRY_SHA256=2f509f0301fa358fd524c9aea1ec4a02d9e2a449fec9db82e43427ee23167c5b
OMEGA_EXECUTABLE_CONTROLS_H_ENTRY_SIZE=8386
OMEGA_EXECUTABLE_CONTROLS_H_ENTRY_SHA256=bd9b4b859b445bb85aaf1b6bf39869c3756d6e6096478c1644ed7dc4629a2444
OMEGA_EXECUTABLE_CONTROLS_I_ENTRY_SIZE=3776
OMEGA_EXECUTABLE_CONTROLS_I_ENTRY_SHA256=9949699e2cbe09335c8b71887f7ca97e86233f4474e542c5963fcd600381fc66
OMEGA_EXECUTABLE_CONTROLS_J_ENTRY_SIZE=5603
OMEGA_EXECUTABLE_CONTROLS_J_ENTRY_SHA256=aab5a0d89d66eb2cebabffc5d9b6d29dfabbe5a6151402a37329f02347a8dade

# D's OCREQ request entry: program.omg, the canonical Omega source the
# request names as D's compilation subject. The executable gate feeds it to
# the bound customer as sealed input after the packed compiler and entry
# bytes; other gates frame their own requests. Like the gate-local entries
# above it is a separate input from the manifested members, bound here so
# the canonical request's subject is an audited identity rather than a
# per-gate framing. The identical record lives in tools/bootstrap/README.md;
# the gate's own README record and run.sh/identity-gate wiring land with the
# omega-executable claim fence.
OMEGA_OCREQ_ENTRY_SIZE=184
OMEGA_OCREQ_ENTRY_SHA256=94630b5a9c95a026561ccf6e990039238e00edda5ef6946cf66f799ee8e8a2b9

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
