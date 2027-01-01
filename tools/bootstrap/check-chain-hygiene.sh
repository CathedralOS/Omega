#!/usr/bin/env sh
# Check language owners, the selected construction artifacts and their dependencies.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
OMEGA_REPO_ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/../.." && pwd -P)
. "$SCRIPT_DIR/paths.sh"
. "$SCRIPT_DIR/beta/artifact_env.sh"
. "$SCRIPT_DIR/delta/compiler_env.sh"
. "$SCRIPT_DIR/epsilon/evaluator_env.sh"
. "$SCRIPT_DIR/omega/compiler_env.sh"

if [ ! -x "$OMEGA_XTASK_BIN" ]; then
  echo "bootstrap chain topology: xtask binary is not executable at $OMEGA_XTASK_BIN" >&2
  exit 1
fi

fail() {
  echo "bootstrap paths: $*" >&2
  exit 1
}

owner_roots() {
  # Empty relocation leftovers and ignored local artifacts are not owners.
  # Include untracked source so a new alternate owner fails before staging.
  if [ -e "$OMEGA_REPO_ROOT/.git" ] &&
      git -C "$OMEGA_REPO_ROOT" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    inventory=$(git -C "$OMEGA_REPO_ROOT" ls-files -t \
      --cached --deleted --others --exclude-standard -- "$1") ||
      fail "cannot inventory $1 owners"
    # With --cached --deleted Git reports a missing file twice: once in the
    # index and once tagged R. Keep path spellings intact, including Git quoting.
    owner_files=$(printf '%s\n' "$inventory" | awk '
      /^R / { removed[substr($0, 3)] = 1; next }
      { files[substr($0, 3)] = 1 }
      END { for (f in files) if (!(f in removed)) print f }
    ')
  else
    # Source archives remain checkable without Git metadata or a Git binary.
    owner_files=$(find "$OMEGA_REPO_ROOT/$1" -mindepth 2 ! -type d -print | \
      sed "s#^$OMEGA_REPO_ROOT/##")
  fi
  printf '%s\n' "$owner_files" | awk -F/ 'NF >= 3 { print $2 }' | sort -u
}

host_scripts=$(find "$OMEGA_PATH_BOOTSTRAP" ! -type d \
  \( -name '*.py' -o -name '*.sh' -o -name '*.ps1' \) -print)
[ -z "$host_scripts" ] || fail "host scripts belong outside bootstrap/: $host_scripts"

for required in \
  "$OMEGA_PATH_ALPHA" \
  "$OMEGA_PATH_BETA" \
  "$OMEGA_PATH_BETA_COMPILER" \
  "$OMEGA_PATH_GAMMA" \
  "$OMEGA_PATH_GAMMA_EVALUATOR" \
  "$OMEGA_PATH_GAMMA/compiler/alpha" \
  "$OMEGA_PATH_GAMMA/compiler/linux_x86_64" \
  "$OMEGA_PATH_DELTA" \
  "$OMEGA_PATH_DELTA_COMPILER" \
  "$OMEGA_PATH_EPSILON" \
  "$OMEGA_PATH_EPSILON_EVALUATOR" \
  "$OMEGA_PATH_EPSILON_COMPILER" \
  "$OMEGA_PATH_OMEGA" \
  "$OMEGA_PATH_OMEGA_COMPILER" \
  "$OMEGA_REPO_ROOT/source/library" \
  "$OMEGA_REPO_ROOT/source/subsystems/compiler/source-to-chi"
do
  [ -d "$required" ] || fail "required owner is absent: $required"
done

[ -f "$OMEGA_PATH_BETA_COMPILER_SOURCE" ] ||
  fail "Beta compiler source is absent"
[ -f "$OMEGA_PATH_BETA_COMPILER_TAPE" ] ||
  fail "Beta compiler tape is absent"
[ -f "$OMEGA_PATH_GAMMA_EVALUATOR_SOURCE" ] ||
  fail "Beta-written Gamma evaluator source is absent"
[ -f "$OMEGA_PATH_DELTA_COMPILER_SOURCE" ] ||
  fail "Gamma-authored staged Delta compiler entry is absent"
[ -f "$OMEGA_PATH_DELTA_COMPILER_SOURCES" ] ||
  fail "Gamma-authored staged Delta compiler source manifest is absent"
[ -f "$OMEGA_PATH_DELTA_COMPILER_COMPOSED" ] ||
  fail "staged Delta composed identity is absent"
[ -f "$OMEGA_PATH_DELTA_COMPILER_SUPPORT_SOURCES" ] ||
  fail "Delta support-member source manifest is absent"
[ -x "$OMEGA_REPO_ROOT/tools/bootstrap/check-chain-hygiene.sh" ] ||
  fail "bootstrap topology gate is not executable"
[ -x "$OMEGA_REPO_ROOT/tests/bootstrap/interpreted/alpha-beta-edge.sh" ] ||
  fail "Alpha-to-Beta edge gate is not executable"
[ -x "$OMEGA_REPO_ROOT/tests/bootstrap/interpreted/beta/compiler/reconstruction.sh" ] ||
  fail "Beta reconstruction gate is not executable"
xtask_usage=$("$OMEGA_XTASK_BIN") ||
  fail "xtask binary did not report its commands"
printf '%s\n' "$xtask_usage" | grep -q 'gamma-invoke' ||
  fail "Gamma atomic invocation plumbing is absent from xtask"
[ -f "$OMEGA_PATH_BETA/LANGUAGE.md" ] || fail "Beta contract is absent"
[ -f "$OMEGA_PATH_GAMMA/LANGUAGE.md" ] || fail "Gamma contract is absent"
[ -f "$OMEGA_PATH_GAMMA_EVALUATOR/COMPOSED_ARTIFACT.md" ] ||
  fail "Gamma composed-artifact contract is absent"
[ -f "$OMEGA_PATH_DELTA/LANGUAGE.md" ] || fail "Delta contract is absent"
[ -f "$OMEGA_PATH_EPSILON/LANGUAGE.md" ] || fail "Epsilon contract is absent"
[ -f "$OMEGA_PATH_EPSILON_EVALUATOR_SOURCES" ] ||
  fail "Delta-written Epsilon evaluator source manifest is absent"
[ -f "$OMEGA_PATH_OMEGA_COMPILER_SOURCES" ] ||
  fail "Epsilon-written Omega compiler source manifest is absent"

# These ordered lists assemble source across directories within one language.
# Check the physical parent as well as the suffix so a link cannot import a
# test fixture or a host file under an apparently local source name.
check_source_list() (
  owner=$1
  base=$2
  name=$3
  list=$base/$name
  suffix=$4
  LC_ALL=C
  export LC_ALL
  owned_file() {
    [ -f "$1" ] && [ ! -L "$1" ] || return 1
    parent=$(CDPATH= cd -P -- "${1%/*}" && pwd -P) || return 1
    case "$parent/" in "$owner/"*) return 0 ;; *) return 1 ;; esac
  }

  owned_file "$list" || fail "missing or misplaced source list: $list"
  count=0
  while IFS= read -r member || [ -n "$member" ]; do
    case "$member" in
      '') case "$name" in *.parts) continue ;; esac ;;
      @module|@entry) case "$name" in runtime/*.parts) continue ;; esac ;;
    esac
    case "$member" in
      /*|*\\*|*:*|*[![:graph:]]*) fail "invalid source list member in $list: $member" ;;
      *."$suffix") ;;
      *) fail "invalid source list member in $list: $member" ;;
    esac
    owned_file "$base/$member" || fail "missing or misplaced source list member in $list: $member"
    count=$((count + 1))
  done < "$list"
  [ "$count" -gt 0 ] || fail "empty source list: $list"
)

check_source_list "$OMEGA_PATH_DELTA" "$OMEGA_PATH_DELTA" interpreter/sources.list gamma
for list in compiler.parts runtime/pure.parts runtime/storage.parts; do
  check_source_list "$OMEGA_PATH_EPSILON" "$OMEGA_PATH_EPSILON_COMPILER" "$list" delta
done

for flat_rung in "$OMEGA_PATH_ALPHA" "$OMEGA_PATH_BETA"
do
  nested_directories=$(find "$flat_rung" -mindepth 1 -type d -print)
  [ -z "$nested_directories" ] || fail "flat rung contains subdirectories: $nested_directories"
done
printf '%s\n' "$xtask_usage" | grep -q 'source-closure' ||
  fail "source-closure materializer is absent from xtask"
printf '%s\n' "$xtask_usage" | grep -q 'alpha-forge' ||
  fail "Alpha Windows listing forge is absent from xtask"
[ -x "$OMEGA_REPO_ROOT/tests/bootstrap/interpreted/source-closure.sh" ] ||
  fail "source-closure gate is not executable"
for entry in build.omg product.omg main.omg; do
  [ -f "$OMEGA_REPO_ROOT/source/application/$entry" ] || fail "Omega application lacks $entry"
done

for beta_source in \
  "$OMEGA_PATH_BETA_COMPILER_SOURCE" \
  "$OMEGA_PATH_GAMMA_EVALUATOR_SOURCE"
do
  uncommented_targets=$(grep -En \
    '^[[:space:]]*(jmp|jz|jnz|jlt|jeq|call)[[:space:]].*0x[0-9a-f]+[[:space:]]*$' \
    "$beta_source" || true)
  [ -z "$uncommented_targets" ] ||
    fail "selected Beta control target lacks a compact label comment: $uncommented_targets"
done

for retired in \
  "$OMEGA_REPO_ROOT/tools/alpha" \
  "$OMEGA_REPO_ROOT/bootstrap/alpha/checker" \
  "$OMEGA_REPO_ROOT/tests/proof-checker" \
  "$OMEGA_REPO_ROOT/tools/bootstrap/proof-checker"
do
  [ ! -e "$retired" ] || fail "retired owner remains: $retired"
done
# The retired Epsilon packer name stays rejected. The glob is the whole name,
# so a checkout that restores the file fails here.
for retired in "$OMEGA_REPO_ROOT/tools/bootstrap/epsilon"/materialize_source_closure*
do
  [ -e "$retired" ] || continue
  fail "retired owner remains: $retired"
done

tracked_source_roots=$(owner_roots source)
expected_source_roots='application
foundation
library
subsystems'
[ "$tracked_source_roots" = "$expected_source_roots" ] ||
  fail "unexpected product source owners: $tracked_source_roots"

# Each bootstrap source directory belongs to a language.
bootstrap_owners=$(owner_roots bootstrap)
expected_bootstrap_owners='alpha
beta
delta
epsilon
gamma
omega'
[ "$bootstrap_owners" = "$expected_bootstrap_owners" ] ||
  fail "unexpected bootstrap owners: $bootstrap_owners"

tracked_compiler_sources=$(find \
  "$OMEGA_PATH_BETA_COMPILER" "$OMEGA_PATH_DELTA_COMPILER" \
  "$OMEGA_PATH_EPSILON_EVALUATOR" \
  -type f -name '*compiler.*' -print | \
  sed "s#^$OMEGA_REPO_ROOT/##" | \
  grep -E '/[^/]*compiler\.(beta|gamma|delta|epsilon|omg)$' | sort || true)
expected_compiler_sources='bootstrap/beta/beta_compiler.beta
bootstrap/delta/compiler/delta_compiler.gamma
bootstrap/epsilon/language/interpreter/epsilon_compiler.delta'
[ "$tracked_compiler_sources" = "$expected_compiler_sources" ] ||
  fail "compiler source exists outside selected edges"

# A produced closure's declared dependencies omit Rust producer artifacts,
# toolchain build steps and checkout-derived paths. Audit manifest members and
# bootstrap invocations before checking byte identity so a forged dependency
# reports its source. This developer-only gate is outside the construction.
sh "$OMEGA_REPO_ROOT/tools/rust_producer_omission.sh" ||
  fail "produced closure carries the Rust producer"

# The enumerated compiler sources must be exactly the bound chain artifacts:
# each require_* check binds the canonical entry, manifest, every member, the
# packed closure, and the composed record to the audited edge records, and
# refuses before any consumer could pack a substituted manifest.
require_alpha_seed_identity "$OMEGA_PATH_ALPHA/$ALPHA_SEED"
require_beta_compiler_identity
require_gamma_evaluator_identity
require_delta_compiler_identity
require_epsilon_evaluator_identity
require_epsilon_evaluator_entry_identity
require_omega_compiler_identity

# Gate tests own their observations. Check their input files and closures here.
for input in \
  "$OMEGA_PATH_DELTA_COMPILER_DEVELOPMENT_ENTRY" \
  "$OMEGA_PATH_DELTA_LOWERING_PLAN_DRIVER" \
  "$OMEGA_PATH_DELTA_NORMALIZATION_DRIVER" \
  "$OMEGA_PATH_EPSILON_EXECUTION_DRIVER" \
  "$OMEGA_PATH_EPSILON_CHECKING_DRIVER" \
  "$OMEGA_PATH_EPSILON_ARRAY_STORAGE_DRIVER" \
  "$OMEGA_PATH_OMEGA_PARSER_ENTRY" \
  "$OMEGA_PATH_OMEGA_OUTCOME_ENTRY" \
  "$OMEGA_PATH_OMEGA_REQUEST_ENTRY" \
  "$OMEGA_PATH_OMEGA_REQUEST_FIXTURE" \
  "$OMEGA_PATH_OMEGA_COMPILER_REQUEST_ENTRY"
do
  [ -f "$input" ] && [ -s "$input" ] && [ ! -L "$input" ] ||
    fail "missing or misplaced test input: $input"
done
require_omega_executable_entries

# The smoke program and the implicit-discard refusal must be distinct.
refusal=$OMEGA_PATH_OMEGA_EXECUTABLE_ENTRIES/values/implicit_discard.omg
[ -f "$refusal" ] && [ -s "$refusal" ] && [ ! -L "$refusal" ] ||
  fail "missing or misplaced test input: $refusal"
if cmp -s "$OMEGA_PATH_OMEGA_COMPILER_REQUEST_ENTRY" "$refusal"; then
  fail "program.omg duplicates the implicit-discard refusal"
else
  [ "$?" -eq 1 ] || fail "cannot compare program.omg with the implicit-discard refusal"
fi

check_control_sources() (
  output=$(mktemp -d) || exit 1
  trap 'rm -rf -- "$output"' EXIT
  for manifest in \
    "$OMEGA_PATH_DELTA_INTERNAL_BOUNDARY_CONTROLS_SOURCES" \
    "$OMEGA_PATH_DELTA_EMISSION_CONTROLS_SOURCES" \
    "$OMEGA_PATH_EPSILON_CHECKING_INVARIANTS_CONTROLS_SOURCES" \
    "$OMEGA_PATH_EPSILON_RUNTIME_INVARIANTS_CONTROLS_SOURCES" \
    "$OMEGA_PATH_EPSILON_RUNTIME_REFERENCES_CONTROLS_SOURCES" \
    "$OMEGA_PATH_EPSILON_SOURCE_VIEWS_CONTROLS_SOURCES"
  do
    bootstrap_xtask source-closure "$manifest" "$output/controls" || fail "invalid controls: $manifest"
  done
)
check_control_sources

# Inventory every tape, including evaluator tapes and future compiler outputs.
# Only regular files checked by the edge identities above belong here.
tapes=$(find "$OMEGA_PATH_BOOTSTRAP" -name '*.tape' ! -type d -print) ||
  fail "cannot inventory bootstrap tapes"
tapes=$(printf '%s\n' "$tapes" | LC_ALL=C sort)
[ "$tapes" = "$OMEGA_PATH_BETA_COMPILER_TAPE" ] ||
  fail "bootstrap tapes differ from bound edges: $tapes"
[ ! -L "$OMEGA_PATH_BETA_COMPILER_TAPE" ] || fail "bound tape is a symbolic link: $tapes"

stale_paths=$(grep -RInE \
  --exclude-dir=target --exclude-dir=build \
  --exclude=check-chain-hygiene.sh \
  'tools/alpha(/|$)|tools/bootstrap/proof-checker(/|$)|bootstrap/alpha/checker|tests/proof-checker|omega_compiler\.delta|\.alphaasm|alpha_tape_assembler|Alpha Tape Assembly|beta_evaluator|BETAREQ|OMEGA_PATH_ALPHA_TAPE|OMEGA_PATH_BETA_EVALUATOR|tools/bootstrap/epsilon/materialize_source_closure|OMEGA_PATH_EPSILON_COMPILER_SOURCE([^S]|$)' \
  "$OMEGA_PATH_BOOTSTRAP" "$OMEGA_REPO_ROOT/source" "$OMEGA_REPO_ROOT/tests" \
  "$OMEGA_REPO_ROOT/tools" "$OMEGA_REPO_ROOT/wiki" \
  "$OMEGA_REPO_ROOT/README.md" || true)
[ -z "$stale_paths" ] || fail "retired live path or identity remains: $stale_paths"

for bootstrap_source in \
  "$OMEGA_PATH_BETA_COMPILER_SOURCE" \
  "$OMEGA_PATH_BETA/LANGUAGE.md" \
  "$OMEGA_PATH_GAMMA/LANGUAGE.md" \
  "$OMEGA_PATH_GAMMA_EVALUATOR/COMPOSED_ARTIFACT.md" \
  "$OMEGA_PATH_GAMMA_EVALUATOR_SOURCE" \
  "$OMEGA_PATH_DELTA/LANGUAGE.md" \
  "$OMEGA_PATH_DELTA_COMPILER_SOURCE" \
  "$OMEGA_PATH_DELTA_COMPILER_COMPOSED" \
  "$OMEGA_PATH_DELTA_COMPILER_SUPPORT_SOURCES" \
  "$OMEGA_PATH_DELTA_COMPILER_SUPPORT/bytes.gamma" \
  "$OMEGA_PATH_DELTA_COMPILER_SUPPORT/conformance.gamma" \
  "$OMEGA_PATH_DELTA_COMPILER_SUPPORT/adapter.gamma"
do
  if ! od -An -tu1 -v "$bootstrap_source" | awk '
    {
      for (i = 1; i <= NF; i++) {
        b = $i + 0
        if (b != 9 && b != 10 && b != 13 && (b < 32 || b > 126)) exit 1
      }
    }
  '; then
    fail "bootstrap source contains a forbidden byte: $bootstrap_source"
  fi
done

printf '%s\n' 'bootstrap chain topology and path hygiene OK'
