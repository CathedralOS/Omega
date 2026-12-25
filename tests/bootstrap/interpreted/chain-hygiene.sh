#!/usr/bin/env sh
# Repository-owner inventory regressions; no compiler execution is needed.
set -eu

TEST_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
GATE_DIR=$TEST_DIR
GATE_ENVS="alpha/seed_env.sh"
. "$TEST_DIR/../support/gate_env.sh"

command -v git >/dev/null 2>&1 || {
  echo "bootstrap owner inventory: skipped (git absent)"
  exit 0
}
resolve_omega_bin >/dev/null 2>&1 || {
  echo "bootstrap owner inventory: skipped (omega binary absent)"
  exit 0
}
SNAPSHOT_CHECKOUT_BIN=$(ensure_bootstrap_tool snapshot_checkout "$OMEGA_REPO_ROOT/tests/bootstrap/interpreted/snapshot_checkout") || exit $?
[ -x "$OMEGA_XTASK_BIN" ] || {
  echo "bootstrap owner inventory: xtask binary is not executable at $OMEGA_XTASK_BIN" >&2
  exit 1
}

FIXTURE_PARENT=$(mktemp -d)
trap 'rm -rf -- "$FIXTURE_PARENT"' EXIT HUP INT TERM
FIXTURE_ROOT="$FIXTURE_PARENT/repository"
mkdir "$FIXTURE_ROOT"
# Snapshot every tracked and untracked non-ignored file, including new source
# members and excluding deletions. No root list is spelled out: a new
# top-level owner tree enters the fixture with the rest of the checkout, so
# the cases below exercise it instead of silently missing it. This keeps the
# gate, path registry, manifests, and their bytes from one state.
SNAPSHOT_SRC_ARG=$OMEGA_REPO_ROOT
SNAPSHOT_DST_ARG=$FIXTURE_ROOT
if command -v cygpath >/dev/null 2>&1; then
  SNAPSHOT_SRC_ARG=$(cygpath -w "$SNAPSHOT_SRC_ARG")
  SNAPSHOT_DST_ARG=$(cygpath -w "$SNAPSHOT_DST_ARG")
fi
"$SNAPSHOT_CHECKOUT_BIN" "$SNAPSHOT_SRC_ARG" "$SNAPSHOT_DST_ARG"

expect_result() {
  expected=$1
  description=$2
  diagnostic=${3:-unexpected product source owners}
  if sh "$FIXTURE_ROOT/tools/bootstrap/check-chain-hygiene.sh" \
      > "$FIXTURE_PARENT/result" 2>&1; then
    actual=accepted
  else
    actual=rejected
  fi
  if [ "$actual" != "$expected" ]; then
    cat "$FIXTURE_PARENT/result" >&2
    echo "bootstrap owner inventory: $description was $actual" >&2
    exit 1
  fi
  if [ "$expected" = rejected ] && ! grep -Fq -- "$diagnostic" "$FIXTURE_PARENT/result"; then
    cat "$FIXTURE_PARENT/result" >&2
    echo "bootstrap owner inventory: $description did not report '$diagnostic'" >&2
    exit 1
  fi
}

# Exercise the packer directly so an outer inventory pin cannot hide a bad
# member check. Failed materializations must preserve the previous output.
closure=$FIXTURE_PARENT/closure
cp -R "$TEST_DIR/epsilon-source-closure" "$closure"
manifest=$closure/fixture.sources
packed=$FIXTURE_PARENT/packed
cat "$closure/first.epsilon" "$closure/second.epsilon" > "$FIXTURE_PARENT/expected"
"$OMEGA_XTASK_BIN" source-closure "$manifest" "$packed"
cmp "$packed" "$FIXTURE_PARENT/expected"

reject_closure() {
  if "$OMEGA_XTASK_BIN" source-closure "$manifest" "$packed" > "$FIXTURE_PARENT/result" 2>&1; then
    echo "source closure: accepted invalid fixture, expected $1" >&2
    exit 1
  fi
  grep -Fq "$1" "$FIXTURE_PARENT/result" || { cat "$FIXTURE_PARENT/result" >&2; exit 1; }
  cmp "$packed" "$FIXTURE_PARENT/expected"
  cp "$TEST_DIR/epsilon-source-closure/fixture.sources" "$manifest"
}

printf 'X' | dd of="$closure/first.epsilon" bs=1 conv=notrunc 2>/dev/null
reject_closure 'packed identity changed'
cp "$TEST_DIR/epsilon-source-closure/first.epsilon" "$closure/"
head -n 2 "$manifest" > "$FIXTURE_PARENT/header"
{ cat "$FIXTURE_PARENT/header"; printf 'member 60 second.epsilon\nmember 33 first.epsilon\n'; } > "$manifest"
reject_closure 'packed identity changed'
printf 'member 33 first.epsilon\n' >> "$manifest"
reject_closure 'duplicate member path'
printf 'member 1 ../escape.epsilon\n' >> "$manifest"
reject_closure 'noncanonical member path'
touch "$closure/unlisted.epsilon"
reject_closure 'source inventory differs'
rm "$closure/unlisted.epsilon"
printf 'member 1 x.epsilon\n' > "$manifest"
reject_closure 'manifest header'
sed '2d' "$TEST_DIR/epsilon-source-closure/fixture.sources" > "$manifest"
reject_closure 'missing or malformed packed identity'

# Construction must verify in a checkout without proof experiments, the
# Linux test launcher, or published route reports.
for optional in tests/bootstrap/proofs tests/bootstrap/linux_x86_64 wiki/development/bootstrap
do
  if [ -d "$FIXTURE_ROOT/$optional" ]; then
    mv "$FIXTURE_ROOT/$optional" "$FIXTURE_PARENT/${optional##*/}"
  fi
done
expect_result accepted 'archive without bootstrap experiments'

reconstruction=tests/bootstrap/interpreted/beta/compiler/reconstruction.sh
mv "$FIXTURE_ROOT/$reconstruction" "$FIXTURE_PARENT/reconstruction.sh"
expect_result rejected 'archive without Beta reconstruction' 'Beta reconstruction gate'
mv "$FIXTURE_PARENT/reconstruction.sh" "$FIXTURE_ROOT/$reconstruction"

reject_list_member() {
  listing=$FIXTURE_ROOT/bootstrap/$1
  cp "$listing" "$FIXTURE_PARENT/original.list"
  printf '%s\n' "$2" >> "$listing"
  expect_result rejected "$3" "$1: $2"
  mv "$FIXTURE_PARENT/original.list" "$listing"
}

reject_list_member delta/interpreter/sources.list \
  ../../tests/bootstrap/interpreted/delta/staged-compiler/development_driver.gamma \
  'archive importing a Gamma test through the Delta interpreter list'
reject_list_member epsilon/compiler/compiler.parts README.md \
  'archive treating compiler documentation as Delta source'

mkdir -p "$FIXTURE_ROOT/source/retired/empty" \
  "$FIXTURE_ROOT/bootstrap/retired/empty"
expect_result accepted 'archive with empty owner directories'
touch "$FIXTURE_ROOT/source/retired/unexpected.source"
expect_result rejected 'archive with alternate source owner'
rm "$FIXTURE_ROOT/source/retired/unexpected.source"

touch "$FIXTURE_ROOT/bootstrap/retired/unexpected.source"
expect_result rejected 'archive with a route as a source owner' 'unexpected bootstrap owners'
rm "$FIXTURE_ROOT/bootstrap/retired/unexpected.source"
# New implementations belong to the language they execute. Their private
# manifests enter an omission audit when a route declares those inputs.
mkdir -p "$FIXTURE_ROOT/bootstrap/delta/peer"
printf 'member 1 omega-rust/peer.seed\n' > "$FIXTURE_ROOT/bootstrap/delta/peer/compiler.sources"
expect_result accepted 'archive with independent bootstrap peer'

for script in check.py run.sh
do
  touch "$FIXTURE_ROOT/bootstrap/delta/peer/$script"
  expect_result rejected "host script in a bootstrap peer" 'host scripts belong outside bootstrap/'
  rm "$FIXTURE_ROOT/bootstrap/delta/peer/$script"
done

for rung in alpha beta
do
  mkdir "$FIXTURE_ROOT/bootstrap/$rung/nested"
  expect_result rejected "nested directory in $rung" 'flat rung contains subdirectories'
  rmdir "$FIXTURE_ROOT/bootstrap/$rung/nested"
done
git -C "$FIXTURE_ROOT" init -q
git -C "$FIXTURE_ROOT" config core.longpaths true
git -C "$FIXTURE_ROOT" add .
expect_result accepted 'checkout with empty owner directories'
reject_list_member epsilon/compiler/runtime/pure.parts runtime/absent.delta \
  'checkout with a missing pure runtime member'
external=../../../tests/bootstrap/interpreted/delta
link=$FIXTURE_ROOT/bootstrap/epsilon/compiler/fixture
case "$(uname -s)" in
  MINGW*|MSYS*) member_dir=$external ;; # Git Bash can copy a directory instead of linking it.
  *) ln -s "$external" "$link"; member_dir=fixture ;;
esac
reject_list_member epsilon/compiler/runtime/storage.parts "$member_dir/interpreter_values.delta" \
  'checkout importing an external Delta test source'
if [ -L "$link" ]; then rm "$link"; fi

touch "$FIXTURE_ROOT/source/retired/.DS_Store" \
  "$FIXTURE_ROOT/bootstrap/retired/.DS_Store"
expect_result accepted 'checkout with ignored local artifacts'
printf 'peer source\n' > "$FIXTURE_ROOT/bootstrap/delta/peer/new.source"
expect_result accepted 'untracked independent bootstrap peer member'
git -C "$FIXTURE_ROOT" add bootstrap/delta/peer/new.source
expect_result accepted 'staged independent bootstrap peer member'
for tree in source bootstrap
do
  case "$tree" in
    source) owner_error='unexpected product source owners' ;;
    bootstrap) owner_error='unexpected bootstrap owners' ;;
  esac
  touch "$FIXTURE_ROOT/$tree/retired/unexpected.source"
  expect_result rejected "untracked alternate $tree owner" "$owner_error"
  git -C "$FIXTURE_ROOT" add "$tree/retired/unexpected.source"
  expect_result rejected "staged alternate $tree owner" "$owner_error"
  rm "$FIXTURE_ROOT/$tree/retired/unexpected.source"
  expect_result accepted "working copy after removal of alternate $tree owner"
  git -C "$FIXTURE_ROOT" rm -q --cached "$tree/retired/unexpected.source"
done

# Corrupt one bound input at a time and require its own diagnostic.
reject_changed_input() {
  relative=${1#"$OMEGA_REPO_ROOT/"}
  printf 'x' >> "$FIXTURE_ROOT/$relative"
  expect_result rejected "changed $relative" "${2:-${relative##*/}}"
  git -C "$FIXTURE_ROOT" checkout -- "$relative"
}

reject_missing_input() {
  relative=${1#"$OMEGA_REPO_ROOT/"}
  rm "$FIXTURE_ROOT/$relative"
  expect_result rejected "missing $relative" "${2:-${relative##*/}}"
  git -C "$FIXTURE_ROOT" checkout -- "$relative"
}

reject_changed_input "$OMEGA_PATH_ALPHA/$ALPHA_SEED"
reject_changed_input "$OMEGA_PATH_BETA_COMPILER_TAPE"
reject_changed_input "$OMEGA_PATH_GAMMA_EVALUATOR_SOURCE"
extra_tape=$FIXTURE_ROOT/bootstrap/gamma/interpreter/derived.tape
printf 'unexpected' > "$extra_tape"
expect_result rejected 'derived tape in the source tree' 'bootstrap tapes differ'
rm -f "$extra_tape"
reject_missing_input "$OMEGA_PATH_DELTA_COMPILER_DEVELOPMENT_ENTRY"
reject_missing_input "$OMEGA_PATH_DELTA_LOWERING_PLAN_DRIVER"
reject_changed_input "$OMEGA_PATH_EPSILON_EVALUATOR_ENTRY"
reject_changed_input "$OMEGA_PATH_EPSILON_RUNTIME_INVARIANTS_CONTROLS_SOURCES" 'runtime_invariants.delta.sources'
reject_missing_input "$OMEGA_PATH_OMEGA_PARSER_ENTRY"
reject_missing_input "$OMEGA_PATH_OMEGA_EXECUTABLE_ENTRIES/matrix/controls_b.epsilon"

# The old positive pin belongs to the implicit-discard refusal case.
subject=tests/bootstrap/conformance/omega/program.omg
cp "$FIXTURE_ROOT/tests/bootstrap/conformance/omega/values/implicit_discard.omg" "$FIXTURE_ROOT/$subject"
expect_result rejected 'implicit discard substituted for the canonical request' 'program.omg'
git -C "$FIXTURE_ROOT" checkout -- "$subject"

git -C "$FIXTURE_ROOT" add -f source/retired/.DS_Store
expect_result rejected 'tracked file matching an ignore pattern'
git -C "$FIXTURE_ROOT" rm -q --cached source/retired/.DS_Store
rm "$FIXTURE_ROOT/source/retired/.DS_Store"
expect_result accepted 'clean checkout once the retired owner is removed'

# Rust-producer omission: no produced closure's declared dependency set may
# carry a Rust producer artifact, a toolchain build step or a checkout-derived path.
mkdir -p "$FIXTURE_ROOT/tools/bootstrap/omega"
printf 'cargo build --release\n' > "$FIXTURE_ROOT/tools/bootstrap/omega/forged_env.sh"
expect_result rejected 'bootstrap step invoking the Rust toolchain' \
  'produced closure carries the Rust producer'
rm "$FIXTURE_ROOT/tools/bootstrap/omega/forged_env.sh"
cp "$FIXTURE_ROOT/bootstrap/omega/compiler/omega_compiler.epsilon.sources" \
  "$FIXTURE_PARENT/omega_compiler.epsilon.sources"
for producer in source-rust omega-rust-v2 omega-rust
do
  printf 'cat "%s/forged.epsilon"\n' "$producer" > "$FIXTURE_ROOT/tools/bootstrap/omega/forged_env.sh"
  expect_result rejected "bootstrap step reading $producer/" \
    "producer-build-step: step references Rust producer: $producer/forged.epsilon"
  rm "$FIXTURE_ROOT/tools/bootstrap/omega/forged_env.sh"

  printf 'member 1 %s/forged.epsilon\n' "$producer" \
    >> "$FIXTURE_ROOT/bootstrap/omega/compiler/omega_compiler.epsilon.sources"
  expect_result rejected "manifest member inside $producer/" \
    "producer-artifact: member is inside $producer/: $producer/forged.epsilon"
  cp "$FIXTURE_PARENT/omega_compiler.epsilon.sources" \
    "$FIXTURE_ROOT/bootstrap/omega/compiler/omega_compiler.epsilon.sources"
done
expect_result accepted 'restored manifests omit the Rust producer again'

echo 'bootstrap owner inventory: archive, checkout, peer, flat-layout, gate-prefix, and Rust-producer omission cases pass'
