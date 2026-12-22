#!/bin/bash

# One-shot, idempotent bootstrap for a fresh Linux or macOS host so an agent
# can build and test Omega immediately.
#
# Fresh cloud containers ship with a generic Rust install but lack our pinned
# nightly (`rust-toolchain.toml`), `mbx` (`tools/mbx-version`), `cargo-nextest`,
# and `zstd` (needed by `tools/warm_build.sh`), so the first build or nextest
# run either fails or falls back to slower paths. We install each tool from its
# documented source, run `mbx fetch --locked`, configure `pull.rebase true`,
# link `.claude/skills` -> `../.agents/skills`, and initialize submodules.
#
# Usage:
#   bash tools/agent_setup.sh             # from anywhere; locates its checkout
#   bash tools/agent_setup.sh --mbx-only  # hosted focused tests need just mbx
#
# Claude Code cloud environment setup script (environment menu -> Edit):
#   if [ -d Omega ]; then bash Omega/tools/agent_setup.sh; fi
#
# Installed binaries land in `/usr/local/bin` when run as root and in
# `$HOME/.cargo/bin` otherwise (both `$bin`, `~/.local/bin`, and `~/.cargo/bin`
# are prepended to `PATH` for the remainder of the script).

# Scope boundary: we touch only this checkout's Git config and the chosen bin
# directory. Missing `zstd` on non-apt/non-root hosts and unreachable optional
# submodules (`samples/apps/squalr`) warn rather than aborting setup.
set -euo pipefail

mbx_only=false
case "$#:${1:-}" in
  0:) ;;
  1:--mbx-only) mbx_only=true ;;
  *) echo "usage: bash tools/agent_setup.sh [--mbx-only]" >&2; exit 2 ;;
esac

# mbx is Mr Boxington, the shared Cargo build cache AGENTS.md builds with:
# https://mr-boxington.jdx.dev/ (source https://github.com/jdx/mr-boxington).
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
# The qualified mbx pin, shared with CI, Devin and the Windows instructions.
MBX_VERSION=$(tr -d "[:space:]" < "$repo/tools/mbx-version")
# @Volatile: `xtask doctor` requires cargo-nextest 0.9.140 or newer.
NEXTEST_VERSION=0.9.150

os=$(uname -s)
arch=$(uname -m)
if [ "$arch" = "arm64" ]; then arch="aarch64"; fi
case "$os" in
  Darwin)
    nextest_target="universal-apple-darwin"
    ;;
  *)
    nextest_target="$arch-unknown-linux-gnu"
    ;;
esac
if [ "$(id -u)" = 0 ]; then bin=/usr/local/bin; else bin=$HOME/.cargo/bin; fi
mkdir -p "$bin"
export PATH="$bin:$HOME/.local/bin:$HOME/.cargo/bin:$PATH"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

step() { printf '\n== %s\n' "$*"; }

if [ "$mbx_only" = false ]; then
  step "zstd (unpacks the warm compiler build)"
  if ! command -v zstd >/dev/null; then
    if [ "$(id -u)" = 0 ] && command -v apt-get >/dev/null; then
      # A fresh container has no package lists, so install alone finds nothing.
      { apt-get update -qq && apt-get install -y -qq zstd >/dev/null; } ||
        echo "zstd install failed; tools/warm_build.sh cannot unpack the warm build" >&2
    else
      echo "zstd missing: install it with the host's package manager" >&2
    fi
  fi

  step "pinned Rust toolchain (rust-toolchain.toml)"
  (cd "$repo" && rustup toolchain install && rustc --version)
fi

step "mbx $MBX_VERSION"
bash "$repo/tools/xtask/mbx/bootstrap-mbx.sh" --install-dir "$bin"
mbx --version
if [ "$mbx_only" = true ]; then
  exit 0
fi
mbx setup --yes || true

step "cargo-nextest $NEXTEST_VERSION"
if ! cargo nextest --version 2>/dev/null | grep -q "^cargo-nextest $NEXTEST_VERSION "; then
  # get.nexte.st is not reachable from cloud sessions; GitHub releases are.
  curl -fsSL "https://github.com/nextest-rs/nextest/releases/download/cargo-nextest-$NEXTEST_VERSION/cargo-nextest-$NEXTEST_VERSION-$nextest_target.tar.gz" |
    tar -xzf - -C "$bin"
fi
cargo nextest --version | head -n 1

step "crates (Cargo.lock)"
(cd "$repo" && mbx fetch --locked)

step "repository settings"
git -C "$repo" config pull.rebase true
# Claude Code reads skills from .claude/skills; the canonical copy is .agents/skills.
if [ ! -e "$repo/.claude/skills" ]; then
  mkdir -p "$repo/.claude" && ln -s ../.agents/skills "$repo/.claude/skills"
fi
# samples/apps/squalr lives in another repository the session may not reach.
git -C "$repo" submodule update --init --recursive ||
  echo "submodule samples/apps/squalr skipped"

step "done; build pure-Omega xtask with: omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg && ./target/release/xtask doctor"
