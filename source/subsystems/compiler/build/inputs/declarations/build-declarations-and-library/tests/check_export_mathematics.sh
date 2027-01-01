#!/usr/bin/env bash
# Use the same fixtures with the Rust compiler and Omega-in-Omega.
set -eu
fixtures="$(dirname "$0")/fixtures/export_mathematics"
compiler=${OMEGA:-omega}

check_entry() {
    timeout 120 "$compiler" --check "$fixtures/$1.omg" </dev/null
}

expect_refusal() {
    if diagnostic=$(check_entry "$1" 2>&1); then
        echo "Unexpectedly accepted $1" >&2
        exit 1
    fi
    if [[ "$diagnostic" != *"$2"* ]]; then
        printf 'Unexpected refusal for %s\n%s\n' "$1" "$diagnostic" >&2
        exit 1
    fi
    echo "Rejected $1 as expected"
}

check_entry build
check_entry spoof
check_entry application
check_entry artifact_only
expect_refusal applied 'unapplied mathematical declaration'
expect_refusal private 'must name a `public` mathematical'
expect_refusal bodyless 'bodyless `boundary let`'
expect_refusal ordinary 'must name one visible public, transparent mathematical'
expect_refusal missing 'must name one visible public, transparent mathematical'
expect_refusal ambiguous 'ambiguous across visible declarations'
