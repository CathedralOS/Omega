#!/usr/bin/env bash
set -euo pipefail

cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
sample=samples/cli/simulation/traffic_light
scratch=$(mktemp -d "$sample/.controls-XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

# Apply each fault or observation to a copy of the same authored program.
projects=("$sample")
for fixture in "$sample"/controls/*; do
    project="$scratch/${fixture##*/}"
    mkdir "$project"
    cp "$sample"/{main.omg,build.omg,input.txt,expected_stderr.txt} "$project/"
    cp "$fixture/expected_stdout.txt" "$project/"
    patch -s -f -F 0 "$project/main.omg" < "$fixture/main.patch"
    projects+=("$project")
done

IFS=,
mbx xtask sample-gate --exact --filter "${projects[*]}" "$@" </dev/null
