# Validation and handoff

Read both repositories' current instructions before running checks. Use a claimed Omega worker, the corresponding proofs checkout and one compiler built for the revision under review. Keep long jobs bounded with standard input closed. Adjust the example time budgets to the host. Do not run the whole list for a simple explanation.

## Start small

- Confirm the current branch or detached revision and preserve unrelated work. Record the compiler build configuration and library root. Check for prior running jobs and completed logs before restarting anything.
- For Omega edits, format and parse the touched source files. For Lean edits, use the repository's pinned Lean version and compile changed modules in dependency order. A cached `.olean` is reusable only if its source, imports, toolchain and options match. Capture `#print axioms` output for the new claim and compare it with the approved expectations. Resolve unexpected dependencies and missing proof terms.
- For a source pin change, read the diff first. Classify any new accepted case, prove it or retain the earlier bound. Recomputing digests alone proves nothing about semantics.
- Use the actual release gate after integration. If a check fails on an unrelated dependency, compare against a clean export of the same parent revision using the same command. Report a baseline failure as a failure.

## Decide what to rerun

| What changed | Cheapest useful check | Evidence to renew before claiming success |
| --- | --- | --- |
| Source or import | Classify one accepted input and one near miss. | Recheck the affected source corpus, then check the emitted program and its installation separately. |
| Decoder or dispatch | Mutate one field at an indexed instruction and compare the work counter and cursor. | Recheck dispatch, the whole package, source pins and the affected proof dependencies. |
| Host, provider or lock | Diff the requested capabilities and resolved slot maps. | Review new inputs and check both direct and saved installation of the same bytes. |
| Lean definition | Check its first dependent theorem with warnings fatal and inspect axioms. | Rebuild affected dependents and run the synchronization suite before reporting a theorem. |

For a quick source comparison, set `OMEGA` and `PROOFS` to the absolute checkout paths. Use the pinned Lean toolchain with `LEAN_PATH` pointing to matching compiled imports. If those imports are unavailable, use the source measurement below. In a scratch shell, write the two paths in order.

```bash
cd "$PROOFS/soundness/synchronization"
manifest=$(mktemp)
printf '%s\n' "$OMEGA/samples/spec/language/atomic_boolean_store/main.omg" \
  "$OMEGA/samples/programs/algorithms/dijkstra_binary_heap/main.omg" >"$manifest"
timeout 60 lean -DwarningAsError=true --run PsiCompatibilitySources.lean "$manifest" </dev/null
```

The restricted prelude accepts the atomic store and classifies Dijkstra at its first import. Expect `certified-v6` and `first-import` in that order for this grammar. Replace the second path with the workload under review. Keep the known witness. Investigate a changed witness or missing result before attempting an expensive publication run. The diagnostic tokenizer groups refusals and cannot issue a certificate.

## Check two workers with the same name

Use this drill for changes to import resolution or ordered calls. Use a proof revision with `PsiCallAdmission.lean` and its matching compiled imports on `LEAN_PATH`. The control here is synthetic. Both files define a valid `worker`. Switch only the first call's owner. The total number of calls, available machines and neutral synchronization rows stay fixed.

```bash
cd "$PROOFS/soundness/synchronization"
trial=$(mktemp -d)
mkdir "$trial/pkg"
cp "$OMEGA/samples/programs/basics/standalone/build.omg" "$trial/pkg/"
printf '%s\n' 'use a.omg; use b.omg; machine main() { |a|::worker(); |b|::worker(); }' >"$trial/pkg/main.omg"
printf '%s\n' 'machine worker() {}' >"$trial/pkg/a.omg"
cp "$trial/pkg/a.omg" "$trial/pkg/b.omg"
printf '%s\n' 'psi control-v1 1:1:0/1,c:2,c:3,u;2:1:0/1,u;3:1:0/1,u' >"$trial/control"
timeout 60 lean -DwarningAsError=true --run PsiCompatibilityCheck.lean --call-translation "$trial/pkg" 1 "$trial/control" </dev/null
printf '%s\n' 'use a.omg; use b.omg; machine main() { |b|::worker(); |b|::worker(); }' >"$trial/pkg/main.omg"
timeout 60 lean -DwarningAsError=true --run PsiCompatibilityCheck.lean --call-translation "$trial/pkg" 1 "$trial/control" </dev/null
```

Expect `call-translation machines=3 calls=2` followed by exit 1 with `Source and publication disagree`. A missing import, timeout or syntax error fails this drill. The next check is `--psi-mandatory` with a compiler. It compiles a real package with repeated calls and a nested alias, then checks direct and saved installations.

## Commands for the affected boundary

Run from the Omega worker. These examples assume Bash and an existing matching compiler at `OMEGA_BIN`. Set `PROOFS` to the omega-proofs checkout. Use the repository's current `mbx` build instructions if a rebuild is needed.

```bash
export OMEGA="$PWD"
export OMEGA_LIBRARY_ROOT="$OMEGA/source/library"
git rev-parse HEAD
git -C "$PROOFS" rev-parse HEAD
timeout 60 "$OMEGA_BIN" source parse source/subsystems/interpreter/engine.omg </dev/null
timeout 60 "$OMEGA_BIN" source parse source/subsystems/interpreter/engine_test.omg </dev/null
timeout 60 "$OMEGA_BIN" source format --check source/subsystems/interpreter/engine.omg source/subsystems/interpreter/engine_test.omg source/subsystems/interpreter/build.omg </dev/null
```

For self-host dispatch, use the focused group during development. It exercises a changed trailer, a missing active callee and a successful call and return. Check that the plan includes both dispatch tests. Run the unfiltered suite at integration. On older revisions without this tag, use the unfiltered suite.

```bash
OMEGA_TEST_TIMINGS=1 timeout 1500 "$OMEGA_BIN" run source/subsystems/interpreter/build.omg --tests --tag psisync </dev/null
```

```bash
OMEGA_TEST_TIMINGS=1 timeout 4200 "$OMEGA_BIN" run source/subsystems/interpreter/build.omg --tests </dev/null
```

Run these from omega-proofs for the relevant claims. The workload example exercises real direct and saved control with calls. Repeat with the actual workload under review.

```bash
cd "$PROOFS"
timeout 3600 python3 verify_soundness.py --synchronization </dev/null
timeout 3600 python3 verify_soundness.py --psi-mandatory "$OMEGA" "$OMEGA_BIN" </dev/null
timeout 3600 python3 verify_soundness.py --psi-source-measure "$OMEGA" </dev/null
timeout 7200 python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" samples/programs/algorithms/dijkstra_binary_heap/main.omg </dev/null
```

For a survey of local call packages, run `--psi-workload "$OMEGA" "$OMEGA_BIN"` without a main path on a proof revision supporting the survey. The verifier classifies every program and application root and checks each candidate. Look for `call-source=checked` on the paired result. A candidate or a successful translation alone earns no launch credit. Keep results separate from the v6 source inventory.

A successful run of the source measurement means its inventory matches the expected list. Read the accepted numerator for each corpus. A workload check can cover an installed image while its source is outside the restricted grammar. A timeout is inconclusive. Inspect the last completed stage, available disk, memory and competing builds before choosing a retry.

## Avoid expensive false starts

Read the timing output from the registered tests. A line containing `cohort_fallback` means the compiler is preparing tests individually. Inspect the reported reason before starting another run. A long period without test results can reflect repeated compilation. Check process progress and resource limits. Do not change the test group to obtain a green result.

For example, a failed slice bound in a fixture can force every test to compile separately. Check the exact failed obligation. If the proof cannot connect an assertion to a later slice, put the access inside a branch that establishes its bounds and explicitly fail the invalid branch. Preserve the original mutation, expected refusal and checks for unchanged state.

Match the check to the first broken link.

- **Different source grammar.** Compare the first incompatible declaration in `PsiCompatibilitySources.lean` with the workload. Check the actual resolved imports and providers before extending the grammar. Skipping unknown imports would erase dependencies.
- **Different provider.** Compare exact artifact bytes and the selected slot first. Reuse the existing installation only if its identity and admission premises hold. Never copy an old package decision onto a different source set.
- **Different control.** Replace one callee with another valid local target while preserving the old evidence. A row counter or a check for target existence will miss the change.
- **Different revision.** Compare the files in the reviewed manifest and the semantic dependency chain. Record exact tested revisions, run the affected checks after integration, and keep historical workload counts tied to their original inputs.

## Select the smallest discriminating controls

| Claim | Positive witness | Negative control |
| --- | --- | --- |
| Whole-module absence | Nonempty local program | Unsupported operation in an uncalled machine, unknown tag or empty scan |
| Checked continuation | Nested local call and return | Different valid callee, swapped branch arms or stale return offset |
| Provider identity | Same bytes and resolved slot map on both launches | Missing binding, changed provider, different root or stale lock |
| Guard before work | Valid fetch, bounded work, then resume | Present crossing, assembly marker or truncated target. Check unchanged budget and position. |
| Ownership | Success and failure of try-lock with a prior hold | Release after failure or reacquire a suspended hold |
| Closed group | Two workers with a strict resource order | Inverted acquisition with an unrelated runnable third worker |
| No wait in a direct transfer | Unique plan for every matching call | Duplicate plan, wrong crossing, mandatory wait or unknown cleanup target |

Use the expected rejection reason. A compiler crash or unrelated parser error does not exercise admission. For an admission change, check that the guard would catch the mutation even if the surrounding module looks neutral.

## Checkpoint for the next run

Record the following in the task report or PR. Keep transient paths and counts out of the skill.

- **Scope** — both revisions, build settings, execution family, subpaths, program and provider profile.
- **Proved** — theorem, exact premises, one admitted witness and how reachable states correspond.
- **Enforced** — the dominating production decision and what fails before effects.
- **Measured** — commands and outcomes, changed counts with denominators, one rejected mutation and reason.
- **Open** — the first unproved implication, trusted readers and runtime contracts, and the cheapest distinguishing check.
- **Reuse** — inputs unchanged since the last result, invalidated evidence and one lesson that prevents repeating work.
