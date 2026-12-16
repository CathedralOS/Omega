# Validation and handoff

Read both repositories' current instructions before running checks. Use a claimed Omega worker, the corresponding proofs checkout and one compiler built for the revision under review. Keep long jobs bounded with standard input closed. Adjust the example time budgets to the host. Do not run the whole list for a simple explanation.

## Start small

- Confirm the current branch or detached revision and preserve unrelated work. Record the compiler build configuration and library root. Check for prior running jobs and completed logs before restarting anything.
- For Omega edits, format and parse the touched source files. For Lean edits, use the repository's pinned Lean version and compile changed modules in dependency order. A cached `.olean` is reusable only if its source, imports, toolchain and options match. Capture `#print axioms` output for the new claim and compare it with the approved expectations. Resolve unexpected dependencies and missing proof terms.
- For a source pin change, read the diff first. Classify any new accepted case, prove it or retain the earlier bound. Recomputing digests alone proves nothing about semantics.
- Use the actual release gate after integration. If a check fails on an unrelated dependency, compare against a clean export of the same parent revision using the same command. Report a baseline failure as a failure.

## Check contended leaf locks

First determine what a valid caller must observe while a resource is busy. Keep a pending call pending if the API promises a wait. A try-lock is appropriate when failure to acquire is part of that API.

1. Trace every operation under the guard, including helpers, destructors, error returns and unwinding. Account for nested locks, reentry, allocation and host calls. Make sure a suspended owner can run. If a waiter can preempt its only supplier indefinitely, investigate that policy explicitly.
2. Identify where each operation takes effect. For an immutable payload, reserve a byte range under the guard and copy after release. Recheck mutable state on reacquisition. Bound both the work per visit and any growth retries. A finite critical section gives no scheduling or fairness guarantee.
3. Prove that a blocked group containing a waiter must contain its owner, that the owner always has a step and that each of its own steps decreases a well-founded measure. Other callers must preserve that progress. Check every permitted table size. Distinguish poison or invalid input from contention.
4. Exercise overlapping calls on one instance. Require all valid calls to succeed and check their combined result. Mutate the implementation to fail on contention and verify that the review refuses it. A stress test may miss this mutation when the scheduler happens to serialize the calls.

The Linux x86-64 `ProcessArguments` cursor is a worked example. With the matching proof modules on `LEAN_PATH` and absolute checkout roots, run the following from a claimed worker.

```bash
cd "$OMEGA"
timeout 600 mbx test --locked -p terminal-runtime -p omega --lib --test prism_runtime_io -- \
  execution::host_imports::linux_arguments::tests linux_x64_psi_reads_indexed_arguments_from_the_installed_provider </dev/null
cd "$PROOFS/soundness/synchronization"
timeout 90 lean -DwarningAsError=true --run PsiArgumentCheck.lean "$OMEGA" "$OMEGA/source/library" </dev/null
```

Check that the reader test ran and reserved every byte exactly once. The opener test checks growth and reuse. Verify that the indexed argument product also ran through the ordinary interpreter. The source review should accept the matching implementation and refuse the try-lock substitution among its negative controls. If a source changed, review the difference before renewing any digest. The source review does not prove the Rust implementation or authorize a saved image. See [the cursor proof and assumptions](https://github.com/CathedralOS/omega-proofs/blob/main/soundness/synchronization/PSISYNC-ARGUMENTS.md).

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

## Check publication before a long run

For a local self-host publication, first check the declarations and refusal clauses on the actual source. With current compiled imports as above, run the following from a scratch shell. The checker takes the **Omega repository root** because it checks both producers.

```bash
cd "$PROOFS/soundness/synchronization"
timeout 120 lean -DwarningAsError=true --run PsiSelfPublicationCheck.lean "$OMEGA" </dev/null
```

If the check fails, compare the named clause or caller before refreshing any pins. Verify the checker detects deletion of a component check and replacement of the written prefix with the entire buffer. This catches selected source changes. It cannot establish that the compiled decoder produced every row.

Use the same compiler and library root as in [the integration commands](#commands-for-the-affected-boundary). From the Omega worker, exercise both sides of the decision.

```bash
compiler=source/subsystems/compiler
stage="$compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi"
timeout 3600 "$OMEGA_BIN" run --tests --group PublishCanonicalPsiartTests::run --group PublishCanonicalPsiartTests::integer_evidence --target linux_x86_64 "$stage/build.omg" </dev/null
timeout 3600 "$OMEGA_BIN" run --tests --group ModuleReportTests::run --target linux_x86_64 "$compiler/psi/artifact/codec/build.omg" </dev/null
```

1. Start with a successful publication and its exact written length. Change just the expected entry, count or last fingerprint byte. Try a one-byte truncation. Each changed input must fail.
2. Use a genuinely inspectable module with synchronization effects. Supply its own identity and count. Require local refusal. A broken checksum alone would exercise a different check.
3. Trace both single-file and Build callers through the shared check. On refusal, confirm zero bytes are published even if the scratch buffer was filled. On success, require fresh admission on reload. Compare Rust roots and components independently.

## Exercise a compiled return

A test can pass without using the VM. In the Rust interpreter, `ProgramStorage::Fixture` makes `compiled()` return `None`. Follow `instructions/execution/cursor_tests.rs`. Publish the fixture first, retain the admitted program, and assert the actual call and terminator variants before resuming. The minimal example crosses a generic call and a compiled return.

1. Pause inside the callee, then at the restored caller. An ordinary call at the last operation must resume at exactly the operation count, the separate terminator. A block with zero operations starts there. Check both valid completions.
2. Move one offset past the end. Separately, reuse a block number in a different machine. Require refusal before a charge or host effect. Check that restoring only the offset cannot revive a failed instance. Label injected state corruption separately from a reachable program failure.
3. For an ordinary call, locate the one increment that saves its continuation. Verify cleanup, suspension and parked workers under their own return rules. For a suspended effect, bind the operation and boundary to the retained program.

With the current Lean imports and worker build configuration, run the two small checks first.

```bash
(cd "$PROOFS/soundness/synchronization" && timeout 90 lean -DwarningAsError=true --run PsiRustCursorCheck.lean "$OMEGA/source-rust/subsystems/interpreter/instructions/execution/cursor.rs" </dev/null)
(cd "$OMEGA" && timeout 900 mbx test -p terminal-interpreter --lib cursor_tests </dev/null)
```

The Lean command reads the pure selector. Check the caller, cache and publication independently. Use the full interpreter suite and paired installations before reporting production coverage.

## Separate the program from the publication

When a provider plan survives a cache hit, spill or reload, hold the semantic module fixed. Change only the optional debug section and rebuild a valid publication with its original metadata and evidence. Confirm the semantic bytes are equal, both modules pass the synchronization check, and the manifests differ. Corrupting a checksum would test decoding instead.

Run the focused regression from the Omega checkout with the build configuration for the worker.

```bash
timeout 1500 mbx test -p project-build --test provider_publication cohort_identity::cohort_providers_require_the_original_publication -- --exact </dev/null
```

Require the original plan to work in memory and after reload. With the other publication, require refusal before authorization **and** before writing a spill. Recheck the reconstructed component roster on reload. Catching the mismatch only at the eventual interpreter entry leaves earlier consumers unprotected.

For an ordinary retained pair, use `--psi-mandatory` in the proofs checkout. Require `identity=checked` alongside the installed graph and VM checks. Keep the dispatch and instructions fixed. Flip the same manifest bit in both copies of `psi.identity`. Even though the two records agree, Lean must refuse them against the independently published image. Also try a single stale record and a missing one. Restore the originals and rerun the positive check.

Then keep the publication and both records **unchanged**. In a scratch copy, shorten the control, VM, report and both dispatch descriptions together to a valid entry with no callees. Try adding an invented dormant machine as well. The mandatory check must reject each for a machine directory mismatch. A failure due to malformed syntax misses the point. The original must still pass with `directory=checked`. This checks the full ordered roster. A separate proof must still relate each instruction to its machine body.

Check the bytes already held by each validated installation. Reopening the path can compare a different snapshot. A record is evidence for the checker and grants no permission to execute. If a previous compiler omitted it, keep that earlier result scoped to its original checks and capture a fresh pair.

## Change a call without changing the machine list

An ordered machine directory tells you which machines exist. To test who calls whom, start with a passing direct and saved pair. Keep the images, entry, identity records, row counts, providers and indexed VM fixed. Work on scratch copies of the reports.

1. Pick a dormant machine with a direct call. Replace the target with another existing machine in the control, row layout and both dispatch graphs. Use a site whose VM entry records only generic dispatch. The original must pass, the coordinated edit must fail for a call target mismatch, and the restored pair must pass.
2. Swap two calls from one caller. Then change which target repeats while preserving the set of targets. The mandatory regression in `psi_compiler.py` runs all three edits with `--psi-mandatory`. Look for `targets=checked` on the original and `Refused coordinated call replacement` on the edits.
3. For a service Build, replace one boundary with another permitted by the same grant. Run `--service-translation` with the same Build and image. Require `Unsupported or mismatched Psi call targets`. A policy refusal alone cannot distinguish two permitted calls.

Before writing a new decoder, inspect the existing reader for discarded fields. Here the semantic proof scope already lists callees by declaration. Resolve the declaration map before comparing IDs. Check order and duplicates per caller, separately for machine and boundary calls. Those lists can interleave differently in the emitted blocks. To prove individual instruction positions, trace the block and operation IDs through the body decoder. The call summary alone cannot establish them.

## Find the first unread field

When `--control` reports `Unsupported or mismatched Psi machine bodies`, check the saved bytes before rebuilding. An SDK mismatch can change a scalar identity long before any instruction. A missing arithmetic term in a block invariant can prevent the reader from reaching a perfectly supported call.

Use a matching `PsiSiteWire.olean` and imports on `LEAN_PATH`. Set `PROOFS` to the proofs checkout. Take `PROFILE` from the original Build selection. Use `plain` for the ordinary check without a service Build, otherwise use `exit`, `output` or `console`. Set `IMAGE` and `WITNESS` to absolute paths to the suspect publication and a known readable image for that profile.

```bash
(
  set -eu
  cd "$PROOFS/soundness/synchronization"
  timeout 120 lean -DwarningAsError=true --run PsiSiteWireCheck.lean \
    --probe "$PROFILE" "$IMAGE" "$WITNESS" </dev/null
)
```

- If the witness fails, compare the exact SDK, reader revision, profile and publication first. Retain the original failure. Trying profiles until one passes loses the Build binding.
- If only the suspect file fails, identify the first rejected field in the pinned encoding. Exercise valid, malformed and truncated versions of that field. Verify the next field starts at the expected position.
- If both read, compare the control actions and VM indices at the first differing position. A successful read gives no installation credit. Recheck the unchanged pair, the [coordinated edit](#test-a-coordinated-control-change) and the full admission check.

A batch with any refusal must fail even when the last image reads. The probe never launches a guest or grants execution.

## Test a coordinated control change

Use this when a compiler inlines machines, reorders branches or turns a tail call into a jump. A direct call count can change legitimately. First hold the original publication and source fixed. Require a full source check with `--psi-workload` on `samples/programs/arithmetic/wrapping_collatz_max/main.omg`. Look for `loop-source=checked` on the paired result. A zero obligation count alone gives no control guarantee.

For a quick experiment, reuse an already checked pair from the same revision. Set `PAIR` to a private directory containing `published.psi`, `published.control`, the projection line in `rows` and the retained `direct/` and `saved/` files below. Keep `psi.identity` beside each installed image. Use a matching `PsiCompatibilityCheck.olean` and imports on `LEAN_PATH`. The example expects the Linux x86-64 sample with entry 1 and an indexed first branch. It never runs a guest.

```bash
(
set -eu
root="$OMEGA/samples/programs/arithmetic/wrapping_collatz_max"
trial=$(mktemp -d)
printf 'import PsiCompatibilityCheck\n' > "$trial/check.lean"
check=(timeout 60 lean -DwarningAsError=true --run "$trial/check.lean")
pair=("$PAIR/rows" "$PAIR/saved/psi.dispatch" 1 "$PAIR/published.psi"
      "$PAIR/saved/program.oterm" "$PAIR/direct/psi.dispatch" "$PAIR/direct/program.oterm")
source_check=(--loop-source "$root")
cmp "$PAIR/direct/psi.vm" "$PAIR/saved/psi.vm"
cmp "$PAIR/direct/psi.identity" "$PAIR/saved/psi.identity"
original=(--control "$PAIR/published.control" "$PAIR/saved/psi.vm" "${pair[@]}")
"${check[@]}" "${source_check[@]}" "${original[@]}" </dev/null > "$trial/valid"
grep -F 'control-bytes=checked' "$trial/valid"
grep -qF 'loop-source=checked' "$trial/valid"
sed -E 's/q:([0-9]+):([0-9]+):([0-9]+):([0-9]+)/q:\1:\4:\3:\2/' "$PAIR/published.control" > "$trial/control"
sed -E 's/q:([0-9]+):([0-9]+):([0-9]+):([0-9]+):([0-9]+):([0-9]+)/q:\1:\5:\6:\4:\2:\3/' "$PAIR/saved/psi.vm" > "$trial/vm"
changed=(--control "$trial/control" "$trial/vm" "${pair[@]}")
status=0
"${check[@]}" "${changed[@]}" </dev/null > "$trial/body" 2>&1 || status=$?
test "$status" -eq 1
grep -F 'Unsupported or mismatched Psi machine bodies' "$trial/body"
status=0
"${check[@]}" "${source_check[@]}" "${changed[@]}" </dev/null > "$trial/refusal" 2>&1 || status=$?
test "$status" -eq 1
grep -F 'Unsupported or mismatched dispatch' "$trial/refusal"
"${check[@]}" "${original[@]}" </dev/null
)
```

The two positive checks must pass. The edit swaps both branch targets and their VM indices while preserving the edge IDs. Without the source input, the checker must identify a disagreement with the serialized machine bodies. With the source input, it rejects the changed transition during dispatch validation. If the first refusal names dispatch instead, check that the edit selected the same branch in both reports. Never use an edited report to authorize execution.

To isolate a position error, use the mandatory fixture with generic dispatch. Move a call across an adjacent local operation in the same block. Leave its callee, all reports of call targets and the indexed VM unchanged. Only the machine-body comparison should distinguish the two. Check the actual serialized order even when the operation IDs suggest another order. Test the reader separately with a shorter section limit while leaving all later bytes accessible.

For a second control, replace a forward jump with a jump back to its own block in both records. Check that the proof demands a finite path past local operations and jumps. Bound the search for that evidence, leaving the theorem quantified over all execution lengths. A loop with genuine source operations may run indefinitely.

## Check two workers with the same name

Use this drill for changes to import resolution or ordered calls. Use the matching compiled imports of `PsiCompatibilityCheck.lean` on `LEAN_PATH`, including `PsiCallAdmission` and `PsiExitOrigin` when present. The control here is synthetic. Both files define a valid `worker`. Switch only the first call's owner. The total number of calls, available machines and neutral synchronization rows stay fixed.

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

## Check a grant under an unchanged key

A matching table key locates a grant. Check what authorizes its use. Identify the actual instruction, the public requirement it implements, the program and the live domain. Keep the key, instruction and effect fixed. Change one of those other facts and check for refusal before any work is charged.

To isolate report equality, use matching compiled imports for `PsiExitLinks.lean` on `LEAN_PATH`. To check a saved artifact directly, skip to the standalone reader below. In this synthetic installation, boundary 1 transfers to a provider. Two distinct exit sites use primitive 2 for requirement 1. Change both uses so that the new mapping is still internally consistent.

```bash
cd "$PROOFS/soundness/synchronization"
trial=$(mktemp -d)
cat >"$trial/Grant.lean" <<'LEAN'
import PsiExitLinks
open Omega.Synchronization.Compiler.ExitLinks
def checkGrant (published installed : Links) :=
  checkIds [1,2,2] [(3,3,2),(5,5,0)] published installed
def original : Links := [(1,1),(2,1),(2,1)]
def changed : Links := [(1,1),(2,2),(2,2)]
#eval (checkGrant original original, checkGrant original changed, checkGrant changed changed)
LEAN
timeout 60 lean -DwarningAsError=true "$trial/Grant.lean" </dev/null
```

Expect `(true, false, true)`. The middle result detects a substituted installation. The last result explains why the publication must come from the actual closed image. Two matching reports can agree on the wrong requirement. Trace both projections to their inputs before relying on equality.

In the Omega worker, run `mbx test -p terminal-interpreter --lib process_exit_rechecks_program_domain_and_requirement_before_work` with the current build configuration. Require one passing test. It changes the grant under the same key, checks refusal without progress and restores a working grant. Then run `--psi-mandatory` with a compiler as shown below. Each fresh launch needs its own domain. Compare the logical requirements across launches and check live ownership within each launch.

For a byte-backed claim, require `exit-bytes=checked` on each control replay. The process-exit reader begins at the artifact header and walks the preceding tables. Match the entry and both exit declarations to the installed code. Never search for an ID in a byte string or take an offset from the producer. Change the requirement in every copy of the executable while keeping the reports fixed. Require rejection even though the images are still identical to one another.

## Distinguish an empty table from a failed read

Set `IMAGE` to an absolute path to a saved artifact. Use a proof revision with `ExitWire.readCatalog`. For a batch, append the other paths to the last line. The reader compiles once, checks every file and reports failures without dropping later files. Any refusal makes the batch fail. This diagnostic issues no certificate.

```bash
check_psi_boundary_tables() (
  set -eu
  cd "$PROOFS/soundness/synchronization"
  trial=$(mktemp -d)
  timeout 60 lean -DwarningAsError=true -o "$trial/PsiExitBytes.olean" PsiExitBytes.lean </dev/null
  cat >"$trial/ReadTables.lean" <<'LEAN'
import PsiExitBytes
open Omega.Synchronization.Compiler.ExitWire
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then throw (IO.userError "Expected at least one saved image")
  let mut failed := false
  for file in args do
    try
      let b ← IO.FS.readBinFile file
      match readCatalog.run ⟨b, 0, b.size, 0⟩ with
      | .ok (.empty entry pos, _) => IO.println s!"{file} empty entry={entry} count-offset={pos}"
      | .ok (.exits d, _) => IO.println s!"{file} exits {repr d}"
      | .error reason => IO.eprintln s!"{file} {reason}"; failed := true
    catch error =>
      IO.eprintln s!"{file} {error}"
      failed := true
  return if failed then 1 else 0
LEAN
  LEAN_PATH="$trial" timeout 60 lean -DwarningAsError=true --run "$trial/ReadTables.lean" "$@" </dev/null
)
check_psi_boundary_tables "$IMAGE"
```

Use `samples/programs/basics/standalone` as an empty-table witness. Require `boundary-table=empty` from independent control replay on both installations. Confirm that the physical count is zero, the proof scope lists no boundary IDs and there are no slots, offers or bindings. Keep checking atomic operations and other synchronization effects separately.

Keep those reports fixed and replace the published, direct and saved images together. Try unreadable bytes, a changed entry, a real exit program, then the exit program with the boundary count and following four bytes cleared. The earlier scope references must still prevent an empty result. Exercise synthetic graphs separately from artifact admission. A graph comparison alone cannot earn executable coverage.

The Dijkstra binary heap sample exercises the primitive before the public use in the projected code. For this exit image a positive decode must give the same `publicId` and `requirement` with a distinct `primitive`. A changed primitive requirement must fail. Check `--psi-mandatory` with the compiler for the actual mutation test. A successful prefix decode cannot justify a later instruction, an offered provider or a local grant.

If the reader stops at an unsupported table, identify the first unsupported field in the wire schema. Verify a reader for that field and check that the next field begins at the right position in two independently built images. Include a truncated input and an unsupported variant. Compare the resulting coverage with the earlier control result. A program can pass a projection check while its byte-level coverage remains open.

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

For a survey of local call packages, run `--psi-workload "$OMEGA" "$OMEGA_BIN"` without a main path on a proof revision supporting the survey. The verifier classifies every program and application root and checks each local call candidate. Service selection totals are a separate Build inventory. Check each service workload explicitly and require `service-build=checked` on the paired result. Look for `call-source=checked` on the paired result. A candidate or a successful translation alone earns no launch credit. Keep results separate from the v6 source inventory.

A successful run of the source measurement means its inventory matches the expected list. Read the accepted numerator for each corpus. A workload check can cover an installed image while its source is outside the restricted grammar. A timeout is inconclusive. Inspect the last completed stage, available disk, memory and competing builds before choosing a retry.

## Check service identity before a long run

Matching dispatch reports can describe the wrong provider. Check the Build selection, the executable and the receiving installation separately. Start with the same reviewed SDK as the successful run. Compare the entire library inventory, including support files. An unrelated addition can change the package key and every derived service contract even when the provider sources match. Reproduce the reviewed inputs in a fresh directory. Keep the installed SDK unchanged and never copy a lock to authorize a different deployment.

Set `IMAGE` to a saved image's absolute path and `PROFILE` to `exit`, `console` or `output`. Use a proofs revision where `PsiServiceWire.Profile` includes `output`. For several images with the same expected profile, pass all their paths together. This builds the two readers once and reports the first refusal per file. No guest runs. The full checker derives the required profile from the Build.

```bash
inspect_psi_service() (
  set -eu
  cd "$PROOFS/soundness/synchronization"
  trial=$(mktemp -d)
  export LEAN_PATH="$trial"
  for module in PsiExitBytes PsiServiceWire; do
    timeout 60 lean -DwarningAsError=true -o "$trial/$module.olean" "$module.lean" </dev/null
  done
  cat >"$trial/Inspect.lean" <<'LEAN'
import PsiServiceWire
open Omega.Synchronization.Compiler.ServiceWire
def main (args : List String) : IO Unit := do
  let kind :: path :: rest := args | throw (IO.userError "Expected a profile and images")
  let p : Profile ← match kind with
    | "exit" => pure .exit
    | "console" => pure .console
    | "output" => pure .output
    | _ => throw (IO.userError "Unknown profile")
  let mut failed := false
  for file in path :: rest do
    try
      let b ← IO.FS.readBinFile file
      match (observe p).run ⟨b,0,b.size,0⟩ with
      | .error problem => throw (IO.userError problem)
      | .ok (r,_) =>
        unless decide (Fits p r) do throw (IO.userError "Unexpected service declarations")
        IO.println s!"{file} prefix-only entry={r.entry} boundaries={r.declarations.length} candidates={r.candidates.length}"
    catch e =>
      failed := true
      IO.eprintln s!"{file} refused {e}"
  if failed then throw (IO.userError "One or more service prefixes failed")
LEAN
  timeout 180 lean -DwarningAsError=true --run "$trial/Inspect.lean" "$@" </dev/null
)
inspect_psi_service "$PROFILE" "$IMAGE"
```

Group the first refusals by field, then test one representative from each group against the full checker. An extension only earns coverage when the same Build, image and both installations pass. Keep every unprocessed file in the denominator if the diagnostic times out.

Use a matching exit image as a positive control. Check that requesting the console profile for it fails. For a console witness follow `examples/construction-host/README.md` in the proofs synchronization directory. A successful prefix read says nothing about the remaining body, selected provider or host authority.

To test an accepted pair, list each copy of a provider identity by field. Include the semantic declaration, callable, evaluation header, published name, offered target and installed target. Alter one field at a time, preserving its length. Within that trial make the same edit to **every** retained image. Keep other copies of the field and the reports unchanged. A first-match string replacement can hit a different field entirely. Verify that the failing check identifies the intended disagreement. Repeat for a dormant offer and a changed Build with unchanged images.

Run `--psi-mandatory` with the compiler for the coordinated substitutions. For real roots sharing the same authorized host settings, give `--psi-workload` several distinct paths at once. This shares the checker build and host review. Each program still needs a fresh publication, direct installation and saved installation. From the proofs repository, after staging the reviewed console library and receiving lock, run

```bash
timeout 1800 python3 -B verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" \
    samples/programs/basics/cli_mvp/main.omg \
    samples/programs/algorithms/topological_order/main.omg \
    samples/programs/arithmetic/led_mixer/main.omg </dev/null
```

A later success cannot cancel an earlier refusal. Keep the first unsupported field, publication agreement, direct and saved results and theorem for each root. A Build selection count gives no product source or launch credit. Split batches when the SDK, target or provider authority changes.

## Check waits without a source marker

Start from a reachable wait in the execution model. List the instructions that can produce it and the owners of those instructions. Compare that list with the explicit source markers. In a serial program an output write can wait for the host even if only input calls have a blocking annotation. Follow each extra site through its provider, including copied loops and dormant methods. Keep an externally pending response separate from an internal wait cycle.

A read and a write may have the same dispatch classification. Hold the classification constant and exchange the operations. Then change the provider and the runtime selector together. A check that only compares the two tables to each other can miss that second change. Derive each expected operation independently from the target and the service contract.

For the reviewed Linux x86-64 console, use a proofs revision containing `PsiConstructionAdapterCheck.lean`, matching compiled imports on `LEAN_PATH`, and the actual staged `OMEGA_LIBRARY_ROOT`. Run this before the expensive application build.

```bash
(
  set -eu
  cd "$PROOFS/soundness/synchronization"
  timeout 60 lean -DwarningAsError=true --run PsiConstructionAdapterCheck.lean \
    "$OMEGA_LIBRARY_ROOT/system/build.omg" \
    "$OMEGA/source-rust/subsystems/compiler/psi-to-code/targets/runtime-abi/src/descriptor_io.rs" </dev/null
)
```

Require the original pair to pass and the independent and coordinated substitutions to fail. If this check fails, keep the original image and compare the provider and selector inputs first. If it passes, verify the installed slot and the exact method at the waiting instruction. The check establishes neither which adapter the host actually installed nor whether a host response will arrive.

## Compare the executable providers

A provider can appear in the declaration section, an executable candidate table and a dispatch report. Two of these can agree while the third sends a call to a different machine. For each candidate, compare the unshifted executable slot and target with the offered pair. In the reviewed service profile the declaration numbers the slot after the local machines. Add that count to the slot only. Check the owner of the provider, its custodian and the source candidate's package independently. An offer alone never authorizes dispatch.

Use the original reviewed Linux console image from Construction or CLI MVP. Set `IMAGE` to its absolute path and `PROOFS` to the proofs checkout. Use matching imports on `LEAN_PATH` from a revision with `ServiceAdmission.roster`.

```bash
(
  set -eu
  cd "$PROOFS/soundness/synchronization"
  timeout 380 lean -DwarningAsError=true --run PsiSiteWireCheck.lean --providers "$IMAGE" </dev/null
)
```

Require the original roster to match and the changed rosters to fail with the declarations intact. The printed exit position belongs to this image only. Then run `--psi-mandatory` with the matching compiler to test a redirected exit across every installed copy. For a multi-target exit Build, also exchange two inactive target names of equal length. The active provider and all offers still agree. Require rejection for disagreement with the ordered Build.

## Check project identity before launch

A path move tests two independent decisions. The checked Build product must still trigger the same source and provider checks. The external-local key includes the canonical project directory, so the new location needs a new publication. Compare a moved copy of the Build with a different product requesting the very same services. Only the moved copy should retain the original product's additional checks. Repeat admission with fresh direct and saved evidence before counting the new location.

Two valid projects can publish `main.omg::entry_start` with the same services. Keep one image and its control fixed. Swap only the Build, then copy the original Build into a different directory. This tests the independent attachment to a project without rebuilding or running the guest.

Use matching Lean imports including `PsiCompatibilityCheck.olean` on `LEAN_PATH` from a revision with `ServiceAdmission.mismatch`. Set `PROOFS` to the proofs checkout. Use the original canonical paths of the two projects. For CLI MVP, set `BUILD` to its `build.omg` and `OTHER_BUILD` to Construction's `build.omg`. Set `IMAGE`, `CONTROL` and `ENTRY` from CLI MVP's independent publication, control file and selected entry number. Reverse the roles for a retained Construction publication. Use absolute file paths.

```bash
check_psi_project_owner() (
  set -eu
  cd "$PROOFS/soundness/synchronization"
  trial=$(mktemp -d)
  printf 'import PsiCompatibilityCheck\n' > "$trial/Check.lean"
  check=(timeout 180 lean -DwarningAsError=true --run "$trial/Check.lean" --service-translation)
  inputs=("$ENTRY" "$IMAGE" "$CONTROL")
  "${check[@]}" "$BUILD" "${inputs[@]}" </dev/null > "$trial/ok"
  grep -F 'service-translation profile=console' "$trial/ok"
  cp "$BUILD" "$trial/build.omg"
  for other in "$OTHER_BUILD" "$trial/build.omg"; do
    status=0
    "${check[@]}" "$other" "${inputs[@]}" </dev/null > "$trial/refusal" 2>&1 || status=$?
    test "$status" -eq 1
    grep -F 'wrong project owner' "$trial/refusal"
  done
)
check_psi_project_owner
```

Require one success and two refusals for the stated reason. A malformed Build, missing input, unsupported SDK or timeout invalidates the experiment. If the original fails, compare the canonical directory at publication with the current directory before changing any policy. For full checks, keep the published and installed bytes fixed and repeat the swap with `--service-build`. Also replace the key in all semantic copies together. `--psi-mandatory` with a compiler exercises these changes.

An edit in the same directory under the same product name can leave the local project key unchanged. Check the source snapshot, executable bytes and receiving grant independently. Never use equal keys to infer unchanged source, or a Build survey as proof that a guest can run.

## Test a narrower service grant

An output-only Build can publish the same console candidates as an interactive application. Removing the input root must also remove permission to read. Use `samples/programs/algorithms/topological_order` with the reviewed library as the positive case. In omega-proofs follow `PsiOutputExamples.lean` and `service_fixture` in `psi_compiler.py`.

1. Derive the roots from the Build. Read each boundary's required service from the image. Check that every input method demands a service outside those roots. Preserve the actual provider offers.
2. In copies of **both** dispatch reports, rebind the dormant read to the host. Change its fact in the instruction rows too. Hold the Build, VM and images fixed. First show the typed graphs still agree. Then require the service check to refuse the pair. A malformed graph would test the wrong property.
3. Prove every input slot resolves to an unbound action. Exclude direct calls to the input provider machines from the certified closure. Apply the stack invariant to the current frame and every saved continuation. An empty observed read trace leaves these obligations open.

A similar distinction applies to scalar output. Try a decoded body with no explicit write frame and one with a trapping shift followed by a neutral operation. Require refusal before emission. Check whether target selection narrowed the body list. Keep the full synchronization scan and the selected-body check separate in the result.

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
