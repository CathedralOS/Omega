# Omega proof map

Use matching revisions of `CathedralOS/Omega` and `CathedralOS/omega-proofs`. Treat paths and names here as starting points. Check the current sources and the matching proof revision before making a claim. Within omega-proofs, the files below live under `soundness/synchronization/`.

## Read the scope before the conclusion

| Question | Read first | Check for this gap |
| --- | --- | --- |
| What does the source theorem accept? | `PsiCompilerSource.lean`, `PsiCompilerGate.lean`, `PsiCompilerSafety.lean` | Compare the definition of `CompilesSuccessfully` with the actual compiler entry. Check the accepted grammar and the source-to-artifact link. |
| Does the ordinary image match the package's calls? | `PsiCallSource.lean`, `PsiCallPackage.lean`, `PsiCallIsolation.lean`, `PsiCallAdmission.lean` | Read `checkBuild`, `extract`, `translation` and `all_runs`. Check the entry and ordered targets with file-local aliases. Match the active PC and every saved return against the source graph. |
| Can a subset of workers deadlock? | `PsiCore.lean`, `PsiNestedSafety.lean`, `PsiClosure.lean` | Inspect `Blocked`, `InternalDeadlock`, suspended ownership and the step relation. A guarantee that some worker can advance can miss a closed subgroup. |
| Does a launch require fresh evidence? | `PsiMandatory.lean`, `PsiCertified.lean`, `PsiProviderIdentity.lean`, `PsiRebind.lean` | Identify the exact request, capture, slot map and live installation. Check whether a replacement or a resumed call can change what runs. |
| Can the same program use a stale publication? | `PsiManifest.lean`, `PsiCohort.lean`, `PsiCompatibilityCheck.lean` | Follow `read?`, `checked`, `complete`, `paired` and `verifyIdentities`. Keep the program fixed and [change only its publication](validation.md#separate-the-program-from-the-publication). |
| Can an existing caller name the wrong target? | `PsiExitBytes.lean`, `PsiCallGraph.lean`, `PsiCompatibilityCheck.lean` | Follow `scopePlan`, `exact`, `changed`, `preserved`, `paired` and `verifyTargets`. [Keep every machine and change one call](validation.md#change-a-call-without-changing-the-machine-list). The proof scope and the instruction payload have separate obligations. |
| Does the executable belong to the selected project? | `PsiServiceBuild.lean`, `PsiSourceDigest.lean`, `PsiEntryNames.lean`, `PsiServiceWire.lean` | Trace the canonical project directory and parsed product into `Project.owner`. Compare against the semantic entry header. Read `owner_exact`, `ServiceAdmission.same_owner` and `mismatch`. A matching digest leaves source contents and lowering to check. |
| Which service did the Build select and the VM install? | `PsiServiceBuild.lean`, `PsiServiceWire.lean`, `PsiServiceAdmission.lean` | Compare the entire Build token stream, provider package, machines, blocking flags, repeated contracts and offers. Follow `candidates`, `site`, `unique` and `all_runs` from the typed slot to the installed action. For output-only roots, check `no_input` on current and saved frames. Track instruction extraction and host authority separately. |
| Is a missing effect actually absent? | `PsiExitBytes.lean`, `PsiExitOrigin.lean`, `PsiCompatibilityCheck.lean` | Follow `agreement`, `covers`, `unsupported` and `covered_runs` into `validateDispatch`. Check scope references against the physical table, all typed sites and the installed entry. An empty boundary table leaves the other effect checks in force. |
| Does the public requirement match the executed exit? | `PsiExitLinks.lean`, `PsiExitBytes.lean`, `PsiExitOrigin.lean` | Follow the actual boundary to the public operation. Check ordered occurrences, byte provenance and the first provider instruction. Compare `answers` in the interpreter with `admits_external_completion` at readiness, resume and use. Live domain identity remains local. |
| Which source transition justifies an optimized loop? | `PsiLoopSource.lean`, `PsiLoopControl.lean`, `PsiNeutralExecution.lean`, `PsiLoopAdmission.lean` | Check `verified` on every declared root and ordered successor. Follow `invariant` through active and saved frames. Check the operator's declared identity and the actual library. Read `paired` for matching direct and saved installations. This projection forgets values. |
| Which instructions do the bytes contain? | `PsiSiteWire.lean`, `PsiSiteBody.lean`, `PsiSiteCall.lean` | Follow `machineSection`, `machine`, `call_target` and `target_origin`. Require the reader to consume each preceding field. A byte search or a compiler-supplied offset cannot establish the position. |
| Does every VM fetch refine the checked code? | `PsiSiteExecution.lean`, `PsiCursor.lean`, `PsiVm.lean`, `PsiControl.lean` | Trace `fetch`, `frames` and `paired` for the retained translation. Use `lazy_runs` for every accepted VM choice on current and saved frames. Check separately that the production cache validates each translation and dispatch uses the selected slot. Local arithmetic can change without changing the synchronization action. |
| What did the compiler authorize before returning success? | `PsiSelfPublication.lean`, `PsiSelfPublicationCheck.lean` | Compare the exact output prefix, entry, roster, declarations and complete scan. Read `publication_iff`, `shared`, `all_dispatches` and `saved_frames`. The transfer to Rust requires matching ordered tags. Check how those tags were obtained. |
| Can a restored Rust frame select the wrong operation or return? | `PsiRustCursor.lean`, `PsiRustDispatch.lean`, `instructions/execution/{cursor,dispatch}.rs`, `instructions/calls/frames.rs` | Check the selector on actual source. Follow its inputs through the live frame and cache. `next_position` covers ordinary call successors. `reach_iff` relates the two models. The surrounding Rust and compilation still need separate evidence. |
| Does the self-host runner enforce the same decision at dispatch? | `PsiSelfFetch.lean`, `PsiSelfBytes.lean`, `PsiSelfFetchCheck.lean` | Check the indexed offset, active machine prefix, tag, payload span, trailer and saved frame. Identify the remaining trusted readers and handlers. |
| Can a published provider choice or a suspension plan authorize a wait? | `PsiPortableProvider.lean`, `PsiDirectTransfer.lean` | A serialization exception cannot install a pending provider. For a direct transfer match every crossing to its plan, operation and target. Inspect caller-owned activations separately. |
| What is proved for native or Wasm output? | `PsiSavedOutput.lean`, `PsiScalarOutput.lean`, `PsiWasmBytes.lean`, `PSISYNC-MANDATORY.md` | A decoder may read an operation that no emitter can implement. Compare the entire synchronization scan with the body roster after target selection. Keep input admission, emitted bytes, linking, runtime and target memory model separate. |

If a file is absent at the pinned revision, find the corresponding definition or record the uncovered obligation. Never import a conclusion from a different revision without checking its premises.

## Inspect all six families

Start with the current matrix in `PSISYNC-MANDATORY.md` and the source pins in `PSISYNC-MANDATORY.sha256`. Use `PSISYNC-V6.json` for the restricted source theorem's inventory. These measure different properties. Count a family once. Enumerate its subpaths before giving it credit.

| Family | Where to inspect in Omega |
| --- | --- |
| Restricted source compiler and loader | Trace the checked source entry in omega-proofs and compare it with ordinary compilation. |
| Ordinary Rust Psi | `source-rust/subsystems/compiler/psi/artifact/codec/synchronization.rs`, `source-rust/subsystems/interpreter/host/src/execution/` and `source-rust/subsystems/interpreter/instructions/vm/`. Check source, saved, embedded, test, retained and raw paths. |
| Rust native including Wasm | `source-rust/subsystems/compiler/psi-to-native/`. Trace each retained root, component, builtin provider, reuse path and final output. |
| Self-host Psi | Follow `publish_for_entry` in Stage 07 to `admit_local_publication`. Then inspect `source/subsystems/interpreter/engine.omg` and `storage.omg`. Follow `execute_compilation` and `execute_artifact` through the shared gate. Compare with `source/subsystems/compiler/psi/artifact/codec/module_psi_report.omg` and `source/subsystems/compiler/psi/artifact/wire/machine_body_catalog.omg`. |
| Self-host native | `source/subsystems/compiler/psi-to-native/driver/`. Follow source and saved inputs through the direct, canonical and full drivers. |
| Self-host Wasm | `source/subsystems/compiler/psi-to-native/targets/wasm/`. Check freestanding, core and component outputs separately. |

## Separate package calls from installed code

A single empty entry can ship alongside many runtime machines. Counting all installed calls as source calls overstates source coverage. Discarding those runtime machines before admission misses unsupported dormant code. Screen the entire image, then prove that every reachable instruction and return address stays inside the independently derived graph. If a call leaves the graph, resolve its supplier or refuse the stronger claim.

A package can qualify under the local call grammar and remain outside the v6 atomic grammar. The workload verifier checks a publication and both installations. To claim ordinary enforcement, identify where the compiler itself requires the same decision on every path.

## Worked example — the wrong local callee

A program has two valid local callees. Replace the checked target of one call with the other. Both machines exist. Every synchronization counter can still be zero. A check for local membership alone cannot establish that the translation preserved the call.

1. Derive the target at the exact source location using the active artifact. Record its owner, block, ordinal, encoded target and continuation. Check every arm including dormant code.
2. Compare that site with the translated site and the target actually selected for dispatch. Test a valid local replacement, a stale row beyond the active table and an invalid trailer. Require a refusal at the responsible check.
3. For the Rust VM, compare the translation with canonical control. For self-host, check shared decoding, block entry and advances. Prove the next address from the count and first offset. Verify the eight-byte target lies inside the payload. A changed input certified anew is a different program. Keep the original evidence fixed for the substitution test.
4. Report exactly what the test and theorem establish. A source comparison catches drift. Proving the byte reader's behavior or the deployed compiler's correspondence requires a separate argument.

## Worked example — published application, missing provider

A direct build can have a console provider that a saved image's receiver lacks. Preserve the receiver's refusal. Compare exact image bytes, root, target, ordered control, service requirements, bindings and deployment package. Follow `examples/construction-host/README.md` only for a matching reviewed configuration. If the application or package inventory changes, stage and review the new inputs separately. Keep the original evidence. A paired installation result belongs to that exact deployment and cannot establish a general source theorem.
