---
name: deadlocks
description: Use only when explicitly asked for deadlocks. Diagnose a hang, prove or extend Omega internal deadlock freedom, close an admission gap in Rust or self-host, or assess what a PSISYNC result actually guarantees.
disable-model-invocation: true
---

# Deadlocks

Start with the user's question. For an explanation, give the answer in plain language first. For a change, close one missing implication on an ordinary execution path and test the boundary that changed. Preserve existing guarantees. Respect the current task's priorities and repository rules.

## Pick the shortest useful path

| User needs | First move | What advances the task |
| --- | --- | --- |
| “How do we prove it?” | Explain one closed group, then state the exact theorem and its first missing premise. | Show what is safe today and what evidence would change the answer. |
| “The compiler hung” | Find the last completed stage and distinguish slow progress from a closed wait. | Establish a legal wait cycle or identify another supported cause. |
| “Close the bypass” | Find the last common decision before the first irreversible effect. | Show every identified caller goes through it and a changed input fails before the effect. |
| “Certify more programs” | Group first refusals and try the most common cause on one representative. | Admit an eligible program with the same guarantees or identify the next exact obligation. |

For implementation requests, carry the result through the affected production paths and verification.

## Find the first missing implication

1. Identify the compiler, input revision, artifact, selected entry, providers, target and launch path. Distinguish a new compilation, a saved image, an installed program and an already running instance. Name the actual operation that can block.
2. Read the theorem's definitions of success, reachability, blocking and environment. Check whether the program can enter that model. A theorem named `omega_deadlock_free` can quantify over a small grammar. Establish one real accepted witness for the claimed profile.
3. Follow the actual path from source through publication, installation and the instruction being executed. Find the **first edge without evidence**. A downstream result can be reused if its inputs and assumptions still match.
4. State the claim in one sentence. For example, “Every call the self-host interpreter dispatches reads its target from the active image and resolves it in its active machine table.” Write down one change to the input that would falsify it.
5. Choose the smallest independent check that distinguishes the good input from that change. Fix the shared cause. A new general theorem, a guard on a real entry path or a justified rejection can each close an obligation. Keep unsupported behavior closed.

Use [the proof map](references/proof-map.md) to locate the relevant implementation and theorem. Use [the validation loop](references/validation.md) for commands, mutation tests and a checkpoint format.

## If something appears stuck

- Identify the actors, the resource or event each is awaiting, every current owner and who could release or supply it. Include suspended callers, nested callbacks, interrupt handlers, aliases and capacity limits. Check work budgets, explicit failures and environmental input.
- Look for a nonempty closed group of unfinished workers. If A waits on B's lock and B waits on A's, a third worker printing logs does not rule out deadlock. A cycle with an available alternative supplier needs more analysis. Use the chosen model's exact blocking predicate.
- Reproduce the smallest relevant interleaving. Preserve the input, build and state needed to repeat it. A timeout alone cannot distinguish a deadlock from a slow build, starvation, livelock or a missing external response. A trace can establish a counterexample only if its transitions are legal.
- Turn the example into an invariant for all permitted schedules. For a lock order, prove that every blocked acquisition strictly decreases the same well-founded rank through all held locks. For try-lock, add ownership only on success and preserve prior holds on failure. For signals, show which admitted actor can supply each wait and why a group cannot close over those dependencies.
- Preserve the caller's contract under contention. Turning a healthy wait into a `Busy` error can make the model pass while valid programs fail. For a [leaf lock](references/validation.md#check-contended-leaf-locks), prove the owner can always advance and bound its protected work. Check the result of every concurrent call.

## If the goal is a guarantee

Work backwards from every reachable state of the exact admitted executable. Require these links for the claimed scope.

| Link | Evidence to demand |
| --- | --- |
| Ordinary compilation or loading implies admission | Check both producers, every public and raw entry, cache reuse, resume and saved reload. Fail before dispatch when evidence is missing, unsupported, stale or mismatched. |
| Source operations survive lowering | Account for all relevant operations, targets and effects across imports, optimization, publication and linking. Validate the emitted artifact against independently derived evidence. Reject an incomplete or unknown projection. |
| A neutral projection really is neutral | Check the entire decoded module including dormant bodies, slot declarations, exits, crossings and cleanup. A zero counter, empty scan or unrecognized tag alone cannot establish absence. |
| The execution uses the checked input | Bind the exact bytes, root, machine table, provider identities and actual translation. Check the fetched instruction and saved continuation. Protect immutable data from substitution between checking and use. |
| Production steps refine the model | Prove initialization and preservation for every permitted step, including blocked states, reentry and errors. Show how a concrete blocked group would imply a prohibited abstract group. Show that admission has a reachable start. |
| The model excludes internal deadlock | Apply the safety theorem under explicit runtime and environmental contracts. Keep native translation, hardware ordering and deployment separate until proved. |

Do not add a project axiom, assume the conclusion in a host contract, narrow the definition of deadlock to pass a test, or use an opt-out path. If an obligation remains, identify it and keep the narrower claim. Deadlock freedom alone says nothing about termination, fairness or external service availability.

## Converge faster

- Prefer a missing link shared by several paths over another isolated example. For a safety regression, fix the reachable escape first. For coverage, group real rejections by their first cause and choose a safe extension with a measurable payoff. A first rejection is a diagnostic, never proof the program will pass after one change.
- When an application moves, select its obligations from the checked Build product. [Recheck the owner](references/validation.md#check-project-identity-before-launch) and [compare the executable providers](references/validation.md#compare-the-executable-providers) before running a new workload. Report an alternate SDK separately from the ordinary installation.
- Before extending a grammar, check the next independent requirement on the same rejected inputs. For example, accepting more Build targets gains no paired source results if every product still fails to tokenize. Keep those programs in the denominator.
- When two reports agree, [change one call in both](references/validation.md#change-a-call-without-changing-the-machine-list). Inspect fields the existing byte reader consumes and discards before adding evidence. Test which facts survive lowering on a real application, including duplicates and dormant callers.
- When a new proof reader rejects an existing workload, [locate the first unread field](references/validation.md#find-the-first-unread-field) in the retained bytes before rebuilding. Keep a known readable image from the same profile alongside it.
- Before a long interpreter run, [prove the test reaches the compiled instruction](references/validation.md#exercise-a-compiled-return). A fixture can silently use a different dispatch path. Check which representation was installed, stop at the call and return, then change only the saved position.
- For optimized loops, [change a branch in both reports](references/validation.md#test-a-coordinated-control-change). First require the original machine bytes to reject the edit. Check the source relation separately. Test saved returns as well as the active instruction. Operation IDs can differ from instruction positions after lowering.
- Before relaxing an import rule, try the [same-name drill](references/validation.md#check-two-workers-with-the-same-name). Change one file qualifier with the published calls held fixed. If both inputs pass, investigate which stage lost the owner or call position. Count source eligibility, translation agreement and paired installations separately.
- For a provider, test a [different grant under the same key](references/validation.md#check-a-grant-under-an-unchanged-key). Change one report, then change every report consistently. If agreement still passes, trace the claim to the executable bytes and the local grant. Repeat the mutation across all copies of the image.
- For a service mismatch, [check the SDK and every identity field](references/validation.md#check-service-identity-before-a-long-run). [Swap two valid Builds](references/validation.md#check-project-identity-before-launch) with the same entry and grants before rerunning a large program. Agreement between copies inside an image cannot identify its source. Keep the project key, source contents, executable bytes and host grant separate.
- For a narrower service grant, [test a coordinated overgrant](references/validation.md#test-a-narrower-service-grant). A package can offer more providers than the selected roots authorize. Classify retained images in one pass. Prove that direct calls, resolved slots and suspended frames all respect the smaller grant.
- Prove [absence of a boundary](references/validation.md#distinguish-an-empty-table-from-a-failed-read) with positive evidence. Keep empty, present and undecodable separate. Hold the neutral reports fixed while replacing every image with a malformed one, then with a real effectful one. Both must fail before giving credit for absence.
- Work backwards from every way execution can wait. [Check unmarked host operations](references/validation.md#check-waits-without-a-source-marker) when distinct methods share one dispatch classification.
- At publication, [check the exact output slice](references/validation.md#check-publication-before-a-long-run). Keep the entry, count and fingerprint authentic while varying the effects. Separate the encoder's success, permission to publish and permission to run a saved copy.
- Freeze the interface at the point of disagreement. Separate evidence production from independent acceptance. Split independent obligations when parallel work is authorized. Name the inputs and acceptance condition for each. Give one owner the integration test.
- Check a changed Lean module and its axiom report before a full rebuild. Parse and format changed Omega sources before an expensive package run. Reuse a matching compiler for source-only edits. Avoid competing copies of the same expensive test. A rebuild or rebase invalidates affected results.
- Stop expanding backends while the current execution path lacks an admission or identity link, unless that backend is the requested scope. One complete source-to-execution result is more informative than a larger theorem count.

## Leave the next run cheaper

Report the claim that changed, the exact revisions, a positive witness, a rejected mutation, remaining assumptions and the next missing edge. Count guarded families separately from families proved end to end. Separate source-level workload admission from published-image and direct/saved results. Include denominators and a reason for each refusal class.

If two iterations find the same missing fact, move its check to the earliest shared representation that still has that fact. After a surprise, record the failed assumption, the earliest check that would have caught it and which evidence can still be reused. When maintaining this skill, add a transferable rule or a reproducible drill, verify it against a positive and a negative case, and remove superseded advice. Keep changing counts, local paths and incident logs in the work report.
