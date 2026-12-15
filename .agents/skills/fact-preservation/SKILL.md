---
name: fact-preservation
disable-model-invocation: true
description: Use when explicitly asked to trace an Omega proof through native emission, run a fact-preservation iteration for a particular family, or audit existing evidence with --audit.
---

# Follow one proof to the executable

Read [the repository rules](../../../AGENTS.md) and the [evidence ledger](../../../wiki/development/fact_preservation.md). Use the compiler's [fact transport inventory](../../../wiki/development/fact_transport_inventory.md) to identify the producer. Check current sources before relying on a historical measurement.

## Choose the question

- With a family argument, restrict the investigation to that family. Otherwise start with a still-open row that occurs in an existing application and has a plausible cost. Check recent PRs and ongoing claims first.
- With `--audit`, run the saved cases, compare their controls and final bodies to the recorded revision, and report regressions or stale measurements. Keep this mode read-only unless the user asks for repairs.
- Write one falsifiable prediction. Name the exact value, carrier width, relation, point of use and the instruction or memory operation that can disappear. Identify a legal input on which doing so would break the control.

## Establish the baseline

1. Use a detached worker and a recorded main revision. Build with `mbx`, keep a copy of the compiler outside the checkout and set `OMEGA_LIBRARY_ROOT` to that worker's library. Save build profile, target, validators and optimization settings. Keep baseline and candidate outputs separate.
2. Put a runtime-input pair in the owning crate's `tests/fixtures/fact_preservation/`. Change one premise (a cutoff, edge, storage path or recurrence). Include an independent expected answer at the distinguishing boundary and a direct implementation where helpful. Make the result observable. If the control is invalid, require the specific checker refusal instead of running it.
3. Choose a real application with the same operation. Explain whether it supplies the same proof. Check its documented outputs and status separately. An unchanged binary gives a regression check but no application speedup evidence.

## Find the first divergence

Follow the same program and value from the checker's proposition through published Psi, native admission, legalization, selection, rewrites, allocation, framing and encoding. Record actual observations at the boundaries relevant to the decision. Never use a single snapshot as evidence for several stages.

- Check signedness, extension and ABI normalization before using an integer range. At joins require the implication on every incoming edge. Translate simultaneous block arguments once.
- Keep exact operation, obligation, source value, descriptor, access path, memory version and effect chain wherever applicable. Do not identify equal-looking loads by type or offset alone.
- For loop motion, prove unchanged inputs on every back edge, legal execution on zero trips, flag safety and available register capacity. Inspect the final loop back edge and any spills.
- Identify where a fact is lost, correctly expires, remains unused or produces a benefit erased later. If the evidence is insufficient, keep the operation and record the smallest missing fact. Never weaken the checker, a validator or an obligation to obtain a shorter sequence.

## Repair and verify

Make the smallest general fix at the owner. Demonstrate that a regression fails on the untouched compiler and passes with the change. Keep the negative control. Run focused checks and affected-crate Clippy. Use the [ledger's commands](../../../wiki/development/fact_preservation.md#reproduction) to compare registered Psi and native tests, run the published executable and inspect machine code. Find addresses anew from calls and jumps. Count through return without padding. Report both bytes and instructions.

For timings alternate baseline-first and candidate-first in pairs. Keep host, affinity, inputs and caller layout comparable. Report sample counts, medians, order effects, and selection/optimization cost separately. For a tiny probe without a timed loop, report only static results and measured compilation costs. Never extrapolate a synthetic result to applications.

## Leave reusable evidence

Append or update one ledger row per family. Record revision, fixture and witness, application, earliest verified boundary, consumer, fate, final instructions and bytes, control result, cost and next action. Link any new producer or transport contract from the inventory. Keep historical measurements tied to their dated revision. Add the smallest permanent regression and any new investigation technique that would have shortened this run. Follow the requested PR scope and verify the published revision.
