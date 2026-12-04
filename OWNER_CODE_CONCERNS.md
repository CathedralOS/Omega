# Code Repair Queue

Agents fix obvious code-quality and architecture defects without waiting for
the owner. This queue lists concrete structural problems found outside an
agent's current repair, so another agent can fix, validate and land them. An
entry is neither a new language rule nor a reason to stop the current work.

Use [OWNER_QUESTIONS.md](OWNER_QUESTIONS.md) only for truly unsettled language or
high-level architecture choices. Apply the existing
[architecture rules](AGENTS.md#conventions-and-workflow) directly; wide scope,
conflicting edits and difficulty need no decision. Plain missing functionality belongs in its existing outcome in
[TASKS.md](TASKS.md), not here. Refusing with "not implemented yet" fails
closed; it is not an unsound acceptance.

## How to add one

Add an entry when something would mislead the next agent, or when fixing it
properly reaches beyond the crate you are in. An ordinary bug, a style
preference, or anything you can repair inside your own task does not belong
here: just fix it.

The best time is your first hour in an area, before you have your own change to
defend. Name the broken mechanism and what it costs, not a speculative
framework or a list of unimplemented features.

- Add the entry at the top of the list under "Entries"; the list is flat, newest first.
- Name one category from the list below on its `Category` line.
- Keep it to the lines of the template. Link the file and line.
- Add it in the pull request you are already landing; never open one for it.
- Merge overlapping reports into one entry for the defect that remains. If an
  active `TASKS.md` item already owns the repair and its acceptance checks,
  add the structural evidence there.
- Whoever fixes it removes the entry when the fix lands. Remove a stale report
  after checking that its code or premise is gone; keep no log of finished
  work, and do not mistake deleting a report for implementing its feature.

```markdown
### <one line naming the concern>
- Category: <one of the ten below>
- Where: <path:line, crate, or tool>
- Saw: <what is there, concretely>
- Cost: <who it misleads or what it makes expensive>
- Reported: <date>, <agent>, while <what you were doing>
```

## Categories

**Structure**

1. **One idea, several implementations.** Your fix had to be applied in more
   than one place to work.
2. **Knowledge crossing a boundary.** A stage imports something other than its
   input representation, its output representation or a foundation crate.
3. **Branch per shape.** Logic keyed on where a value sits (local, field,
   parameter, match arm) instead of what it is.
4. **Re-deriving.** A later stage recomputes what an earlier one knew, or a
   stage checks its own output again.
5. **Too big to read.** You had to search the file because you could not read
   it.

**Honesty**

6. **A verdict with nothing behind it.** Something is accepted by default, by
   a fallback, or because a lookup returned nothing.
7. **Tests that pin the bug.** A fixture that would still pass if the feature
   were broken, or a check that quietly stopped running.
8. **Zombie machinery.** Code that only tests call, a retired path that still
   receives input, a fallback nobody can remove.

**Direction**

9. **The documents disagree.** You can cite a rule for either answer, or a
   document approves code that is decaying.
10. **Verifying costs more than writing.** You waited longer than you worked.

## Entries

### The proof search reports nesting as a spent step budget

- Category: A verdict with nothing behind it.
- Where: [`Prover::enter_search`](source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/src/proofs/prove/prove.rs#L1450) and the [zero-step depth test](source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/src/proofs/prove/tests.rs#L30).
- Saw: With `level >= n` established, a call checks the nested goal `G(0)` where `G(n) = level >= n` and `G(i) = level >= i && (level < -(i + 1) || G(i + 1))`. At 63 pairs it checks. At 64 the public request reports code 37, `proof_search_goal_steps`, at the call. The 128-level stack guard sets the same exhaustion flag as the step counter. The existing depth test sets the guard on a fresh prover and receives that flag before the first goal runs.
- Cost: The request reports 100,001 steps requested against a grant of 100,000 without measuring that work. Callers cannot tell why checking stopped. An explicit work stack could handle nesting within the specified step budget. [Proof-work provisions](wiki/spec/build/compiler_request.md#unproved-goal-form-publication)
- Reported: 2026-12-04, Codex, while qualifying public incomplete proof outcomes.

### Two readers unfold a named formula: `proposition f(x) = ...` and `let f(x): Strict<0> = ...`
- Category: 1. One idea, several implementations.
- Where: `source-rust/subsystems/compiler/source-to-psi/pipeline/05_prepared-typed-trees-to-lowered-program/src/read/clauses/contracts/reading.rs` (`named_proposition`) and `.../src/read/clauses/mathematics.rs` (`mathematical_predicate_definition`); stage 04 `passes/specialization/propositions.rs` copies generic propositions separately from generic definitions.
- Saw: The keyword spelling substitutes argument expressions while reading the formula; the `let` spelling reads the body under its own formals and instantiates it. The same formula over `i32` passed as `let` and was refused as `proposition` until the parameter substitution was widened. The specification accepts only the `let` spelling ([mathematical bindings](wiki/spec/proofs/mathematical_bindings.md#scope)); `source/library/core/int.omg`, `real.omg` and about 45 fixtures and samples still use the keyword.
- Cost: Every clause feature must be made to work twice, and the keyword reader lags. The repair is to rewrite the transparent declarations as `let` and delete `named_proposition`'s formula arm with its stage 04 copier; quotient relations and trait arguments that name a proposition need the `let` path first.
- Reported: 2026-12-04, Claude Code, while making the named-proposition probes check.
