# External proof import for matching logic

Notes on one leg of the bounded comparison in
[matching_logic.md](matching_logic.md): *one small external arithmetic proof
with its exact source axiom closure and checked proof-object translation.*
Expressibility alone is not enough — the local checker must replay the imported
proof and record its exact axiom closure. Delete this draft once the comparison
reaches a verdict or the importer is retired.

The Python tool `external_proof_import.py` was removed with other Python
tooling; its cases and records live at
[`tools/matching-logic-external-proof-import`](https://github.com/CathedralOS/Omega/tree/5ccde07d45af24d039931579f64a85bc1242501b/tools/matching-logic-external-proof-import).
It read a flat-step export (`external-arithmetic-proof/1`), translated it to
`omega-matching-logic-certificate/1`, and replayed the result with
`slice_checker.py` (cases at
[`tools/matching-logic-slice`](https://github.com/CathedralOS/Omega/tree/5ccde07d45af24d039931579f64a85bc1242501b/tools/matching-logic-slice)).
Nothing in the imported statement is trusted; only a translated derivation that
passes replay against the case's theory produces `accept`.

## What was imported

`cases/reference.json` imports a Peano-style proof of `add(2,1)=3` using axioms
`add_z` (`forall x. add(x,z)=x`) and `add_s`
(`forall x y. add(x,s(y))=s(add(x,y))`), ten flat steps, and one conclusion ID.
The importer maps `UI`/`SUBST`/`TRANS`/`REFL`/`AXIOM`/`DEF_CLOSED` steps into
certificate nodes for the slice checker to verify. `record.json` logs
`export_bytes`, `certificate_bytes`, `export_steps`, `certificate_nodes`, and
the bridge graph for each run.

## Design decisions

- **Checked translation, not trusted import.** The importer never decides
  soundness; `translation-recheck` reports when the slice checker rejects a
  translated node. The translation is mechanical rule renaming, recorded under
  `bridge_graph`/`admissions` as an explicit *translation* assumption.
- **Exact axiom closure.** `axiom_closure` lists the exact source axioms an
  export may use. The importer rejects citations outside the theory
  (`undeclared-axiom`), outside the declared closure (`axiom-outside-closure`),
  and unused axioms listed in the closure (`closure-overstated`). Reviewers
  audit this exact list.
- **No producer-weakened goals.** The importer builds the goal from the case's
  `obligation` (`statement` pattern or `refinement_after_transition`) and checks
  exact syntactic equality with the proof's conclusion, firing `goal` on any
  mismatch.
- **Explicit fragment boundaries.** Fixpoint rules (`mu`/`nu`/`fixpoint`) fail
  with `fragment-escape`; classical rules (`lem`/`dne`/`classical_choice`) fail
  with `classical-rule-import` per
  [classicality.md](../../spec/proofs/classicality.md) to avoid changing the
  foundation; and hypothesis rules (`HYP`/`IMPI`/`GEN`/`ORE`) fail with
  `unsupported-external-rule` because this flat arithmetic importer covers only
  the hypothesis-free subset.
- **Hard step cap.** Exports over 64 steps fail immediately with
  `certificate-bound` before translation.

## Diagnostic inventory

| Rule | Rejects |
| --- | --- |
| `schema` | wrong case/export schema tag, missing steps or conclusion |
| `malformed-step` | non-object step, duplicate id, missing rule field |
| `premise-order` | premise cites an id that is not an earlier step |
| `unknown-external-rule` | rule name with no bridge entry |
| `unsupported-external-rule` | hypothesis-carrying rule outside the slice |
| `fragment-escape` | fixpoint/mu/nu introduction |
| `classical-rule-import` | LEM/DNE/classical principles |
| `undeclared-axiom` | citation outside the case theory |
| `axiom-outside-closure` | citation outside the declared closure |
| `closure-overstated` | closure names an axiom never cited |
| `translation-recheck` | slice checker rejected the translated node |
| `goal` | conclusion differs from the declared obligation |
| `certificate-bound` | export exceeds the step bound |

## Evidence record

`record` writes `record.json` (`omega-external-proof-import-record/1`) with the
logical fragment, rule version, semantics version (SHA-256 of the source draft),
exact subject and case digests, target capsule, observation profile, bridge
graph (external rule → local rule), consumed admissions, and per-case
diagnostics. This feeds the comparison harness only and grants no Omega proof
authority.
