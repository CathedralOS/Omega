# Architecture and ownership

[Mark IV](README.md) starts with the existing [pipeline plan](../compiler_pipeline_architecture.md), [stage trust rules](../stage_trust.md) and [lowered-form verdict](../check_on_lowered_form.md). The plan already calls for two frontend representations, frozen inputs and additive tables. First inventory which guarantees the current APIs enforce. Reuse them.

## The proposed change

For one boundary at a time, specify the required input, the owner allowed to produce a completed output, and the observation that could falsify the contract. Keep the tables in the representation that owns the information. The arrows below denote handoffs of responsibility. They need no separate heap object per stage.

```text
Source and imported declarations
        │ exact owner, formals, clauses
        ▼
Prepared call
        │ instantiated obligations and source occurrences
        ▼
Lowered operations ──► checker ──► published Psi
                                        │
                      interpreter ◄─────┤
                                        ▼
                             admitted target operations
                                        │
                             selection and allocation
                                        ▼
                                  encoded image
```

| Owner | Required output | Independent challenge |
| --- | --- | --- |
| Loader and resolver | Complete declaration reference or an explicit failure | Evict a definition and collide two lookup keys |
| Preparation and lowering | Instantiated clauses, operand roles, effects and explicit obligations | Change just the actual argument or generic row |
| Checker | Judgment tied to the exact subject, assumptions and relevant storage versions | Invalidate a premise on one incoming edge |
| Publication and receiving host | Required portable semantics, bounded decoding and separate authorization | Swap a reference or withhold a grant |
| Build and native admission | Resolved policy, target and actual selected input | Compare empty selection and single-rule rollback |
| Selection through emission | Legal operations, corresponding operands, physical locations and encoded bytes | Substitute an equal-cost constant and independently decode it |

The proposed experiment adds a typed edit description when a transformation changes identity or invalidates a dependent judgment. It also adds independent observations in research builds. Keep the production representation minimal. Reviewers should identify the smallest existing owner that could enforce each guarantee with no new framework.

## Constraints

* Keep the lowered-form checker as the sole source verdict. A diagnostic may expose a compiler defect. It cannot authorize a rejected program.
* Preserve the Psi firewall. Native stages consume published semantics. If an optional optimization lacks evidence, decline the optimization. Missing evidence required for acceptance must stop that path.
* Both implementations follow the same observable contract. Compare scoped semantics, including failures, rather than local ID numbers or allocation order.
* Honor the current [compiler driver boundaries](../../../../source-rust/subsystems/compiler/README.md). A trace must never become a second input channel. Foreign artifact validation and installation checks remain mandatory.
