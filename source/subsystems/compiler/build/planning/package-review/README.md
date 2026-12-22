# Package review

The [project build](../../README.md) selects a package and its providers.
Start with [policy and preparations](policy_and_preparations.omg) to see
which checks it requests.

| Question | Follow the decision |
| --- | --- |
| What can this package ask the host to do? | [Authority classification](authority-review/authority_review.omg) and [terminal permissions](authority-review/terminal_permissions_review.omg) |
| How does a callable use services? | [Body effects](declaration-review/body_effects.omg) and [service reach](declaration-review/declarations_and_callables_review.omg) |
| Which expressions can a contract retain? | [Scope and predicates](declaration-review/contracts_review.omg) and [checked syntax operands](declaration-review/contract_operands.omg) |
| Who supplies a type? | [Carried types](declaration-review/declaration_review.omg), [domains](declaration-review/domains_review.omg) and [opaque representations](declaration-review/representations_review.omg) |
| Which implementation can provide a service? | [Provider review](provider-review), a separate [Build package](provider-review/build.omg) |

[Review tests](package_review_test.omg) · [Rust package review](../../../../../../source-rust/subsystems/compiler/build/planning/package_review/README.md)
